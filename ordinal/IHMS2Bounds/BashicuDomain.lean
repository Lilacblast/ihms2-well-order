import IHMS2Bounds.BashicuBarrier
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}

noncomputable def cut (M : Rows) (h p s t : Nat) :=
  cols M 0 p ++ cols (blockStream M h p s s) 0 t

theorem cutMono (e : u ≤ v) (M : Rows) (h p s) : cut M h p s u <+: cut M h p s v := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [cut,cut,colsAdd,← List.append_assoc]
  exact List.prefix_append _ _

theorem cutHigh (l : s < p) (M : Rows) (h t) :
    cut M h p s t <+: output M h p s s t :=
  cutMono (by simpa using Nat.mul_le_mul_left t (Nat.sub_pos_of_lt l)) _ _ _ _

theorem Checks.pre (t : Checks T) (u : A <+: T) : Checks A := by
  by_cases eq : A = T
  · exact eq.symm ▸ t
  have le := u.length_le
  have lt : A.length < T.length := Nat.lt_of_not_ge (fun f => eq (u.eq_of_length_le f))
  have pre : SameUntil (rows T) (rows A) A.length := by
    obtain ⟨B,rfl⟩ := u
    exact fun _ i j => preRows i _ j
  have less := prefixLen lt pre.flip
  rw [rowsCols,rowsCols] at less
  intro p l
  exact t.transfer (by omega) (fun _ b => pre _ (by omega)) less

theorem apex (n : Nat) : Checks [zero,ones n] := by
  intro i l Y h g u inc off
  obtain ⟨k,R,f,hi⟩ := apexTests n Y i h l g u inc off
  have a : Active h (fun j => Y j i) := ⟨by simp;omega,off⟩
  cases f with
  | pop z => exact False.elim (Nat.ne_of_gt a.1 (z h))
  | copy j s r act e pick =>
    obtain rfl := Active.row a act
    have le := (pickIn e pick).1.bound (g.canon _) e
    have b := (dadPath e).2
    change i < 2 at l
    obtain rfl : s = r := by omega
    exact ⟨s,k,e,hi⟩

variable {f : Nat → Nat → Nat}

/-- Width of the appended word, with the block width as second argument. -/
def short (k w : Nat) := k*w
def long (k w : Nat) := k*w+1

inductive Term (f : Nat → Nat → Nat) : Matrix → Prop where
  | zero : Term f []
  | top (n : Nat) : Term f [zero,ones (n+1)]
  | pop {A : Matrix} {p : Nat} (a : Term f A) (v : A.length = p+1) (z : ∀ j, rows A j p = 0) :
      Term f (cols (rows A) 0 p)
  | next {A : Matrix} {p h s : Nat} (a : Term f A) (v : A.length = p+1)
      (t : Active h (fun j => rows A j p)) (e : dad (rows A) h p = some s) (k : Nat) :
      Term f (cut (rows A) h p s (f k (p-s)))

theorem Term.sound (a : Term f A) : Std A ∧ Checks A := by
  induction a with
  | zero => exact ⟨.zero,fun _ l => False.elim (by simp at l)⟩
  | top n => exact ⟨.move .limit (.limit n),apex _⟩
  | @pop A p _ v z ih =>
    refine ⟨.move (k:=0) ih.1 (.expand v (.pop z)),ih.2.pre ?_⟩
    have m := colsOfLength v
    rw [colsEnd] at m
    exact ⟨_,m⟩
  | @next A p h s _ v t e k ih =>
    obtain ⟨n,g⟩ := validStd ih.1
    have l := (dadPath e).2
    have b : h < n := Nat.lt_of_not_ge fun q =>
      Nat.ne_of_gt t.1 (atRow g.bound (by omega : p < A.length) q)
    have aux : Checks (cols (rows A) 0 (p+1)) := by rw [colsOfLength v];exact ih.2
    obtain ⟨legal,test,tests⟩ := copy (g.mountain p (by omega)) e aux (f k (p-s))
    have fit := Engine.connectFits (g.fits v) b (Nat.le_of_lt l) s (f k (p-s))
    rw [Engine.connectEq (Nat.le_of_lt l)] at fit
    have m := tightSufficient legal ⟨n,fit⟩ tests
    have pre := cutHigh l (rows A) h (f k (p-s))
    exact ⟨walkStd m (Routes.trim ⟨legal,fit⟩ pre),test.pre pre⟩

#print axioms Checks.pre
#print axioms Term.sound
end IHMS2.Bashicu
