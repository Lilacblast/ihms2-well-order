import IHMS2Bounds.VectorEntry
namespace IHMS2.Hill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem Bank.cap (v : Bank V n) (a : Std A) (lt : MatLT A (summit V n)) :
    ∃ B, Std B ∧ A.length < B.length ∧ Std (joinV V (ones n) B) ∧ MatLT A B := by
  let k := A.length
  have s := v.fs k
  refine ⟨blocks V (ones n) (k+1),.move v.top s,?_,.move v.top (v.fs (k+1)),
    s.beyond a lt v.top.domain.1 (stdBounded v.top) (summitLimit V n) (Nat.le_refl _)⟩
  rw [blocksSize]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (k+1) v.pos)

theorem agreeFirst (a : Std A) (b : Std B) (u : A ≠ []) (w : A.length < B.length) (V n) :
    SameUntil (rows (joinV V (ones n) A)) (rows (joinV V (ones n) B)) (V.length+1) := by
  intro i l j
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with r|rfl
  · rw [joinV,joinV,preRows r,preRows r]
  have p := List.length_pos_iff.mpr u
  simpa only [Nat.add_zero] using ((joinCell V (ones n) p j).trans
    (Eq.trans (congrArg (· + ones n j)
      ((starts a.domain.1 j).trans (starts b.domain.1 j).symm))
      (joinCell V (ones n) (Nat.lt_trans p w) j).symm))

theorem Bank.standard (v : Bank V n) (a : Std A) (lt : MatLT A (summit V n)) :
    Std (joinV V (ones n) A) := by
  by_cases non : A = []
  · subst A;exact .move v.top (v.fs 0)
  obtain ⟨B,b,w,j,u⟩ := v.cap a lt
  let X := joinV V (ones n) A
  let P R := Std R ∧ ¬MatLT R X
  have f : P (joinV V (ones n) B) := ⟨j,matAsym ((joinVSign _ _ _ _).mpr u)⟩
  obtain ⟨R,⟨g,z⟩,m⟩ := minStd (P:=P) (fun _ e => e.1) ⟨_,f⟩
  rcases (matTri _ _).resolve_left z with eq|rise
  · change Std X;rw [← eq];exact g
  obtain ⟨p,C,len,s⟩ := splitUpper rise g 0
  have q := g.domain.1 p (by omega)
  have bad (k D) (d : Next (rows R) p k D) : MatLT D X := by
    apply Classical.byContradiction;intro y
    apply m D ⟨.move g (.expand len d),y⟩
    have e := d.less q
    rwa [colsOfLength len] at e
  have c := bad 0 _ s
  rw [eraseLast s] at c
  obtain ⟨h,l,o⟩ := (beforeLast len rise).resolve_left (fun k => k c)
  have greater : V.length < p := by
    apply Nat.lt_of_not_ge;intro le
    have same := agreeFirst a b non w V n
    have first : First (rows (joinV V (ones n) B)) (rows R) p h :=
      ⟨fun i d r => (same i (by omega) r).symm.trans (o.1 i d r),
       fun i d => (same p (by omega) i).symm.trans (o.2.1 i d),
       by rw [← same p (by omega)];exact o.2.2⟩
    have e := firstAt first (a:=(joinV V (ones n) B).length) (b:=R.length)
      (by rw [joinV,List.length_append,plusSize];omega) (by omega)
    rw [rowsCols,rowsCols] at e
    exact m _ f e
  have d := o.2.2
  cases s with
  | pop off => rw [off] at d;omega
  | copy y e r act dad pick =>
    have lo : ¬ (h < y ∨ rows X h p + 1 < rows R h p) :=
      fun r => matAsym (bad 1 _ (.copy y e _ act dad pick)) (keepsDifference l o q act dad pick r)
    have yh : y = h := by
      apply Nat.le_antisymm (Nat.le_of_not_gt (fun k => lo (.inl k)))
      apply Nat.le_of_not_gt;intro i
      have k : rows R h p = 0 := act.2 h i
      omega
    subst y
    have inc : rows R h p = rows X h p + 1 := by omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt greater)
    simp only [X,joinV,List.length_append,plusSize] at l
    obtain ⟨k,S,y,b⟩ := alongBank v a (p:=i) (h:=h) (by omega) (by omega) q
      ⟨o.1.flip,fun _ e => (o.2.1 _ e).symm⟩ inc act.2 lt
    exact False.elim (b (bad k S y))


theorem belowSummit (a : Std A) (V n) : MatLT (joinV V (ones n) A) (summit V n) := by
  rw [joinV,summit,samePre]
  cases A with
  | nil => exact .shorter
  | cons c cs =>
    have x : c = zero := funext (starts a.domain.1)
    subst c
    apply MatLT.first
    change ColLT (bump (ones n) zero) (ones (n+1))
    exact ⟨n,fun j b => by simp [bump,zero,ones,b,show j < n+1 by omega],
      by simp [bump,zero,ones]⟩

#print axioms Bank.standard
#print axioms belowSummit
end IHMS2.Hill
