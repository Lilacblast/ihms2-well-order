import IHMS2Bounds.BashicuDomain
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

def Cofinal (f : Nat → Nat → Nat) :=
  ∀ d, 0 < d → ∀ t, ∃ k, t ≤ f k d

theorem shortCofinal : Cofinal short := by
  intro d pos t
  exact ⟨t,by simpa [short] using Nat.mul_le_mul_left t pos⟩

theorem longCofinal : Cofinal long := by
  intro d pos t
  obtain ⟨k,q⟩ := shortCofinal d pos t
  exact ⟨k,Nat.le_succ_of_le q⟩

theorem cutLess (g : Mountain M p) (e : dad M h p = some s) (t : Nat) :
    MatLT (cut M h p s t) (cols M 0 (p+1)) :=
  Routes.prefixLess (cutHigh (dadPath e).2 M h t) (lessOfTmp g e (ordinaryRoot e).1 t)

theorem copyCross (c : Cofinal f) (a : Term f A) (len : A.length = p+1)
    (act : Active h (fun j => rows A j p)) (e : dad (rows A) h p = some s)
    (hit : ¬MatLT (output (rows A) h p s s k) T) :
    ∃ B, Term f B ∧ MatLT B A ∧ ¬MatLT B T := by
  obtain ⟨j,b⟩ := c (p-s) (Nat.sub_pos_of_lt (dadPath e).2) (k*(p-s))
  refine ⟨_,.next a len act e j,?_,fun l => hit (Routes.prefixLess (cutMono b _ _ _ _) l)⟩
  have lt := cutLess (a.sound.1.domain.1 p (by omega)) e (f j (p-s))
  rwa [colsOfLength len] at lt

theorem crosses (c : Cofinal f) (a : Term f A) (l : MatLT T A) (t : Checks T) :
    ∃ B, Term f B ∧ MatLT B A ∧ ¬MatLT B T := by
  obtain ⟨n,g⟩ := validStd a.sound.1
  have pos : A.length ≠ 0 := by
    intro z;obtain rfl := List.length_eq_zero_iff.mp z;cases l
  obtain ⟨p,w⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have ok := g.mountain p (by omega)
  have off (j) (u : n ≤ j) := atRow g.bound (by omega : p < A.length) u
  obtain ⟨R,next⟩ := Next.exists ok off 0
  rcases beforeLast w l with pre|⟨j,lt,d⟩
  · cases next with
    | pop z =>
      have b := (Next.pop (k:=0) z).less ok
      rw [colsOfLength w] at b
      exact ⟨_,.pop a w z,b,pre⟩
    | copy h s r act e _ =>
      exact copyCross (k:=0) c a w act e (by simpa [output,cols] using pre)
  have inc := d.2.2
  cases next with
  | pop z => have := z j;omega
  | copy h s r act e _ =>
    by_cases high : j < h ∨ rows T j p + 1 < rows A j p
    · exact copyCross c a w act e (matAsym (keepsOfTmp lt d ok act e (ordinaryRoot e).1 high))
    have jh : j = h := by
      apply Nat.le_antisymm _ (Nat.le_of_not_gt (fun b => high (.inl b)))
      exact Nat.le_of_not_gt (fun b => by have : rows A j p = 0 := act.2 _ b;omega)
    subst j
    obtain ⟨u,k,du,x⟩ := t p lt _ h ok ⟨d.1.flip,fun i v => (d.2.1 i v).symm⟩ (by omega) act.2
    obtain rfl := Option.some.inj (e.symm.trans du)
    exact copyCross c a w act e x

theorem intrinsic (c : Cofinal f) : Term f T ↔ Legal T ∧ Bounded T ∧ Checks T := by
  refine ⟨fun a => ⟨a.sound.1.domain.1,stdBounded a.sound.1,a.sound.2⟩,?_⟩
  rintro ⟨g,⟨n,b⟩,t⟩
  let P (A : Matrix) := Term f A ∧ ¬MatLT A T
  have top : P [zero,ones (n+1)] := ⟨.top _,matAsym (topAbove g b)⟩
  obtain ⟨A,⟨a,hi⟩,least⟩ := minStd (P:=P) (fun _ v => v.1.sound.1) ⟨_,top⟩
  rcases matTri A T with z|rfl|l
  · exact False.elim (hi z)
  · exact a
  obtain ⟨B,b,lt,tb⟩ := crosses c a l t
  exact False.elim (least B ⟨b,tb⟩ lt)

theorem sameDomain : Term short A ↔ Term long A := by rw [intrinsic shortCofinal,intrinsic longCofinal]

theorem embedding : ∀ A, Term f A → Std A := fun _ a => a.sound.1

theorem least {P : Matrix → Prop} (a : ∀ A, P A → Term f A) (e : ∃ A, P A) :
    ∃ A, P A ∧ ∀ B, P B → ¬MatLT B A :=
  minStd (fun A u => (a A u).sound.1) e

#print axioms crosses
#print axioms intrinsic
#print axioms sameDomain
#print axioms embedding
#print axioms least
end IHMS2.Bashicu
