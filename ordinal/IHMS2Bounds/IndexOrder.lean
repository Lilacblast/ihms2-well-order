import IHMS2Bounds.IntrinsicStandard

namespace IHMS2.Public
open Columns Copies Certificate
variable {M : Rows} {L R T S : Matrix} {p n k i j b s r d t x y h u w m : Nat}
variable {A B C D X Y Z : Option Matrix}

/-- Top, or a nonempty input with a positive entry in the last column. -/
def LimitAt : Option Matrix → Prop
  | none => True
  | some L => ∃ p, L.length = p+1 ∧ ∃ j, 0 < rows L j p

theorem LimitAt.nonzero (t : LimitAt A) : A ≠ some [] := by
  intro e;subst A;simp [LimitAt] at t

theorem LimitAt.active (l : L.length = p+1) (v : LimitAt (some L)) :
    ∃ j, 0 < rows L j p := by
  obtain ⟨q,e,b⟩ := v
  obtain rfl : p = q := Nat.succ.inj (l.symm.trans e)
  exact b

theorem topIncreasing (e : i < j) : MatLT [zero,ones (i+1)] [zero,ones (j+1)] := by
  refine .rest (.first ⟨i+1,fun y l => ?_,?_⟩)
  · simp [ones,l,show y < j+1 by omega]
  simp [ones,e]

theorem outputIncreasing (l : i < j) (a : r < p) (M : Rows) (h s) :
    MatLT (output M h p s r i) (output M h p s r j) := by
  have t := Nat.mul_lt_mul_of_pos_right l (Nat.sub_pos_of_lt a)
  apply (samePre _).mpr
  exact prefixLen t (fun _ _ _ => rfl)

theorem FS.increasing (g : Standard A) (v : LimitAt A) (l : i < j)
    (a : FS A i B) (b : FS A j C) : Earlier B C := by
  cases a with
  | limit =>
    rw [b.unique (.limit _)]
    exact topIncreasing l
  | zero => exact False.elim (v.nonzero rfl)
  | @expand L p _ R len t =>
    cases t with
    | pop z =>
      obtain ⟨k,e⟩ := v.active len
      exact False.elim (Nat.ne_of_gt e (z _))
    | copy h s r act d pick =>
      have a := (pickIn d pick).1.candidate ((fullPast (standardIff.mp g) len).canon h) d
      rw [b.unique (.expand len (.copy h s r act d pick))]
      exact outputIncreasing l a.1 _ h s

theorem FS.constant (v : ¬LimitAt A) (a : FS A i B) (b : FS A j C) : B = C := by
  cases a with
  | limit => exact False.elim (v trivial)
  | zero => exact (b.unique (.zero _)).symm
  | @expand L p _ R l t =>
    cases t with
    | pop z => exact (b.unique (.expand l (.pop z))).symm
    | copy h s r act d pick => exact False.elim (v ⟨p,l,h,act.1⟩)

theorem FS.strictIff (g : Standard A) (a : FS A i B) (b : FS A j C) :
    Earlier B C ↔ LimitAt A ∧ i < j := by
  constructor
  · intro l
    have v : LimitAt A := Classical.byContradiction (fun f =>
      earlierIrrefl _ (show Earlier C C by rwa [a.constant f b] at l))
    refine ⟨v,?_⟩
    rcases Nat.lt_trichotomy i j with t|t|t
    · exact t
    · subst j;rw [a.unique b] at l;exact False.elim (earlierIrrefl _ l)
    exact False.elim (earlierIrrefl _ (earlierTrans l (b.increasing g v t a)))
  exact fun ⟨v,l⟩ => a.increasing g v l b

#print axioms outputIncreasing
#print axioms FS.increasing
#print axioms FS.constant
#print axioms FS.strictIff
end IHMS2.Public
