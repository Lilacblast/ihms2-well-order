import IHMS2Bounds.BashicuSparseStep
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

open Routes

def Light (A : Matrix) := Term short A ∧ Sparse (rows A) A.length

theorem Light.step (a : Light A) (m : Move A B) : Light B := by
  obtain ⟨ne,k,f⟩ := m
  cases f with
  | zero => contradiction
  | @expand A p _ _ w t =>
    have u := a.2
    rw [w] at u
    cases t with
    | pop z =>
      refine ⟨.pop a.1 w z,?_⟩
      rw [colsSize]
      exact u.transfer (colsPrefix _ _) (by omega)
    | copy h s r act e q =>
      have g := a.1.sound.1.domain.1 p (by omega)
      obtain rfl := u.ordinary g act e q
      refine ⟨.next a.1 w act e k,?_⟩
      rw [isOutput g e (ordinaryRoot e),colsSize]
      exact (u.rolling g act e _).transfer (colsPrefix _ _) (Nat.le_refl _)

theorem Light.walk (a : Light A) (t : Walk A k B) : Light B := by
  induction t with
  | stay => exact a
  | go m _ ih => exact ih (a.step m)

theorem Light.lower (a : Light A) (b : Std B) (l : ¬MatLT A B) : Light B :=
  a.walk ((allAbove b (validStd a.1.sound.1).choose_spec).mpr l).choose_spec

theorem Light.initial (a : Light A) (b : Std B) (l : MatLT B A) : Light B :=
  a.lower b (matAsym l)

theorem monoLine (a : Std A) (b : Below 1 A) : Light A := by
  have x : Light (Crown.diag 1 A.length) := by
    refine ⟨diagOrdinary _ _,fun i l j v z => False.elim ?_⟩
    rw [atRow (Crown.diagValid 1 A.length).bound l v] at z;omega
  exact x.lower a (Crown.diagMajor ⟨a.domain.1,b⟩)

#print axioms Light.step
#print axioms Light.lower
#print axioms monoLine
end IHMS2.Bashicu
