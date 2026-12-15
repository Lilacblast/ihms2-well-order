import IHMS2Bounds.BashicuGap
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

open Ridge
variable {xs : List Matrix} {X D E : Matrix}

noncomputable def translate (xs : List Matrix) (D : Matrix) :=
  xs.foldr addTree D

theorem shiftStd (x : Trees xs) (d : Std D) : Std (translate xs D) := by
  induction xs with
  | nil => exact d
  | cons _ _ ih => exact (addTreeSpec x.head (ih x.tail)).1

theorem shiftUp (x : Trees xs) (d : Std D) (l : MatLT D E) :
    MatLT (translate xs D) (translate xs E) := by
  induction xs with
  | nil => exact l
  | cons _ _ ih => exact addTreeUp _ (shiftStd x.tail d) (ih x.tail)

theorem shiftSmall (x : Trees xs) (o : Sorted xs) (a : Tree A) (u : MatLT xs.flatten A)
    (d : earlier D A) : earlier (translate xs D) A := by
  induction xs with
  | nil => exact d
  | cons B xs ih =>
    have r := ih x.tail (List.pairwise_cons.mp o).2 (matTrans (lexFlatten (tailLex o) x.tail x) u)
    have z : MatLT B A := by
      rw [List.flatten_cons] at u
      rcases matTri B A with lt|eq|gt
      · exact lt
      · subst B;exact False.elim (extendsPre _ _ u)
      exact False.elim (matAsym u (extendRight gt _))
    exact ⟨shiftStd x d.1,addTreeBelow x.head a z r⟩

theorem shiftZero (x : Trees xs) (o : Sorted xs) : translate xs [] = xs.flatten := by
  induction xs with
  | nil => rfl
  | cons B xs ih =>
    change addTree B (translate xs []) = _
    rw [ih x.tail (List.pairwise_cons.mp o).2,List.flatten_cons]
    unfold addTree
    rw [if_pos (matTrans (lexFlatten (tailLex o) x.tail x)
      (beforeOne B (assemble x.tail (List.pairwise_cons.mp o).2)))]

theorem interval (a : Tree A) (g : Gap A p h s X) :
    ∃ φ : Matrix → Matrix, (∀ D, earlier D A → Gap A p h s (φ D)) ∧
      ∀ D E, Std D → MatLT D E → MatLT (φ D) (φ E) := by
  obtain ⟨xs,x,o,rfl⟩ := factor g.1
  refine ⟨translate xs,fun D d => ?_,fun _ _ u v => shiftUp x u v⟩
  obtain ⟨st,l⟩ := shiftSmall x o a g.2.1 d
  refine ⟨st,l,fun k => ?_⟩
  cases D with
  | nil => rw [shiftZero x o];exact g.2.2 k
  | cons c cs =>
    have t := shiftUp x (D:=[]) (E:=c::cs) .zero .shorter
    rw [shiftZero x o] at t
    exact matTrans (g.2.2 k) t

#print axioms interval
end IHMS2.Bashicu
