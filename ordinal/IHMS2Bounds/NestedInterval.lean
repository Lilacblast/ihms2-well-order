import IHMS2Bounds.ReachCriterion
namespace IHMS2.Routes
open Columns Copies Certificate
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
theorem preNoninc (p : A <+: B) : ¬MatLT B A := fun l => matIrrefl (prefixLess p l)

theorem ascentEq (l : ¬MatLT A B) (r : ¬MatLT B A) : A = B :=
  ((matTri A B).resolve_left l).resolve_right r

theorem Move.nested (a : Move A B) (b : Move A C) : B <+: C ∨ C <+: B := by
  obtain ⟨_,i,x⟩ := a
  obtain ⟨_,j,y⟩ := b
  rcases Nat.lt_or_ge i j with e|e
  · exact .inl (FS.nested x y (Nat.le_of_lt e))
  exact .inr (FS.nested y x e)

theorem interval (g : Valid n A) (b : Move A B) (c : Reaches A C) (v : MatLT C A) :
    ¬MatLT C B ↔ B <+: C := by
  refine ⟨fun t => ?_,preNoninc⟩
  obtain ⟨k,w⟩ := c
  cases w with
  | stay => exact False.elim (matIrrefl v)
  | @go _ D _ _ f r =>
    suffices low : ¬ MatLT B C → B <+: C from by
      rcases b.nested f with h|h
      · rcases r.pinned h with p|⟨u,_,l⟩
        · exact p
        exact low ((Reaches.noninc ⟨u,l⟩) (b.valid g))
      exact low (fun e => (Reaches.noninc ⟨_,r⟩) (f.valid g) (prefixLess h e))
    intro z
    rw [ascentEq t z]
    exact List.prefix_refl _

theorem finiteBachmann (g : Valid n A) (b : Move A B) (c : Reaches A C)
    (v : MatLT C A) (l : MatLT B C) (f : Move C D) : B <+: D :=
  f.keeps ((interval g b c v).mp (matAsym l)) (fun e => by subst C;exact matIrrefl l)

theorem exactWindow (a : Public.Standard (some A)) (b : Public.FS (some A) i (some B))
    (c : Public.Standard (some C)) (v : MatLT C A) :
    ¬ MatLT C B ↔ B <+: C := by
  obtain ⟨n,d⟩ := stdBounded a
  have g : Valid n A := ⟨a.domain.1,d⟩
  have ne : A ≠ [] := by intro e;subst A;cases v
  exact interval g ⟨ne,i,b⟩ ((allAbove c g).mpr (matAsym v)) v

#print axioms interval
#print axioms finiteBachmann
#print axioms exactWindow
end IHMS2.Routes
