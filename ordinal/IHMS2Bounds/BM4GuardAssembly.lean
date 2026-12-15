import IHMS2Bounds.BM4Guard
import IHMS2Bounds.BM4NumericCore

namespace IHMS2.Address
open Columns Copies Certificate Forest Bashicu BM4Bridge

/-- The exact output needed from embedMinimum after forgetting its upper seed. -/
def BoundedImages :=
  ∀ m, ∃ f : Nat → Item, ∀ i j, Edge m (chart m) i j ↔ Earlier (f i) (f j)

theorem fromImages (u : BoundedImages) : Layers := by
  intro m
  obtain ⟨f,lt⟩ := u m
  have h (A : Matrix) : ∃ i, Box Std m A → matrix m i = A := by
    by_cases e : Box Std m A
    · obtain ⟨i,v⟩ := Address.onto e
      exact ⟨i,fun _ => v⟩
    exact ⟨0,fun a => False.elim (e a)⟩
  let j (A : Matrix) := Classical.choose (h A)
  have eq (A) (e : Box Std m A) : matrix m (j A) = A := Classical.choose_spec (h A) e
  refine ⟨fun A => code (f (j A)),⟨fun A _ => fromBM4 (f (j A)).property,?_⟩⟩
  intro A B a b l
  apply ltOfEarlier
  apply (lt _ _).mp
  rw [edgeIff,cmpIff,eq A a,eq B b]
  exact l

theorem toImages (u : Layers) : BoundedImages := by
  intro m
  obtain ⟨g,h⟩ := u m
  have hit (i) := (domain _).mp (h.target _ (member m i))
  let f := fun i => Classical.choose (hit i)
  have eq (i) : code (f i) = g (matrix m i) := Classical.choose_spec (hit i)
  refine ⟨f,?_⟩
  intro i j
  rw [edgeIff,cmpIff,bm4_iff,eq,eq]
  constructor
  · exact h.mono _ _ (member _ _) (member _ _)
  intro l
  rcases matTri (matrix m i) (matrix m j) with p|p|p
  · exact p
  · rw [p] at l
    exact False.elim (matIrrefl l)
  · exact False.elim (matAsym l (h.mono _ _ (member _ _) (member _ _) p))

theorem imagesIff : BoundedImages ↔ Layers := ⟨fromImages,toImages⟩

theorem asItems (u : BoundedImages) :
    ∃ f : Subtype Std → Item, (∀ y, ∃ x, f x = y) ∧
      (∀ x y, f x = f y → x = y) ∧
      ∀ x y, MatLT x.val y.val ↔ Earlier (f x) (f y) := by
  obtain ⟨g,h,_,surj⟩ := rankIso (fromImages u)
  have hit (x : Subtype Std) := (domain _).mp (h.target _ x.property)
  let f := fun x => Classical.choose (hit x)
  have eq (x) : code (f x) = g x.val := Classical.choose_spec (hit x)
  have step (x y : Subtype Std) (e : MatLT x.val y.val) : Earlier (f x) (f y) := by
    rw [bm4_iff,eq,eq]
    exact h.mono _ _ x.property y.property e
  refine ⟨f,?_,?_,?_⟩
  · intro y
    obtain ⟨A,v,a⟩ := surj (code y) (fromBM4 y.property)
    exact ⟨⟨A,v⟩,codeInj ((eq _).trans a)⟩
  · intro x y e
    rcases matTri x.val y.val with l|l|l
    · exact False.elim (matIrrefl (ltOfEarlier (e ▸ step x y l : Earlier (f y) (f y))))
    · exact Subtype.ext l
    · exact False.elim (matIrrefl (ltOfEarlier (e ▸ step y x l : Earlier (f y) (f y))))
  intro x y
  refine ⟨step x y,fun l => ?_⟩
  rcases matTri x.val y.val with p|p|p
  · exact p
  · have e : x = y := Subtype.ext p
    subst x
    exact False.elim (matIrrefl (ltOfEarlier l))
  · exact False.elim (matAsym (ltOfEarlier l) (ltOfEarlier (step _ _ p)))

/-- Substituting the graph of the actual decoder in the two-set scheme. -/
def graphCode (m : Nat) := encodeGraph (chart m)

theorem onCodes (m i j : Nat) :
    Edge m (graph (graphCode m)) i j ↔ cmp m i j = true := by
  rw [graphCode, recoverGraph,edgeIff]

theorem exactMinimum (m : Nat) (s : Scheme m) :
    Minimum (fun i j => cmp m i j = true) := by
  intro P h
  obtain ⟨i,pi,u⟩ := s (graphCode m) P h
  exact ⟨i,pi,fun j l => u j ((onCodes m j i).mpr l)⟩

/-- No comparability proof in the source calculus is needed. -/
theorem totalCodes (m i j : Nat) :
    i = j ∨ cmp m i j = true ∨ cmp m j i = true := by
  simpa only [edgeIff] using (guardedOrder m).2.2 i j

theorem viaNumbers (cover : ∀ m, ∃ f : Nat → Item,
    ∀ i j, cmp m i j = true ↔ Earlier (f i) (f j)) :
    ∃ f : Subtype Std → Item, (∀ y, ∃ x, f x = y) ∧
      (∀ x y, f x = f y → x = y) ∧
      ∀ x y, MatLT x.val y.val ↔ Earlier (f x) (f y) := by
  apply asItems
  intro m
  obtain ⟨f,p⟩ := cover m
  exact ⟨f,fun i j => edgeIff.trans (p i j)⟩

#print axioms onCodes
#print axioms exactMinimum
#print axioms totalCodes
#print axioms viaNumbers
#print axioms imagesIff
#print axioms asItems
end IHMS2.Address
