import IHMS2Bounds.BM4GuardCore
import IHMS2Bounds.BM4Presentation

namespace IHMS2.Address
open Columns Copies Spine Certificate Forest BM4Bridge Engine
variable {m i j : Nat}

def payload (m i : Nat) := pack (m+1) (matrix m i)
def chart (m : Nat) : Table := fun i d => d = payload m i

theorem readPayload (m i) : Engine.read (payload m i) = matrix m i :=
  packId (fun x hx k hk => (member m i).2 x hx k (by omega))

theorem validPayload (m i) : Witness m (chart m) i (payload m i) := by
  refine ⟨rfl,?_⟩
  rw [readPayload]
  exact ⟨finiteIff.mpr (generatedCertified (Public.standardIff.mp (member m i).1)),(member m i).2⟩

theorem edgeIff : Edge m (chart m) i j ↔ cmp m i j = true := by
  rw [cmpIff]
  constructor
  · intro h
    simpa only [readPayload] using h.2.2 _ _ (validPayload m i) (validPayload m j)
  intro h
  refine ⟨⟨_,validPayload m i⟩,⟨_,validPayload m j⟩,?_⟩
  rintro d e ⟨rfl,_⟩ ⟨rfl,_⟩
  rwa [readPayload,readPayload]

theorem guardedOrder (m : Nat) :
    Minimum (Edge m (chart m)) ∧
    (∀ i j k, Edge m (chart m) i j → Edge m (chart m) j k → Edge m (chart m) i k) ∧
    ∀ i j, i = j ∨ Edge m (chart m) i j ∨ Edge m (chart m) j i := by
  refine ⟨edgeMinimum _ _,?_,?_⟩
  · simp only [edgeIff,cmpIff]
    exact fun _ _ _ => matTrans
  simp only [edgeIff,cmpIff]
  intro i j
  rcases matTri (matrix m i) (matrix m j) with h|h|h
  · exact .inr (.inl h)
  · exact .inl (injective h)
  · exact .inr (.inr h)

#print axioms guardedOrder
end IHMS2.Address
