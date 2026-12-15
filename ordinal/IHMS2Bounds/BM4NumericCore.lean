import IHMS2Bounds.BM4GuardCore
import IHMS2Bounds.BM4WordCode

/- A single subset of N codes an arbitrary relation on numbers and tables.
   The guard provides the minimum theorem even for incorrect graphs. -/
namespace IHMS2.Address
open Engine WordCode

def key (i : Nat) (d : Data) := WordCode.encode (i :: d.map WordCode.encode)
def unpack (n : Nat) : Option (Nat × Data) :=
  match WordCode.decode n with
  | [] => none
  | i :: w => some (i, w.map WordCode.decode)

theorem keySpec (i d) : unpack (key i d) = some (i,d) := by
  simp [unpack,key,decode_encode,List.map_map,Function.comp_def]

theorem uniqueKey {i j d e} (h : key i d = key j e) : i = j ∧ d = e := by
  have t := congrArg unpack h
  simpa only [keySpec,Option.some.injEq,Prod.mk.injEq] using t

def graph (X : Nat → Prop) : Table := fun i d => X (key i d)
def encodeGraph (G : Table) (n : Nat) := ∃ i d, key i d = n ∧ G i d

theorem recoverGraph (G : Table) : graph (encodeGraph G) = G := by
  funext i d
  apply propext
  constructor
  · rintro ⟨j,e,u,v⟩
    obtain ⟨rfl,rfl⟩ := uniqueKey u
    exact v
  exact fun v => ⟨i,d,rfl,v⟩

/-- Only X and P are second-sort variables in the statement after coding lists. -/
def Scheme (m : Nat) := ∀ X P : Nat → Prop, (∃ n, P n) →
  ∃ i, P i ∧ ∀ j, Edge m (graph X) j i → ¬ P j

theorem scheme (m : Nat) : Scheme m := fun X => edgeMinimum m (graph X)

theorem specialize (m : Nat) (s : Scheme m) (G : Table) : Minimum (Edge m G) := by
  have h : Minimum (Edge m (graph (encodeGraph G))) := s (encodeGraph G)
  rwa [recoverGraph] at h

#print axioms scheme
#print axioms specialize
end IHMS2.Address
