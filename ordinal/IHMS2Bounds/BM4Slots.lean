import IHMS2Bounds.BM4Addresses

/- Reserve one slot in the list k :: w precisely when w is live. The
   remaining slots enumerate all zero matrices, without a bounded search
   for earlier presentations or materializing a possibly huge zero matrix. -/
namespace IHMS2.Address
open Columns Copies Spine Certificate Forest BM4Bridge Engine
variable {m n i j : Nat} {A : Matrix} {w : List Nat}

abbrev Slot := Sum (List Nat) (List Nat)

def selectSlot (m : Nat) : List Nat → Slot
  | [] => .inl []
  | k :: w =>
    if live m w then
      match k with
      | 0 => .inr w
      | k+1 => .inl (k :: w)
    else .inl (k :: w)

def releaseSlot (m : Nat) : Slot → List Nat
  | .inl [] => []
  | .inl (k :: w) => (if live m w then k+1 else k) :: w
  | .inr w => 0 :: w

def ValidSlot (m : Nat) : Slot → Prop
  | .inl _ => True
  | .inr w => live m w = true

theorem selected (m w) : ValidSlot m (selectSlot m w) := by
  cases w with
  | nil => trivial
  | cons k w =>
    cases k <;> cases h : live m w <;> simp [selectSlot,h,ValidSlot]

theorem release_select (m w) : releaseSlot m (selectSlot m w) = w := by
  cases w with
  | nil => rfl
  | cons k w =>
    cases k <;> cases h : live m w <;> simp [selectSlot,h,releaseSlot]

theorem select_release {s : Slot} (v : ValidSlot m s) :
    selectSlot m (releaseSlot m s) = s := by
  cases s with
  | inl w =>
    cases w with
    | nil => rfl
    | cons k w => cases h : live m w <;> simp [selectSlot,releaseSlot,h]
  | inr w =>
    change live m w = true at v
    simp [releaseSlot,selectSlot,v]

theorem zeroBelow (i m) : Below m (Public.zeros i) :=
  Engine.colsBelow (w:=i) (fun _ _ _ _ => rfl) (by omega)

theorem zeroStd (i m) : Box Std m (Public.zeros i) := by
  refine ⟨?_,zeroBelow _ _⟩
  cases i with
  | zero => exact .zero
  | succ k => exact (Public.finiteSharp k).2.2.1

theorem onlyZeros (z : Below 0 A) : Public.zeros A.length = A := by
  have e : SameUntil (fun _ _ => 0) (rows A) A.length :=
    fun _ l _ => (atRow z l (Nat.zero_le _)).symm
  exact (equalLen e).trans (rowsCols _)

theorem zeroLT (l : i < j) : MatLT (Public.zeros i) (Public.zeros j) :=
  prefixLen l (fun _ _ _ => rfl)

theorem zeroIff : MatLT (Public.zeros i) (Public.zeros j) ↔ i < j := by
  refine ⟨fun h => ?_,zeroLT⟩
  rcases Nat.lt_trichotomy i j with a|a|a
  · exact a
  · subst j; exact False.elim (matIrrefl h)
  exact False.elim (matAsym h (zeroLT a))

theorem zeroPositive (p : positive m A) (i) : MatLT (Public.zeros i) A := by
  have z := (Crown.rowSegment (zeroStd i 0).1 0).mp (zeroBelow _ _)
  rcases matTri A (start 0) with l|e|r
  · exact False.elim (p.2 ((Crown.rowSegment p.1.1 0).mpr l))
  · rw [e]; exact z
  exact matTrans z r

#print axioms release_select
#print axioms select_release
#print axioms zeroPositive
end IHMS2.Address
