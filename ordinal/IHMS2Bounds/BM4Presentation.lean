import IHMS2Bounds.BM4Slots
import IHMS2Bounds.BM4WordCode

namespace IHMS2.Address
open Columns Copies Spine Certificate Forest BM4Bridge Engine WordCode
variable {m i j : Nat} {A : Matrix} {w : List Nat}

/-- Only a specification. Evaluation of the comparator never builds Public.zeros. -/
def denote (m : Nat) : Slot → Matrix
  | .inl w => Public.zeros (WordCode.encode w)
  | .inr w => Engine.read (group m w)

def compareSlots (m : Nat) : Slot → Slot → Bool
  | .inl a, .inl b => decide (WordCode.encode a < WordCode.encode b)
  | .inl _, .inr _ => true
  | .inr _, .inl _ => false
  | .inr a, .inr b => matLT (group m a) (group m b)

theorem denoteGood {s} (v : ValidSlot m s) : Box Std m (denote m s) := by
  cases s with
  | inl a => exact zeroStd _ _
  | inr a => exact (liveIff.mp v).1.1

theorem denoteInjective {s t} (v : ValidSlot m s) (u : ValidSlot m t)
    (e : denote m s = denote m t) : s = t := by
  cases s <;> cases t
  · simp only [denote] at e
    have k := congrArg List.length e
    simp only [Public.zeros,colsSize] at k
    simpa only [decode_encode] using congrArg (Sum.inl (β:=List Nat)) (congrArg WordCode.decode k)
  · simp only [denote] at e
    exact False.elim ((liveIff.mp u).1.2 (e ▸ zeroBelow _ _))
  · simp only [denote] at e
    exact False.elim ((liveIff.mp v).1.2 (e.symm ▸ zeroBelow _ _))
  · exact congrArg Sum.inr ((liveIff.mp v).2.symm.trans
      ((congrArg (address m) e).trans (liveIff.mp u).2))

theorem slotSign {s t} (v : ValidSlot m s) (u : ValidSlot m t) :
    compareSlots m s t = true ↔ MatLT (denote m s) (denote m t) := by
  cases s <;> cases t
  · simp only [compareSlots,decide_eq_true_eq,denote,zeroIff]
  · exact iff_of_true rfl (zeroPositive (liveIff.mp u).1 _)
  · exact iff_of_false (by simp [compareSlots]) (matAsym (zeroPositive (liveIff.mp v).1 _))
  · exact matSign (properGroup _ _) (properGroup _ _)

def slot (m i : Nat) := selectSlot m (WordCode.decode i)
def matrix (m i : Nat) := denote m (slot m i)
def cmp (m i j : Nat) := compareSlots m (slot m i) (slot m j)

theorem member (m i) : Box Std m (matrix m i) := denoteGood (selected _ _)

theorem cmpIff : cmp m i j = true ↔ MatLT (matrix m i) (matrix m j) :=
  slotSign (selected _ _) (selected _ _)

theorem injective (e : matrix m i = matrix m j) : i = j := by
  have k := denoteInjective (selected m (WordCode.decode i)) (selected m (WordCode.decode j)) e
  have d := congrArg (releaseSlot m) k
  rw [release_select, release_select] at d
  simpa only [encode_decode] using congrArg WordCode.encode d

theorem slotOnto {s} (v : ValidSlot m s) : ∃ i, slot m i = s := by
  exact ⟨WordCode.encode (releaseSlot m s),by rw [slot,decode_encode,select_release v]⟩

theorem onto (h : Box Std m A) : ∃ i, matrix m i = A := by
  by_cases e : Below 0 A
  · obtain ⟨i,q⟩ := slotOnto (m:=m) (s:=.inl (WordCode.decode A.length)) trivial
    exact ⟨i,by rw [matrix,q,denote,encode_decode,onlyZeros e]⟩
  obtain ⟨i,q⟩ := slotOnto (m:=m) (s:=.inr (address m A)) (liveAddress ⟨h,e⟩)
  exact ⟨i,by rw [matrix,q,denote,readAddress h.2]⟩

theorem presentation (m : Nat) :
    (∀ i, Box Std m (matrix m i)) ∧
    (∀ A, Box Std m A → ∃ i, matrix m i = A ∧ ∀ j, matrix m j = A → j = i) ∧
    ∀ i j, cmp m i j = true ↔ MatLT (matrix m i) (matrix m j) := by
  refine ⟨member m,?_,fun _ _ => cmpIff⟩
  intro A h
  obtain ⟨i,e⟩ := onto h
  exact ⟨i,e,fun _ d => injective (d.trans e.symm)⟩

#print axioms cmpIff
#print axioms presentation
end IHMS2.Address
