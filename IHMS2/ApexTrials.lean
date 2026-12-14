import IHMS2.CertifiedProgram

namespace IHMS2.Copies
open Columns Spine
variable {Y : Rows} {n j p h s : Nat} {L : Matrix}

def topRows (n : Nat) := rows [zero,ones n]

@[simp] theorem topFirst (n j) : topRows n j 0 = 0 := rfl
@[simp] theorem topSecond (n j) : topRows n j 1 = if j < n then 1 else 0 := rfl

theorem topDad {j n} (l : j < n) : dad (topRows n) j 1 = some 0 := by
  induction j with
  | zero =>
    apply dadOfGap
    · exact pastMem.mpr ⟨List.mem_range.mpr (by omega),by omega⟩
    · simp [l]
    intro x a b
    have := (pastMem.mp a).2
    omega
  | succ j ih =>
    have d := ih (by omega)
    apply dadOfGap
    · exact pastMem.mpr (dadPath d)
    · simp [l]
    intro x a b
    have := (pastMem.mp a).2
    omega

theorem topMountain (n) : Mountain (topRows n) 1 := by
  constructor
  · intro j x l
    rcases Nat.eq_or_lt_of_le l with a|a
    · subst x
      by_cases v : j < n
      · rw [topDad v];simp [v]
      have e : topRows n j 1 = 0 := by simp [v]
      rw [dadWhenZero e,e];rfl
    have eq : x = 0 := by omega
    subst x
    rw [dadWhenZero (topFirst n j)];rfl
  intro j x y yw m k hi _
  have l := pathLimit m.1
  rcases Nat.lt_or_eq_of_le l with a|a
  · have ex : x = 0 := by omega
    have ey : y = 1 := by omega
    subst x y
    have q := m.2
    rw [dadWhenZero (topFirst n j)] at q
    have kn : ¬ k < n := by
      intro v;rw [topDad (Nat.lt_trans hi v)] at q;contradiction
    simp [kn]
  rw [a];exact Nat.le_refl _

theorem apexLegal (n) : Legal [zero,ones n] := by
  intro i l
  change i < 2 at l
  exact (topMountain n).shorter (by omega)

theorem posDad (g : Mountain Y p) (v : 0 < Y h p) : ∃ s, dad Y h p = some s := by
  have u := g.canon h p (Nat.le_refl _)
  cases d : dad Y h p with
  | none => simp [d] at u;omega
  | some s => exact ⟨s,rfl⟩

theorem apexTests (n) : Tests [zero,ones n] := by
  intro Y p h pw g pre inc off
  change p < 2 at pw
  have pos : 0 < Y h p := by omega
  obtain ⟨s,e⟩ := posDad g pos
  have l := (dadPath e).2
  have xp : p = 1 := by omega
  have xs : s = 0 := by omega
  subst s p
  obtain ⟨r,pick⟩ := pickExists (g.canon h) pos
  have le := (pickIn e pick).1.bound (g.canon h) e
  have z : r = 0 := by omega
  subst r
  have left (j) : Y j 0 = 0 := pre.pre 0 (by omega) j
  have one := zeroDelta (g.canon h) e (ordinaryRoot e).1
  rw [left] at one
  change Y h 1 = (if h < n then 1 else 0) + 1 at inc
  have low : n ≤ h := by split at inc <;> omega
  have eq : rootCopy h (fun j => Y j 1) (fun j => Y j 0) = ones n := by
    funext j;unfold rootCopy
    split
    next u => exact pre.below j u
    next u => simp [ones,left,show ¬j < n by omega]
  have eq2 : output Y h 1 0 0 1 = [zero,ones n] := by
    have a : cols Y 0 1 = [zero] := by
      rw [stepCols,funext left];rfl
    change cols Y 0 1 ++ cols (blockStream Y h 1 0 0) 0 (0+1) = _
    rw [a,stepCols,blockFirst g e (ordinaryRoot e).1,eq];rfl
  refine ⟨1,_,Next.copy h 0 0 ⟨pos,off⟩ e pick,?_⟩
  rw [eq2];exact matIrrefl

#print axioms apexLegal
#print axioms apexTests

def CopyLegal := ∀ {M : Rows} {p h s r k : Nat}, Mountain M p →
  Active h (fun j => M j p) → dad M h p = some s → IsPicked M h p r →
  Legal (output M h p s r k)

def CopyTests := ∀ {M : Rows} {p h s r k : Nat}, Mountain M p →
  Active h (fun j => M j p) → dad M h p = some s → IsPicked M h p r →
  Tests (cols M 0 (p+1)) → ∀ i, p ≤ i → i < (output M h p s r k).length →
  Pass (output M h p s r k) i

theorem Generated.legal (copy : CopyLegal) (gen : Generated L) : Legal L := by
  cases gen with
  | apex n => exact apexLegal _
  | move _ g step =>
    cases step with
    | pop => exact legalCols (fun _ l => g.shorter (Nat.le_of_lt l))
    | copy _ _ _ a e pick => exact copy g a e pick

theorem Generated.tests (copy : CopyTests) (gen : Generated L) : Tests L := by
  induction gen with
  | apex n => exact apexTests _
  | @move M p k R gen g step ih =>
    intro Y i h iw
    suffices Pass R i from this Y h
    rcases Nat.lt_or_ge i p with l|l
    · exact ih.prefix g step l
    cases step with
    | pop => rw [colsSize] at iw;omega
    | copy _ _ _ a e pick => exact copy g a e pick ih i l iw

theorem fromCopies (legal : CopyLegal) (tests : CopyTests)
    (f : Nat → Matrix) (a : ∀ i, Generated (f i)) :
    ¬ ∀ i j, i < j → MatLT (f j) (f i) :=
  legalTestsWell f (fun i => ⟨a i,(a i).legal legal,(a i).tests tests⟩)

#print axioms fromCopies
end IHMS2.Copies
