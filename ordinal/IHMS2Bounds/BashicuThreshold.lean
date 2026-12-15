import IHMS2Bounds.BashicuReach
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

/-- The first failing row in the ascending-threshold loop. -/
structure Threshold (M : Rows) (s h p : Nat) (a : Nat → Nat) : Prop where
  start : a s = h
  scan : ∀ x, s < x → x < p → ∀ j, j < a x ↔
    j < h ∧ ∀ u, u ≤ j → ∃ y, Engine.parent M u x = some y ∧ s ≤ y ∧ u < a y

variable {a : Nat → Nat}

theorem viaParent (l : s < x) :
    s ∈ path M (j+1) x ↔ ∃ y, Engine.parent M j x = some y ∧ s ∈ path M (j+1) y := by
  rw [Engine.parentEq]
  have eq : s ∈ past M (j+1) x ↔ s ∈ path M (j+1) x := by simp [pastMem,l]
  rw [← eq]
  cases q : dad M j x with
  | none => simp [nonePast.mp q]
  | some y => simp [atDad q]

theorem Threshold.iff (t : Threshold M s h p a) (l : s ≤ x) (v : x < p) :
    j < a x ↔ j < h ∧ s ∈ path M (j+1) x := by
  induction x using Nat.strongRecOn generalizing j with
  | ind x ih =>
    rcases Nat.eq_or_lt_of_le l with rfl|lt
    · simp [t.start,memLast]
    rw [t.scan _ lt v]
    refine and_congr_right (fun jh => ⟨?_,?_⟩)
    · intro f
      obtain ⟨y,d,b,k⟩ := f j (Nat.le_refl _)
      have e := d
      rw [Engine.parentEq] at e
      have := (dadPath e).2
      exact (viaParent lt).mpr ⟨y,d,((ih y this b (by omega)).mp k).2⟩
    intro m u uj
    obtain ⟨y,d,k⟩ := (viaParent (M:=M) (j:=u) lt).mp (priorRows m (by omega))
    have e := d
    rw [Engine.parentEq] at e
    have := (dadPath e).2
    exact ⟨y,d,pathLimit k,(ih y this (pathLimit k) (by omega)).mpr ⟨by omega,k⟩⟩

theorem existsTable (M : Rows) (s h p : Nat) : ∃ a, Threshold M s h p a := by
  have ex (x) := leastWitness (p:=fun j => h ≤ j ∨ s ∉ path M (j+1) x)
    ⟨h,Or.inl (Nat.le_refl _)⟩
  let a x := (ex x).choose
  have rule (x j) : j < a x ↔ j < h ∧ s ∈ path M (j+1) x := by
    have b := (ex x).choose_spec
    constructor
    · intro t
      have k : ¬(h ≤ j ∨ s ∉ path M (j+1) x) := fun v => Nat.not_le_of_gt t (b.2 j v)
      exact ⟨Nat.lt_of_not_ge (fun v => k (.inl v)),Classical.byContradiction (fun m => k (.inr m))⟩
    rintro ⟨u,m⟩
    apply Nat.lt_of_not_ge;intro v
    exact b.1.elim (fun l => by change h ≤ a x at l;omega)
      (fun f => f (priorRows m (Nat.succ_le_succ v)))
  refine ⟨a,?_,?_⟩
  · have e (j) : j < a s ↔ j < h := by simp [rule,memLast]
    exact Nat.le_antisymm (Nat.le_of_not_gt fun l => Nat.lt_irrefl _ ((e h).mp l))
      (Nat.le_of_not_gt fun l => Nat.lt_irrefl _ ((e _).mpr l))
  intro x l _ j
  rw [rule]
  refine and_congr_right (fun jh => ⟨?_,?_⟩)
  · intro m u uj
    obtain ⟨y,d,k⟩ := (viaParent (M:=M) (j:=u) l).mp (priorRows m (by omega))
    exact ⟨y,d,pathLimit k,(rule y u).mpr ⟨by omega,k⟩⟩
  intro f
  obtain ⟨y,d,_,k⟩ := f j (Nat.le_refl _)
  exact (viaParent l).mpr ⟨y,d,((rule y j).mp k).2⟩

#print axioms Threshold.iff
#print axioms existsTable
end IHMS2.Bashicu
