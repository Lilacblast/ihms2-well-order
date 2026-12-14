import IHMS2.EarlierRoot

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

def Moves (h j r u : Nat) := r < u ∨ (r = u ∧ h ≤ j)

def sent (h j r d u : Nat) := if r < u ∨ (r = u ∧ h ≤ j) then u+d else u

theorem Moves.ge (e : Moves h j r u) : r ≤ u := by unfold Moves at e;omega

theorem movesOf (e : r < u) : Moves h j r u := .inl e

theorem Moves.sentEq (e : Moves h j r u) (d) : sent h j r d u = u+d := if_pos e

theorem stays (e : ¬Moves h j r u) (d) : sent h j r d u = u := if_neg e

theorem staysOf (e : u < r) : ¬Moves h j r u := by unfold Moves;omega

theorem staysLe (e : ¬Moves h j r u) : u ≤ r := by unfold Moves at e;omega

theorem sentLt : sent h j r d u < sent h j r d x ↔ u < x := by
  unfold sent;split <;> split <;> omega

theorem sentLe : sent h j r d u ≤ sent h j r d x ↔ u ≤ x := by
  rw [← Nat.not_lt,← Nat.not_lt (a:=x) (b:=u),sentLt]

theorem sentBound (h j r d u) : u ≤ sent h j r d u ∧ sent h j r d u ≤ u+d := by
  unfold sent;split <;> omega

theorem sentLoss (e : Insert M M r d h) :
    Loses (trace M (sent h j r d u)) (liftCode r d A) ↔ Loses (trace M u) A := by
  have eq : trace M (sent h j r d u) = liftCode r d (trace M u) := by
    by_cases move : Moves h j r u
    · rw [move.sentEq,e.shiftTrace move.ge]
    rw [stays move,fixedTrace _ _ (staysLe move)]
  rw [eq,liftSign]

namespace Insert
variable (a : Insert M M r d h)
include a

theorem oldDad (rx : r < x) (ur : u ≤ r) :
    dad M j u = dad M j (x+d) ↔ dad M j u = dad M j x := by
  have eq : (dad M j u).map (jump r d) = dad M j u := by
    cases t : dad M j u with
    | none => rfl
    | some v => simp [jump,Nat.lt_of_lt_of_le (dadPath t).2 ur]
  rw [a.father rx]
  exact ⟨fun l => optJumpInj (eq.trans l), fun l => by rw [← l,eq]⟩

theorem staysMatch (rx : r < x) (e : ¬Moves h j r u) :
    Match M j u (x+d) ↔ Match M j u x := by
  have ur := staysLe e
  have route : u ∈ path M j (x+d) ↔ u ∈ path M j x := by
    rcases Nat.lt_or_eq_of_le ur with t|t
    · exact a.outside (Nat.le_of_lt rx) t _
    subst u
    have low : j < h := by unfold Moves at e;omega
    rw [a.middle (Nat.le_of_lt rx) (Nat.le_refl _) (Nat.lt_add_of_pos_right a.pos)]
    exact ⟨fun t => t.2.2,fun t => ⟨Nat.le_of_lt low,priorRows a.link (Nat.le_of_lt low),t⟩⟩
  have high (z : dad M j u = dad M j x) (k) (l : j < k) : M k (x+d) = M k x := by
    apply a.off (Nat.le_of_lt rx);intro m
    have mem := pastMem.mpr ⟨priorRows m (by omega : j+1 ≤ k+1),rx⟩
    rw [← sharedPast z] at mem
    exact Nat.not_lt_of_ge ur (pastMem.mp mem).2
  constructor
  · intro t
    have z := (a.oldDad rx ur).mp t.chain.2
    exact ⟨⟨route.mp t.chain.1,z⟩,fun k l => (t.tail k l).trans (high z k l)⟩
  intro t
  exact ⟨⟨route.mpr t.chain.1,(a.oldDad rx ur).mpr t.chain.2⟩,
    fun k l => (t.tail k l).trans (high t.chain.2 k l).symm⟩

theorem movesDad (b : Moves h j r u) :
    dad M j (u+d) = (dad M j u).map (jump r d) := by
  rcases b with l|⟨rfl,v⟩
  · exact a.father l _
  rw [a.highDad v]
  cases t : dad M j r with
  | none => rfl
  | some z => simp [jump,(dadPath t).2]

theorem movesMatch (rx : r < x) (b : Moves h j r u) :
    Match M j (u+d) (x+d) ↔ Match M j u x := by
  have compare (l : dad M j u = dad M j x) (i) (ji : j < i)
      (old : ∀ k, j < k → k < i → M k u = M k x) :
      M i (u+d) = M i (x+d) ↔ M i u = M i x := by
    rcases b with t|⟨t,v⟩
    · have f := a.internalCompare t rx l ji old
      have g := a.internalCompare rx t l.symm ji (fun k y z => (old k y z).symm)
      omega
    rw [a.top (by omega) (by omega),a.top (by omega) (by omega)]
  constructor
  · intro t
    have old := (a.projected rx b.ge t.chain).2
    refine ⟨old,?_⟩;intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro low
      exact (compare old.2 i low (fun k y z => ih _ z y)).mp (t.tail i low)
  intro t
  refine ⟨⟨(a.inner b.ge _).mpr t.chain.1,?_⟩,?_⟩
  · rw [a.movesDad b,a.father rx,t.chain.2]
  intro k l
  exact (compare t.chain.2 k l (fun i y _ => t.tail i y)).mpr (t.tail k l)

theorem sentMatch (rx : r < x) :
    Match M j (sent h j r d u) (x+d) ↔ Match M j u x := by
  by_cases b : Moves h j r u
  · rw [b.sentEq];exact a.movesMatch rx b
  rw [stays b];exact a.staysMatch rx b

#print axioms sentMatch
end Insert
end IHMS2.Copies
