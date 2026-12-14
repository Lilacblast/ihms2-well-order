import IHMS2.InnerBarrier

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

theorem Repeat.innerRoot (rep : Repeat M h r d s) (rx : r < x) (old : Site M j q x)
    (e : Choice M j q (bar M j q x) a)
    (f : Choice M j (sent h j r d q) (liftCode r d (bar M j q x)) b)
    (ih : ∀ i, i < x+d → GoodAt M i) :
    trace M b = trace M (sent h j r d a) := by
  by_cases z : j = 0
  · rw [f.base z,e.base z]
  have pos := Nat.pos_of_ne_zero z
  rcases Nat.lt_trichotomy b (sent h j r d a) with l|l|l
  · obtain ⟨ar,br,jh⟩ := rep.preceding rx old pos e f l
    rw [ar,br,jh,(movesSelf _ _).sentEq,rep.ins.traceBase]
  · rw [l]
  obtain ⟨jh,ar,rq,hit⟩ := rep.following rx old pos e f l
  subst j
  exact False.elim (rep.collision rx old pos e ar rq ih hit)

theorem selfInsertion : ShiftStep := by
  intro M h r d s x rep rx ih j t site b chosen
  obtain ⟨q,old,eq⟩ := rep.pullSite rx site
  subst t
  by_cases mv : Moves h j r q
  · obtain ⟨a,e⟩ := old.choice (rep.valid x)
    have barEq : bar M j (sent h j r d q) (x+d) = liftCode r d (bar M j q x) := by
      rw [mv.sentEq,rep.ins.shiftBar mv.ge]
    rw [barEq] at chosen
    rw [rep.innerRoot rx old e chosen ih,rep.ins.shiftTrace (Nat.le_of_lt rx),sentLoss rep.ins]
    exact ih x (Nat.lt_add_of_pos_right rep.ins.pos) j q old a e
  rw [stays mv] at site chosen
  exact rep.outer rx (staysLe mv) old site chosen ih

theorem copyTests : CopyTests := reproduceTests selfInsertion

theorem generatedCertified {L : Matrix} (g : Generated L) : Certified L :=
  (g.tests copyTests).trials.certify (g.legal copyLegal)

theorem generatedWell (f : Nat → Matrix) (a : ∀ i, Generated (f i)) :
    ¬ ∀ i j, i < j → MatLT (f j) (f i) :=
  onlyNewTrials copyTests f a

#print axioms Repeat.innerRoot
#print axioms selfInsertion
#print axioms copyTests
#print axioms generatedCertified
#print axioms generatedWell
end IHMS2.Copies
