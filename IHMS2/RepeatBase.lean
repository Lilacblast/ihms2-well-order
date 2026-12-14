import IHMS2.TrialSite

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

theorem Site.unique (a : Site M h s p) (b : Site M j t p) : h = j ∧ s = t := by
  have e : h = j := by
    rcases Nat.lt_trichotomy h j with v|v|v
    · exact False.elim (b.free h v s a.near.2.1 a.near.1)
    · exact v
    exact False.elim (a.free j v t b.near.2.1 b.near.1)
  subst j
  exact ⟨rfl,Nat.le_antisymm (b.near.2.2 s a.near.1 a.near.2.1)
    (a.near.2.2 t b.near.1 b.near.2.1)⟩

structure Repeat (M : Rows) (h r d s : Nat) : Prop where
  valid : ∀ x, Mountain M x
  ins : Insert M M r d h
  site : Site M h s (r+d)
  main : Choice M h s (bar M h s (r+d)) r

theorem Repeat.start (a : Repeat M h r d s) : GoodAt M (r+d) := by
  intro j t site u chosen
  obtain ⟨rfl,rfl⟩ := a.site.unique site
  obtain rfl := a.main.unique chosen
  rw [a.ins.traceBase];exact Loses.irrefl _

theorem replicate (g : Mountain M p) (a : Active h (fun j => M j p))
    (e : dad M h p = some s) (pick : IsPicked M h p r) :
    Repeat (roll M h p r) h r (p-r) s := by
  have m := pickIn e pick
  have l := (m.1.candidate (g.canon h) e).1
  have b := rolled g e m
  have o : Unchanged M (roll M h p r) h p :=
    ⟨b.pre.flip, fun _ low => (b.below _ low).symm⟩
  have inc : M h p = roll M h p r h p + 1 := by
    rw [b.upper _ (Nat.le_refl _)]
    exact zeroDelta (g.canon h) e (ordinaryRoot e).1
  have same : TailEq (roll M h p r) h s p := by
    intro j v;rw [b.upper _ (by omega),b.pre _ (dadPath e).2]
  have site := raiseSite o inc g e same
  refine ⟨rollValid g e m,rolling g e m,?_,?_⟩
  · rwa [Nat.add_sub_of_le (Nat.le_of_lt l)]
  rw [Nat.add_sub_of_le (Nat.le_of_lt l)]
  exact isChoice g e o a.2 site.near pick

theorem oldTrials (g : Mountain M p) (a : Active h (fun j => M j p))
    (e : dad M h p = some s) (pick : IsPicked M h p r)
    (tests : Tests (cols M 0 (p+1))) (l : x < p) : GoodAt (roll M h p r) x := by
  have m := pickIn e pick
  have pos := Nat.sub_pos_of_lt (m.1.candidate (g.canon h) e).1
  apply inheritGood (rollValid g e m)
  intro w
  have fit : w ≤ w * (p-r) := by
    simpa using Nat.mul_le_mul_left w pos
  refine ⟨p+w*(p-r),by omega,by omega,?_⟩
  rw [← isOutput g e m]
  exact tests.prefix g (.copy h s r a e pick) l

def ShiftStep := ∀ {M : Rows} {h r d s x : Nat},
  Repeat M h r d s → r < x → (∀ i, i < x+d → GoodAt M i) → GoodAt M (x+d)

theorem propagated (shift : ShiftStep) (g : Mountain M p) (a : Active h (fun j => M j p))
    (e : dad M h p = some s) (pick : IsPicked M h p r)
    (tests : Tests (cols M 0 (p+1))) (x) : GoodAt (roll M h p r) x := by
  have rep := replicate g a e pick
  have pos := rep.ins.pos
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases Nat.lt_trichotomy x p with l|l|l
    · exact oldTrials g a e pick tests l
    · have first := rep.start
      rw [l]
      rwa [Nat.add_sub_of_le (by omega : r ≤ p)] at first
    have eq : x = x-(p-r)+(p-r) := by omega
    exact eq.symm ▸ shift (x:=x-(p-r)) rep (by omega) (by rw [← eq];exact ih)

theorem reproduceTests (shift : ShiftStep) : CopyTests := by
  intro M p h s r k g a e pick tests i _ iw
  have m := pickIn e pick
  rw [isOutput g e m] at iw ⊢
  rw [colsSize] at iw
  exact (propagated shift g a e pick tests i).pass iw (fun x _ => rollValid g e m x)

#print axioms replicate
#print axioms oldTrials
#print axioms reproduceTests
end IHMS2.Copies
