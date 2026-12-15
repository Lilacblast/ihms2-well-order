import IHMS2Bounds.BashicuPeriod
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

theorem lowerEdge (g : Mountain M p) (e : dad M h p = some s)
    (a : Active h (fun j => M j p)) (k) :
    MatLT (output M h p s s k) (trial M h p s) := by
  rw [represented]
  refine matTrans (Public.outputIncreasing (Nat.lt_succ_self k) (dadPath e).2 _ _ _) ?_
  exact (nextExact g e a k).less (virtValid g e (ordinaryRoot e))

theorem upperEdge (g : Mountain M p) (e : dad M h p = some s) (t : Tmp M h p s r) :
    MatLT (trial M h p r) (cols M 0 (p+1)) := by
  rw [trialEnd g e t]
  exact Public.appendLess (lessOfTmp g e t _) (by
    have := (t.candidate (g.canon h) e).1
    simp [output]; omega) _

theorem notSmall (e : dad M h p = some s) (a : IsPicked M h p r) :
    ¬small M h p s r := by
  obtain ⟨q,xs,d,c,rfl⟩ := a
  obtain rfl := Option.some.inj (d.symm.trans e)
  have ord := physicalOrdered M h p q
  rw [c] at ord
  obtain ⟨v,f⟩ := selectedSpec (Y:=M) (p:=p) (h:=h) ord
  exact fun x => Nat.lt_irrefl _ (f _ v x)

theorem delay (g : Mountain M p) (e : dad M h p = some s) (a : IsPicked M h p r)
    (l : r < s) : ¬MatLT (output M h p s r 1) (trial M h p s) := by
  have len : (trial M h p s).length ≤ (output M h p s r 1).length := by
    have := (dadPath e).2
    rw [represented]
    simp only [output,colsSize,List.length_append,Nat.one_mul];omega
  intro b
  apply notSmall e a
  rw [small,trialEnd g e (pickIn e a).1]
  exact Public.appendLess b len _

theorem delayedIff (g : Mountain M p) (e : dad M h p = some s)
    (a : Active h (fun j => M j p)) (b : IsPicked M h p r) :
    r < s ↔ ¬MatLT (output M h p s r 1) (trial M h p s) := by
  refine ⟨delay g e b,fun u => ?_⟩
  exact Nat.lt_of_le_of_ne ((pickIn e b).1.bound (g.canon _) e)
    (fun z => u (z.symm ▸ lowerEdge g e a _))

#print axioms lowerEdge
#print axioms upperEdge
#print axioms delay
#print axioms delayedIff
end IHMS2.Bashicu
