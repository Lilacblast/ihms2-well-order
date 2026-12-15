import IHMS2Bounds.BashicuReturn
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

theorem boundary (g : Mountain M p) (e : dad M h p = some s) :
    p < (trial M h p s).length ∧ Site (rows (trial M h p s)) h s p ∧
    Unchanged M (rows (trial M h p s)) h p ∧
    M h p = rows (trial M h p s) h p + 1 := by
  have sp := (dadPath e).2
  have c : SameUntil (roll M h p s) (rows (trial M h p s)) (p+1) := by
    intro i l j
    rw [represented,colsRead _ (by omega),virtPrefix g e (ordinaryRoot e) i (by omega)]
  have q := rolled g e (ordinaryRoot e)
  refine ⟨by rw [represented,colsSize];omega,
    siteAt c (Nat.lt_succ_self _) (seamSites g e).1,⟨?_,?_⟩,?_⟩
  · exact fun _ t j => (q.pre _ t j).symm.trans (c _ (by omega) j)
  · exact fun _ t => (q.below _ t).symm.trans (c _ (by omega) _)
  rw [← c _ (Nat.lt_succ_self p),q.upper _ (Nat.le_refl _)]
  exact zeroDelta (g.canon h) e (ordinaryRoot e).1

theorem misses (g : Mountain M p) (e : dad M h p = some s)
    (a : Active h (fun j => M j p)) : ¬Check (trial M h p s) p := by
  obtain ⟨_,_,u,inc⟩ := boundary g e
  intro q
  obtain ⟨x,k,d,b⟩ := q _ _ g u inc a.2
  obtain rfl := Option.some.inj (d.symm.trans e)
  exact b (lowerEdge g d a k)

theorem failsEvery (g : Mountain M p) (e : dad M h p = some s)
    (a : Active h (fun j => M j p)) (f : Nat → Nat → Nat) :
    ¬ Term f (trial M h p s) :=
  fun t => misses g e a (t.sound.2 _ (boundary g e).1)

theorem repaired (g : Mountain M p) (e : dad M h p = some s)
    (a : Active h (fun j => M j p)) (b : IsPicked M h p r) (l : r < s) :
    Pass (trial M h p s) p := by
  obtain ⟨len,site,u,inc⟩ := boundary g e
  have v := virtValid g e (ordinaryRoot e)
  have legal : Legal (trial M h p s) := by
    rw [represented];exact legalCols fun _ q => v.shorter (by omega)
  refine (passIff len (legal p len)).mpr ?_
  intro j t q
  obtain ⟨rfl,rfl⟩ := site.unique q
  exact ⟨1,_,(Next.copy h s r a e b).transfer g (tightPrefix u inc a.2).flip,delay g e b l⟩

theorem virtualStd (g : Mountain M p) (e : dad M h p = some s)
    (a : Active h (fun j => M j p)) (b : IsPicked M h p r) (l : r < s)
    (t : Checks (cols M 0 (p+1))) (m : Engine.Fits M (p+1) n) (u : h < n) :
    Std (trial M h p s) := by
  have v := virtualLegal g e m u
  refine tightSufficient v.mountain ⟨n,v.bound⟩ ?_
  intro Y i j y
  by_cases eq : i = p
  · subst i;exact repaired g e a b l Y j
  exact (allBut g e t y eq).pass Y j

#print axioms misses
#print axioms failsEvery
#print axioms repaired
#print axioms virtualStd
end IHMS2.Bashicu
