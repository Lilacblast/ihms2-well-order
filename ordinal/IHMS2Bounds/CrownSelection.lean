import IHMS2Bounds.CrownTrials
namespace IHMS2.Crown
open Columns Copies Spine Certificate Routes Forest
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

theorem Fits.pull (f : Fits M Y p h n) (t : Mountain Y (p+1))
    (e : dad M h p = some s) (v : InR Y h (p+1) (s+1) x) :
    ∃ i, x = i+1 ∧ InR M h p s i := by
  have b := (v.1.candidate (t.canon _) (f.parent e)).1
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (f.noRoot (dadPath e).2 v)
  exact ⟨i,rfl,(f.roots (dadPath e).2 (by omega)).mp v⟩

theorem Fits.push (f : Fits M Y p h n) (g : Mountain M p)
    (e : dad M h p = some s) (v : InR M h p s i) : InR Y h (p+1) (s+1) (i+1) :=
  (f.roots (dadPath e).2 (v.1.candidate (g.canon _) e).1).mpr v

theorem Fits.selection (f : Fits M Y p h n) (g : Mountain M p) (t : Mountain Y (p+1))
    (z : Active h (fun j => M j p)) (z' : Active h (fun j => Y j (p+1)))
    (e : dad M h p = some s) (a : IsPicked M h p r) :
    IsPicked Y h (p+1) (r+1) := by
  have sp := (dadPath e).2
  have d := f.parent e
  obtain ⟨x,q⟩ := pickExists (t.canon _) z'.1
  by_cases b : h = 0
  · subst h
    rwa [zeroPick (g.canon _) e a,← zeroPick (t.canon _) d q]
  have pos := Nat.pos_of_ne_zero b
  obtain ⟨y,rfl,v⟩ := f.pull t e (pickIn d q)
  rcases Nat.lt_trichotomy y r with l|l|l
  · obtain ⟨u,m,le,c⟩ := obstruction e a pos v l
    have w := (f.loss z z' sp (m.1.bound (g.canon _) e)).mpr c
    have r := belowPicked d q (f.push g e m) w
    omega
  · rwa [← l]
  obtain ⟨u,m,le,c⟩ := obstruction d q pos (f.push g e (pickIn e a)) (Nat.succ_lt_succ l)
  obtain ⟨i,rfl,o⟩ := f.pull t e m
  have w := (f.loss z z' sp (o.1.bound (g.canon _) e)).mp c
  have r := belowPicked e a o w
  omega

theorem Fits.replay (f : Fits M Y p h n) (g : Mountain M p) (t : Mountain Y (p+1))
    (z : Active h (fun j => M j p)) (z' : Active h (fun j => Y j (p+1)))
    (e : dad M h p = some s) (a : IsPicked M h p r) (k) :
    Next Y (p+1) k (wrap n (output M h p s r k)) := by
  rw [← f.outputEq g t e (pickIn e a)]
  exact .copy _ _ _ z' (f.parent e) (f.selection g t z z' e a)

#print axioms Fits.pull
#print axioms Fits.selection
#print axioms Fits.replay
end IHMS2.Crown
