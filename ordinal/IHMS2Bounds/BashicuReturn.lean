import IHMS2Bounds.BashicuFinite
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

theorem reflectStar {x y : Letter} (a : extendStar s d x = extendStar s d y) : x = y := by
  cases x <;> cases y <;> simp [extendStar] at a ⊢
  · exact a
  · split at a <;> split at a <;> omega
  exact a

theorem reflectLT {x y : Letter} (a : lt (extendStar s d x) (extendStar s d y)) : lt x y := by
  cases x <;> cases y <;> simp [extendStar,lt] at a ⊢ <;> try assumption
  split at a <;> split at a <;> omega

theorem reflectLoss {A B : Codes} (a : Loss (liftCode s d A) (liftCode s d B) w) :
    Loss A B w := by
  obtain ⟨i,j,l,m,t⟩ := a
  exact ⟨i,j,l,earlierOf (fun _ _ b => reflectStar (s:=s) (d:=d) (m.cell b)),reflectLT (s:=s) (d:=d) t⟩

theorem within (g : Mountain M p) (e : dad M h p = some s) (l : s < x) (u : x < p)
    (a : FiniteAt M x (p+1)) :
    FiniteAt (virtual M h p s) (x+(p-s)) (p+(p-s)+1) := by
  intro j b t bad
  have w := layout g e
  obtain ⟨q,z,rfl⟩ := w.pullSite l (siteAt (virtPrefix g e (ordinaryRoot e)) (by omega) t)
  have ins := joinInsert g e (ordinaryRoot e) (identity M h p)
  rw [show p+(p-s)+1-(x+(p-s))=p+1-x by omega] at bad
  have eq : Twin (trace (virtual M h p s) (sent h j s (p-s) q))
      (liftCode s (p-s) (trace M q)) (p+1-x) := by
    by_cases mv : Moves h j s q
    · rw [mv.sentEq,virtual,ins.shiftTrace mv.ge]
      exact fun _ _ _ => rfl
    rw [stays mv,fixedTrace _ _ (staysLe mv)]
    have lt := z.near.2.1
    exact fun _ k => traceEq (splicePre _ _ _ _ _) (by omega)
  rw [virtual,ins.shiftTrace (Nat.le_of_lt l)] at bad
  exact a j q (siteAt (rollPre _ _ _ _).flip u z)
    (reflectLoss (bad.switch eq (fun _ _ _ => rfl)))

theorem allBut (g : Mountain M p) (e : dad M h p = some s)
    (t : Checks (cols M 0 (p+1))) (l : i < (trial M h p s).length) (ne : i ≠ p) :
    Check (trial M h p s) i := by
  rcases Nat.lt_or_gt_of_ne ne with v|v
  · refine t.transfer (by simp;omega) ?_ (upperEdge g e (ordinaryRoot e).1)
    rw [represented]
    intro y z j
    rw [colsRead _ (by omega),colsRead _ (by omega),virtual,splicePre _ _ _ _ _ y (by omega)]
  rw [represented,colsSize] at l
  have sp := (dadPath e).2
  have m := virtValid g e (ordinaryRoot e)
  rw [represented,atCols m (by omega)]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with low|rfl
  · let x := i-(p-s)
    have u : x < p := by unfold x;omega
    have b := (atCols g (Nat.le_of_lt u)).mp (t x (by simp;omega))
    have eq : i = x+(p-s) := by unfold x;omega
    rw [eq]
    exact within g e (by unfold x;omega) u b
  exact finalColumn _ _

#print axioms reflectLoss
#print axioms within
#print axioms allBut
end IHMS2.Bashicu
