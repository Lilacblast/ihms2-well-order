import IHMS2Bounds.BashicuVirtual
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

theorem seamSites (g : Mountain M p) (e : dad M h p = some s) :
    Site (roll M h p s) h s p ∧ Site (roll M h p s) h p (p+(p-s)) := by
  have r := layout g e
  have l := (dadPath e).2
  have t := r.site
  rw [Nat.add_sub_of_le (Nat.le_of_lt l)] at t
  have a := r.sendSite l t
  have m : Moves h h s s := .inr ⟨rfl,Nat.le_refl _⟩
  rw [m.sentEq,Nat.add_sub_of_le (Nat.le_of_lt l)] at a
  exact ⟨t,a⟩

theorem virtSeam (g : Mountain M p) (e : dad M h p = some s) :
    Unchanged (virtual M h p s) (roll M h p s) h (p+(p-s)) := by
  have l := (dadPath e).2
  have m := ordinaryRoot e
  have a := joinInsert g e m (identity M h p)
  have b := rolling g e m
  refine ⟨virtPrefix g e m,?_⟩
  intro j u
  have low := (rolled g e m).below j u
  have root := (joinSeam g e m (identity M h p)).below j u
  have q := m.1.candidate (g.canon _) e
  have q' := q.original (M:=roll M h p s) ⟨rollPre _ _ _ _,fun i k => ((rolled g e m).below i k).symm⟩
  have f := (inDrop (Y:=M) (Nat.le_of_lt l)).mpr (q.2 j u)
  have z := (inDrop (Y:=roll M h p s) (Nat.le_of_lt l)).mpr (q'.2 j u)
  rw [virtual,a.write _ _ (Nat.le_of_lt l),b.write _ _ (Nat.le_of_lt l),
    Nat.add_sub_of_le (Nat.le_of_lt l),if_pos ⟨u,f⟩,if_pos ⟨u,z⟩,
    root,low,← rollPre M h p s _ l]

theorem virtSelected (g : Mountain M p) (e : dad M h p = some s)
    (act : Active h (fun j => M j p)) :
    IsPicked (virtual M h p s) h (p+(p-s)) p := by
  have l := (dadPath e).2
  obtain ⟨a,d⟩ := virtActive g e act
  have b := virtValid g e (ordinaryRoot e)
  obtain ⟨r,t⟩ := pickExists (b.canon _) a.1
  obtain ⟨first,next⟩ := seamSites g e
  have u := isChoice b d (virtSeam g e) a.2 next.near t
  suffices r = p by subst r;exact t
  rcases Nat.lt_or_eq_of_le u.mem.le with z|z
  · have high : 0 < h := Nat.pos_of_ne_zero fun v => Nat.ne_of_lt z (u.base v)
    have stop := u.pass high s first.near.1 (first.near.2.2 r u.mem z) l
    have same := (layout g e).ins.traceBase
    rw [Nat.add_sub_of_le (Nat.le_of_lt l)] at same
    exact False.elim (stop (by rw [← same];exact next.below))
  exact z

#print axioms virtSeam
#print axioms virtSelected
end IHMS2.Bashicu
