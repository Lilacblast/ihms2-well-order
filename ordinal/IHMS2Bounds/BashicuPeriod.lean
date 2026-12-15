import IHMS2Bounds.BashicuRestart
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

theorem twice (s d x : Nat) :
    jump (s+d) d (jump s d x) = jump s d (jump s d x) := by
  simp only [jump]
  split <;> split <;> (try split) <;> omega

theorem restart (b : Copies.Insert M M s d h) (a : Copies.Insert N N (s+d) d h)
    (pre : SameUntil M N (s+d+d+1)) (v : ∀ x, Mountain M x) (w : ∀ x, Mountain N x) :
    M = N := by
  have pos := b.pos
  have eq (j x) : dad M j x = dad N j x := by
    induction x using Nat.strongRecOn with
    | ind x ih =>
      rcases Nat.lt_or_ge x (s+d+d+1) with l|l
      · exact pre.dadEq l j
      obtain ⟨y,t⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ x)
      rw [Nat.add_comm] at t
      subst x
      rw [b.father (by omega : s < y),a.father (by omega : s+d < y),← ih y (by omega)]
      have h1 := b.father (by omega : s < y-d) j
      rw [Nat.sub_add_cancel (by omega : d ≤ y)] at h1
      rw [h1]
      cases dad M j (y-d) <;> simp [twice]
  funext j x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [(v x).canon j x (Nat.le_refl _),(w x).canon j x (Nat.le_refl _),eq]
    cases y : dad N j x with
    | none => rfl
    | some u => simp [ih u (dadPath y).2]

theorem restarted (g : Mountain M p) (e : dad M h p = some s)
    (act : Active h (fun j => M j p)) :
    roll M h p s = roll (virtual M h p s) h (p+(p-s)) p := by
  have l := (dadPath e).2
  have d := (virtActive g e act).2
  have v := virtValid g e (ordinaryRoot e)
  have seam := rolled v d (ordinaryRoot d)
  have a := rolling v d (ordinaryRoot d)
  rw [Nat.add_sub_cancel_left] at a
  have b := rolling g e (ordinaryRoot e)
  apply restart b (by rwa [Nat.add_sub_of_le (Nat.le_of_lt l)]) _
    (rollValid g e (ordinaryRoot e)) (rollValid v d (ordinaryRoot d))
  rw [Nat.add_sub_of_le (Nat.le_of_lt l)]
  intro x u j
  have f := virtPrefix g e (ordinaryRoot e)
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with t|t
  · exact (f x t j).symm.trans (seam.pre _ t _).symm
  subst x
  rcases Nat.lt_or_ge j h with t|t
  · exact ((virtSeam g e).below _ t).symm.trans (seam.below _ t).symm
  rw [seam.upper _ t,b.top (Nat.le_of_lt l) t,f p (by omega)]

theorem nextExact (g : Mountain M p) (e : dad M h p = some s)
    (act : Active h (fun j => M j p)) (k) :
    Next (virtual M h p s) (p+(p-s)) k (output M h p s s (k+1)) := by
  have d := (virtActive g e act).2
  have v := virtValid g e (ordinaryRoot e)
  have step := Next.copy h p p (virtActive g e act).1 d (virtSelected g e act) (k:=k)
  rw [isOutput v d (ordinaryRoot d),Nat.add_sub_cancel_left,← restarted g e act] at step
  rw [isOutput g e (ordinaryRoot e),Nat.succ_mul,show p+(k*(p-s)+(p-s)) = p+(p-s)+k*(p-s) by omega]
  exact step

theorem virtualFS (g : Mountain M p) (e : dad M h p = some s)
    (act : Active h (fun j => M j p)) (k) :
    Public.FS (some (trial M h p s)) k (some (output M h p s s (k+1))) := by
  rw [represented]
  exact .expand (colsSize _ _ _) ((nextExact g e act k).transfer
    (virtValid g e (ordinaryRoot e)) (colsPrefix _ _))

#print axioms restarted
#print axioms virtualFS
end IHMS2.Bashicu
