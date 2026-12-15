import IHMS2Bounds.BashicuDelayTrees
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

def Sparse (M : Rows) (w : Nat) : Prop :=
  ∀ i, i < w → ∀ j, 0 < j → 0 < M j i →
    j = 1 ∧ 0 < i ∧ M 0 (i-1) = 0 ∧ M 0 i = 1 ∧
    (i+1 < w → M 0 (i+1) ≤ 1)

theorem Sparse.transfer (t : Sparse M w) (z : SameUntil M N u) (l : u ≤ w) :
    Sparse N u := by
  intro i a j b c
  obtain ⟨e,p,q,r,v⟩ := t i (by omega) j b (by rw [z i a];exact c)
  refine ⟨e,p,(z _ (by omega) _).symm.trans q,(z _ a _).symm.trans r,fun d => ?_⟩
  rw [← z _ d];exact v (by omega)

theorem Sparse.nearest (t : Sparse M (p+1)) (b : 0 < M 1 p)
    (m : s ∈ path M 1 p) (l : s < p) : s+1 = p := by
  obtain ⟨_,_,z,_,_⟩ := t p (by omega) 1 (by decide) b
  by_cases w : s < p-1
  · have u := insideRank (h:=0) m (s:=p-1) (by simp [path];omega) w
    omega
  omega

theorem Sparse.ordinary (t : Sparse M (p+1)) (g : Mountain M p)
    (a : Active h (fun j => M j p)) (e : dad M h p = some s) (u : IsPicked M h p r) :
    r = s := by
  rcases Nat.eq_zero_or_pos h with rfl|b
  · exact zeroPick (g.canon _) e u
  obtain rfl := (t _ (Nat.lt_succ_self _) _ b a.1).1
  have v := (pickIn e u).1
  have d := t.nearest a.1 v.2 (v.candidate (g.canon _) e).1
  have m := t.nearest a.1 (ordinaryRoot e).1.2 (dadPath e).2
  omega

theorem Sparse.clean (t : Sparse M (p+1)) (a : Active h (fun j => M j p))
    (e : dad M h p = some s) (l : 0 < j) : M j s = 0 := by
  have u := (dadPath e).2
  apply Nat.eq_zero_of_not_pos
  intro b
  obtain ⟨_,_,_,v,w⟩ := t s (by omega) j l b
  rcases Nat.eq_zero_or_pos h with rfl|d
  · have y := insideRank (h:=0) (dadPath e).1 (s:=s+1) (by simp [path];omega)
      (Nat.lt_succ_self _)
    have := w (by omega)
    omega
  obtain rfl := (t _ (Nat.lt_succ_self _) _ d a.1).1
  have eq := t.nearest a.1 (ordinaryRoot e).1.2 u
  have z := (t p (by omega) 1 (by decide) a.1).2.2.1
  rw [show p-1=s by omega] at z;omega

#print axioms Sparse.ordinary
#print axioms Sparse.clean
end IHMS2.Bashicu
