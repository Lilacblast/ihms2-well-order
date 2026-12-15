import IHMS2Bounds.BashicuIsolated
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

open Routes
theorem Sparse.rolling (t : Sparse M (p+1)) (g : Mountain M p)
    (a : Active h (fun j => M j p)) (e : dad M h p = some s) (w : Nat) :
    Sparse (roll M h p s) w := by
  let N := roll M h p s
  have v : Seam M N p s h := rolled g e (ordinaryRoot e)
  have u : Copies.Insert N N s (p-s) h := (layout g e).ins
  have sp := (dadPath e).2
  have b : h ≤ 1 := by
    rcases Nat.eq_zero_or_pos h with rfl|y
    · omega
    exact Nat.le_of_eq (t _ (Nat.lt_succ_self _) _ y a.1).1
  have d : N 0 p ≤ M 0 p := by
    rcases Nat.eq_zero_or_pos h with rfl|y
    · rw [v.upper _ (Nat.le_refl _),zeroDelta (g.canon _) e (ordinaryRoot e).1];omega
    rw [v.below _ y];exact Nat.le_refl _
  suffices f : ∀ i j, 0 < j → 0 < N j i →
      j = 1 ∧ 0 < i ∧ N 0 (i-1) = 0 ∧ N 0 i = 1 ∧ N 0 (i+1) ≤ 1 from by
    intro i _ j x y
    obtain ⟨c,l,z,o,q⟩ := f i j x y
    exact ⟨c,l,z,o,fun _ => q⟩
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro j x y
    rcases Nat.lt_trichotomy i p with r|r|r
    · rw [v.pre _ r] at y
      obtain ⟨c,l,z,o,q⟩ := t _ (by omega) _ x y
      refine ⟨c,l,(v.pre _ (by omega) _).trans z,(v.pre _ r _).trans o,?_⟩
      rcases Nat.lt_or_eq_of_le r with k|k
      · rw [v.pre _ k];exact q (by omega)
      have hi := q (by omega)
      rw [show i+1=p from k] at hi ⊢
      exact Nat.le_trans d hi
    · subst i
      rw [v.upper _ (by omega),t.clean a e x] at y;omega
    let i' := i-(p-s)
    have si : s < i' := by dsimp [i'];omega
    have eq : i = i'+(p-s) := by dsimp [i'];omega
    have m : 0 < N j i' := by
      rw [← u.top (by omega : s ≤ i') (by omega : h ≤ j),← eq];exact y
    obtain ⟨c,l,z,o,q⟩ := ih i' (by omega) j x m
    have h0 : h = 0 := by
      by_cases k : h = 0
      · exact k
      obtain rfl : h = 1 := by omega
      have ps := t.nearest a.1 (ordinaryRoot e).1.2 sp
      have none : ∀ y, s ≤ y → N j y = 0 := by
        intro y
        induction y using Nat.strongRecOn with
        | ind y ihy =>
          intro hy
          rcases Nat.eq_or_lt_of_le hy with rfl|ly
          · rw [v.pre _ sp,t.clean a e x]
          rw [show y = (y-1)+(p-s) by omega,u.top (by omega) (by omega)]
          exact ihy _ (by omega) (by omega)
      rw [none _ (by omega)] at m;omega
    subst h
    refine ⟨c,by omega,?_,?_,?_⟩
    · rw [show i-1=i'-1+(p-s) by omega,u.top (by omega) (Nat.le_refl _),z]
    · rw [eq,u.top (by omega) (Nat.le_refl _),o]
    rw [show i+1=i'+1+(p-s) by omega,u.top (by omega) (Nat.le_refl _)];exact q

#print axioms Sparse.rolling
end IHMS2.Bashicu
