import IHMS2Bounds.SelectedPeak
namespace IHMS2.Sill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

abbrev Ground (V : Matrix) (t : Nat) := Rooted V 1 (inc t)

theorem atOne (V t) : Arc.peak V 1 (inc t) = apex V t := by
  have eq : crest 1 (inc t) = tip t := by
    funext j
    cases j with
    | zero => rfl
    | succ j => simp [crest,ones,tip,Numbered.mark];split <;> split <;> omega
  rw [Arc.peak,eq];rfl

theorem byOrigin (a : Std (apex V t)) (p : 0 < V.length) (h : 0 < t) (s : Single V)
    (w : IsPicked (rows (apex V t)) 1 V.length 0) : Ground V t := by
  refine ⟨by rwa [atOne],p,Nat.zero_lt_one,?_,?_,?_,by rwa [atOne]⟩
  · intro i b l j u
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ u)
    exact s _ b l
  · intro j u
    obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ u)
    exact h
  intro j b
  simp [inc,Nat.ne_of_gt b]

theorem hingeGround (a : Hinge V t) : Ground V t := by
  have q := a.top.domain.1 V.length (by simp)
  obtain ⟨r,f⟩ := pickExists (q.canon 1) (apexActive V t).1
  obtain rfl := Nat.eq_zero_of_le_zero ((pickIn a.originDad f).1.bound (q.canon 1) a.originDad)
  exact byOrigin a.top a.pos a.depth a.core f

theorem groundTree (g : Ground V t) : Tree (apex V t) := atOne V t ▸ g.tree

theorem groundFixed (g : Ground V t) : enumerate (apex V t) = apex V t := by
  rw [← atOne];exact g.fixed

theorem groundGraft (g : Ground V t) (a : Std A) (l : MatLT A (apex V t)) :
    Tree (graft V t A) ∧ MatLT A (graft V t A) ∧ MatLT (graft V t A) (apex V t) := by
  rw [← atOne] at l ⊢
  exact ⟨⟨g.passage.standard a l,List.ne_nil_of_length_pos (by
    rw [graft,List.length_append];have := g.pos;omega),g.passage.single A⟩,
    g.passage.rise a l,g.passage.below a⟩

theorem tipLift (b t) : liftRow b (tip t) = tip (b+t) := by
  funext j
  cases j with
  | zero => exact Nat.add_comm t b
  | succ j => simp [liftRow,inc,tip,Numbered.mark]

theorem graftApex (V b A t) : graft V b (apex A t) = apex (graft V b A) (b+t) := by
  simp only [graft,apex,liftJoin,List.append_assoc]
  rw [show liftWord b [tip t] = [tip (b+t)] by simp [liftWord,tipLift]]

#print axioms hingeGround
#print axioms groundGraft
end IHMS2.Sill
