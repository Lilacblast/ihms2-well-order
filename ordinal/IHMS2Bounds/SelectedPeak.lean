import IHMS2Bounds.OuterSelection
namespace IHMS2.Sill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

structure Rooted (V : Matrix) (n : Nat) (v : Col) : Prop where
  top : Std (Arc.peak V n v)
  pos : 0 < V.length
  depth : 0 < n
  fill : Filled n V
  high : ∀ j, j < n → 0 < v j
  clear : ∀ j, n ≤ j → v j = 0
  select : IsPicked (rows (Arc.peak V n v)) n V.length 0

theorem Rooted.solid (a : Rooted V n v) (e : SameUntil M (rows V) V.length) :
    Solid M n V.length := by
  refine ⟨?_,fun i b t j w => by rw [e i t];exact a.fill i b t j w⟩
  intro j
  rw [e _ a.pos,← preRows a.pos [crest n v]]
  exact starts a.top.domain.1 j

theorem Rooted.buffer (a : Rooted V n v) (e : SameUntil M (rows V) V.length) :
    Arc.Buffer M V.length n v := by
  refine ⟨a.solid e,a.high,a.clear,?_⟩
  intro Y p h s r g hp l f w
  let N := rows (Arc.peak V n v)
  have u : AtSeam M N V.length n := by
    refine ⟨a.top.domain.1 _ (by simp),⟨?_,?_⟩,?_,?_,(peakActive V n v).2,a.select⟩
    · intro i b j;rw [e i b];exact preRows b _ _
    · intro j b;rw [g.origin];simp [N,atPeak,crest,b]
    · rw [g.origin];exact a.clear _ (Nat.le_refl _)
    simp [N,atPeak,crest,ones]
  have k := pickIn (g.parent f) w
  have eq := Nat.le_antisymm (highExcluded g u l k) (lowExcluded g u f l k)
  subst h
  exact ⟨rfl,crossRoot g u f l w hp⟩

theorem Rooted.fs (a : Rooted V n v) (k) :
    Public.FS (some (Arc.peak V n v)) k (some (blocks V v (k+1))) := by
  let M := rows (Arc.peak V n v)
  have q : Mountain M V.length := a.top.domain.1 V.length (by simp)
  have c : Solid M n V.length := a.solid (fun i t j => preRows t _ _)
  obtain ⟨s,_,e,_⟩ := a.select
  have eq := c.copies q e (pickIn e a.select).1 v (by
    intro j
    by_cases l : j < n
    · simp [M,atPeak,crest,l]
    simp [l,a.clear _ (Nat.le_of_not_gt l)]) k
  rw [show cols M 0 V.length = V from rowsPre V _] at eq
  rw [← eq]
  exact .expand (peakLen _ _ _) (.copy n s 0 (peakActive V n v) e a.select)

theorem Rooted.passage (a : Rooted V n v) : Passage V n v :=
  ⟨a.top,a.pos,a.depth,a.buffer,a.fs⟩

theorem Rooted.tree (a : Rooted V n v) : Tree (Arc.peak V n v) := by
  refine ⟨a.top,by simp [Arc.peak],?_⟩
  intro i b l
  rw [Arc.peakLen] at l
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with t|t
  · rw [Arc.peak,preRows t];exact a.fill i b t _ a.depth
  subst i;rw [atPeak,crest,if_pos a.depth];exact a.high 0 a.depth

theorem Rooted.fixed (a : Rooted V n v) : enumerate (Arc.peak V n v) = Arc.peak V n v := by
  have q := a.passage
  apply trees.fixed (f:=joinV V v) a.tree _ (fun _ _ _ _ l => (joinVSign _ _ _ _).mpr l)
  intro A b
  exact ⟨⟨q.standard b.1 b.2,List.ne_nil_of_length_pos
    (by rw [joinV,List.length_append];have := a.pos;omega),q.single _⟩,q.below b.1⟩

#print axioms Rooted.passage
#print axioms Rooted.fixed
end IHMS2.Sill
