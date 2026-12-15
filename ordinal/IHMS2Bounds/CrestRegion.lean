import IHMS2Bounds.CrestStages
namespace IHMS2.Terrace
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc Sill Diagonal
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v u z : Col}
variable {P Q : Matrix → Prop} {f : Matrix → Matrix}

def Inner (V : Matrix) (v : Col) (T : Matrix) :=
  Wide V 2 T ∧ V ++ [v] <+: T

def Band (V : Matrix) (n : Nat) (v : Col) (T : Matrix) :=
  Wide V 2 T ∧ (T = Arc.peak V n v ∨ V ++ [v] <+: T)

theorem bandStart (V) (d : 0 < n) (l : 2 ≤ v 0) : Band V n v (Arc.peak V n v) := by
  refine ⟨⟨List.prefix_append _ _,?_⟩,.inl rfl⟩
  intro i q u
  rw [Arc.peakLen] at u
  obtain rfl : i = V.length := by omega
  rw [atPeak,crest,if_pos d];exact l

theorem Band.bound (r : Band V n v (Arc.peak W n u)) (d : 0 < n) :
    V.length ≤ W.length ∧ 2 ≤ u 0 := by
  have p : V.length ≤ W.length := by
    rcases r.2 with e|e
    · have k := congrArg List.length e
      simp only [Arc.peakLen] at k;omega
    have k := e.length_le
    simp at k;omega
  have l := r.1.2 _ p (by rw [Arc.peakLen];omega)
  rw [atPeak,crest,if_pos d] at l
  exact ⟨p,l⟩

theorem Band.extend (r : Band V n v (Arc.peak W n u)) (g : Rooted W n u)
    (clear : ∀ j, n ≤ j → v j = 0) (a : Std A) (ne : A ≠ []) :
    Inner V v (joinV W u A) := by
  obtain ⟨p,q⟩ := r.bound g.depth
  have h := r.1.pre p (List.prefix_append W [crest n u])
  refine ⟨⟨h.1.trans (List.prefix_append _ _),?_⟩,?_⟩
  · intro i l w
    rcases Nat.lt_or_ge i W.length with d|d
    · rw [joinV,preRows d];exact h.2 i l d
    exact (wideJoin W q A).2 i d w
  rcases r.2 with e|e
  · have l := congrArg List.length e
    simp only [Arc.peakLen] at l
    obtain ⟨rfl,w⟩ := List.append_inj e (Nat.succ.inj l)
    have eq : u = v := by
      funext j
      rcases Nat.lt_or_ge j n with t|t
      · simpa [crest,t] using congrFun (List.singleton_inj.mp w) j
      rw [g.clear _ t,clear _ t]
    subst u
    obtain ⟨c,L,rfl⟩ := List.exists_cons_of_ne_nil ne
    have b : c = zero := funext (starts a.domain.1)
    subst c
    have x : Hill.bump v zero = v := by funext j;simp [Hill.bump,zero]
    exact ⟨plusWord v L,by simp [joinV,plusWord,x]⟩
  have z : V.length < W.length := by
    apply Nat.lt_of_le_of_ne p
    intro h
    have k := (List.append_inj (e.eq_of_length (by simp [h])) h).2
    have y := congrFun (List.singleton_inj.mp k) n
    simp [clear n (Nat.le_refl _),crest,ones] at y
  exact (List.prefix_of_prefix_length_le e (List.prefix_append W [crest n u])
    (by simp;omega)).trans (List.prefix_append _ _)

theorem Band.step (r : Band V n v T) (clear : ∀ j, n ≤ j → v j = 0)
    (c : Entry n T U) : Band V n v U := by
  obtain ⟨W,b,L,g,rfl,a,ne,rfl⟩ := c
  have h := r.extend g clear a ne
  exact ⟨h.1,.inr h.2⟩

theorem Band.tail (r : Band V n v (Arc.peak W n u)) (g : Rooted W n u)
    (clear : ∀ j, n ≤ j → v j = 0) (a : earlier A (Arc.peak W n u)) :
    ∃ D, Inner V v D ∧ Filled n D ∧ Tree D ∧ Std (D ++ [liftRow 2 zero]) ∧
      MatLT A D ∧ MatLT (D ++ [liftRow 2 zero]) (Arc.peak W n u) := by
  have len : 1 < (Arc.peak W n u).length := by rw [Arc.peakLen];exact Nat.succ_lt_succ g.pos
  have e := r.extend g clear (addZero a.1) (by simp)
  have d := addBelow g.tree len a.2
  have q := g.passage.standard (addZero a.1) d
  have y := g.passage.rise (addZero a.1) d
  have w := g.passage.below (addZero a.1)
  have h := wideExists g.top r.1 (by decide) q e.1 w
  refine ⟨_,e,g.passage.filled _,⟨q,?_,g.passage.single _⟩,h,
    matTrans (Forest.extend A [zero] (by simp)) y,Public.appendLess w ?_ _⟩
  · simp [joinV,plusWord]
  simp [joinV]

#print axioms Band.step
#print axioms Band.tail
end IHMS2.Terrace
