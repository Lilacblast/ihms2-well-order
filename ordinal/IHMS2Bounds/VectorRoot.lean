import IHMS2Bounds.VectorPaths
namespace IHMS2.Hill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

/-- A projected path has a first column with zero upper tail.  At each
    stage the equal parents at the seam allow the sorting law to apply. -/
theorem Bridge.lowPath (g : Bridge M Y d p h n) (a : i ≤ p) (l : i < p ∨ j ≤ h)
    (b : j ≤ n) :
    ∃ u, u ∈ path Y j i ∧ ∀ k, j ≤ k → u < p ∨ k ≤ h → Y k u = 0 := by
  induction j generalizing i with
  | zero => exact ⟨0,by simp [path],fun k _ _ => g.base k⟩
  | succ j ih =>
    obtain ⟨v,m,first⟩ := leastWitness (p:=fun v => v ∈ path Y (j+1) i) ⟨i,memLast _ _ _⟩
    have r := pathLimit m
    have v0 : dad Y j v = none := by
      cases e : dad Y j v with
      | none => rfl
      | some x =>
        have x' := dadPath e
        exact False.elim (Nat.not_le_of_lt x'.2 (first x (transit x'.1 m)))
    obtain ⟨u,q,z⟩ := ih (by omega : v ≤ p) (by omega) (by omega)
    have t := pathLimit q
    have u0 := dadWhenZero (z j (Nat.le_refl _) (by omega))
    have pair : ChainPair M j (d+u) (d+v) :=
      ⟨(g.joinPath (by omega) (by omega)).mpr q,
      (g.lowDad (by omega) (by omega) b u0).2.trans (g.lowDad (by omega) (by omega) b v0).2.symm⟩
    refine ⟨v,m,?_⟩
    intro k
    induction k using Nat.strongRecOn with
    | ind k prev =>
      intro lo hi
      have f := g.mt.law _ _ _ (by omega) pair k lo (by
        intro x l1 l2
        rw [g.cell (by omega) (by omega),g.cell (by omega) (by omega),
          z x (by omega) (by omega),prev x l2 (by omega) (by omega)])
      rw [g.cell (by omega) (by omega),g.cell (by omega) (by omega),z k (by omega) (by omega)] at f
      omega

theorem Span.lowPath (g : Span M Y d p h n) (a : i ≤ p) (l : i < p ∨ j ≤ h)
    (b : j ≤ n) :
    ∃ u, u ∈ path Y j i ∧ ∀ k, j ≤ k → u < p ∨ k ≤ h → Y k u = 0 :=
  g.bridge.lowPath a l b

theorem Bridge.right (g : Bridge M Y d p h n) (a : i ≤ p) (l : i < p ∨ n ≤ h)
    (b : n+1 ≤ j) (m : r ∈ path M j (d+i)) : d ≤ r := by
  obtain ⟨u,v,w⟩ := g.lowPath a l (Nat.le_refl _)
  apply Nat.le_of_not_gt;intro z
  have x := pathLimit v
  have q := insideRank (priorRows m b) ((g.joinPath a (by omega)).mpr v) (by omega)
  rw [g.cell (by omega) (by omega),w _ (Nat.le_refl _) (by omega),ones,if_neg (by omega)] at q
  omega

theorem Span.right (g : Span M Y d p h n) (a : i ≤ p) (l : i < p ∨ n ≤ h)
    (b : n+1 ≤ j) (m : r ∈ path M j (d+i)) : d ≤ r :=
  g.bridge.right a l b m

theorem Bridge.highDad (g : Bridge M Y d p h n) (a : i ≤ p) (l : i < p ∨ j ≤ h)
    (w : n ≤ j) : dad M j (d+i) = (dad Y j i).map (d+·) := by
  cases y : dad Y j i with
  | some r => exact (g.dads a l _).mpr y
  | none =>
    cases e : dad M j (d+i) with
    | none => rfl
    | some r =>
      obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (g.right a (by omega) (by omega) (dadPath e).1)
      rw [(g.dads a l _).mp e] at y;contradiction

theorem Span.highDad (g : Span M Y d p h n) (a : i ≤ p) (l : i < p ∨ j ≤ h)
    (w : n ≤ j) : dad M j (d+i) = (dad Y j i).map (d+·) :=
  g.bridge.highDad a l w

theorem Bridge.sameDad (g : Bridge M Y d p h n) (a : i ≤ p) (l : i < p ∨ j ≤ h)
    (b : x ≤ p) (k : x < p ∨ j ≤ h) :
    dad M j (d+i) = dad M j (d+x) ↔ dad Y j i = dad Y j x := by
  rcases Nat.lt_or_ge j n with t|t
  · have dp := g.pos
    cases y : dad Y j i <;> cases z : dad Y j x
    · rw [(g.lowDad a l t y).2,(g.lowDad b k t z).2];simp
    · rw [(g.lowDad a l t y).2,(g.dads b k _).mpr z];simp;omega
    · rw [(g.dads a l _).mpr y,(g.lowDad b k t z).2];simp;omega
    rw [(g.dads a l _).mpr y,(g.dads b k _).mpr z];simp
  rw [g.highDad a l t,g.highDad b k t]
  cases dad Y j i <;> cases dad Y j x <;> simp

theorem Span.sameDad (g : Span M Y d p h n) (a : i ≤ p) (l : i < p ∨ j ≤ h)
    (b : x ≤ p) (k : x < p ∨ j ≤ h) :
    dad M j (d+i) = dad M j (d+x) ↔ dad Y j i = dad Y j x :=
  g.bridge.sameDad a l b k

#print axioms Span.lowPath
#print axioms Span.sameDad
end IHMS2.Hill
