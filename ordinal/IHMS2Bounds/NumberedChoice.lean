import IHMS2Bounds.NumberedTrials
namespace IHMS2.Numbered
open Columns Copies Spine Certificate
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m a : Nat}
variable {xs : List Nat}

theorem unbiased (l : 0 < h) (w : physical M h p s = s::xs) :
    selected M h p s xs = initial M h p s xs := by
  have o := physicalOrdered M h p s
  rw [w] at o
  have i := (initialSpec (Y:=M) (h:=h) (p:=p) o).1
  have t := (selectedSpec (Y:=M) (h:=h) (p:=p) o).1
  have b := biased M (initial M h p s xs) (s::xs)
  rw [← w] at i t
  apply Nat.le_antisymm _ b.2.1
  apply Nat.le_of_not_gt;intro z
  exact Nat.ne_of_lt (depthDistinct l (physicalMem.mp i).1 (physicalMem.mp t).1 z) (b.2.2 0)

theorem initialLine (g : Canonical M h p) (e : dad M h p = some s)
    (w : physical M h p s = s::xs) :
    initial (line 0 M) (h+1) p s xs = initial M h p s xs := by
  have ex : excluded (small (line 0 M) (h+1) p s) (s::xs) =
      excluded (small M h p s) (s::xs) := by
    apply excludeEq
    intro x t
    rw [← w] at t
    have xp := (physicalMem.mp t).1.candidate g e
    rw [small,small,trialLine _ _ _ _ (Nat.le_of_lt xp.1),
      trialLine _ _ _ _ (Nat.le_of_lt (dadPath e).2),sign]
  unfold initial;rw [ex]

theorem highPick (g : Canonical M h p) (pos : 0 < h)
    (f : IsPicked M h p r) : IsPicked (line 0 M) (h+1) p r := by
  obtain ⟨s,xs,e,w,rfl⟩ := f
  have w' := (linePhysical M h p s).trans w
  exact ⟨s,xs,(lineDad _ _ _ _).trans e,w',
    (unbiased (Nat.zero_lt_succ h) w').trans
      ((initialLine g e w).trans (unbiased pos w).symm)⟩

theorem zeroPossible (g : Canonical M 0 p) (e : dad M 0 p = some s) :
    ∃ r, IsPicked (line 0 M) 1 p r ∧ Tmp M 0 p s r ∧ r ≤ s ∧
      ¬MatLT (trial M 0 p r) (trial M 0 p s) := by
  obtain ⟨xs,w⟩ := physicalFirst g e
  have o := physicalOrdered M 0 p s
  rw [w] at o
  have w' := (linePhysical M 0 p s).trans w
  let r := initial M 0 p s xs
  have f : IsPicked (line 0 M) 1 p r :=
    ⟨s,xs,(lineDad _ _ _ _).trans e,w',(unbiased (by decide) w').trans (initialLine g e w)⟩
  have spec := initialSpec (Y:=M) (h:=0) (p:=p) o
  have u : Tmp M 0 p s r := (physicalMem.mp (w.symm ▸ spec.1)).1
  refine ⟨r,f,u,u.bound g e,fun b => ?_⟩
  exact Nat.not_lt_of_ge spec.2.1 (excludedHit (f:=small M 0 p s) o spec.1 b)

#print axioms unbiased
#print axioms highPick
#print axioms zeroPossible
end IHMS2.Numbered
