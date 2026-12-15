import IHMS2Bounds.LocalEnumeration
namespace IHMS2.Ledge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

def smallTree : Matrix := [zero,ones 2]

theorem smallSingle : Tree smallTree :=
  ⟨(Public.topSharp 1).1,by simp [smallTree],apexSingle 1⟩

theorem headSmall (g : Head 2 A) (l : 1 < A.length) : ¬MatLT A smallTree := by
  have z := starts g.std.domain.1
  have t := prefixLen (M:=rows [zero]) (N:=rows A) l
    (by intro i h j;obtain rfl : i = 0 := by omega
        exact (z j).symm)
  rw [rowsCols] at t
  exact nextLeast (A:=[zero]) (by simp) g.high t

theorem attachSmall (v : Tree A) (l : ¬MatLT A smallTree) : Std (A ++ smallTree) := by
  have w : Trees [A,smallTree] := by
    intro X m
    rcases List.mem_cons.mp m with rfl|r
    · exact v
    rw [List.mem_singleton.mp r];exact smallSingle
  have s : Sorted [A,smallTree] := by simp [Sorted,l]
  simpa using assemble w s

theorem smallUp (l : MatLT A B) (a : A ≠ []) (s : Single B) :
    MatLT (A ++ smallTree) (B ++ smallTree) := attachLess l a s rfl _

theorem smallImage (V X) : joinV V (ones 2) (X ++ smallTree) =
    pair (joinV V (ones 2) X) := by
  have z : Hill.bump (ones 2) zero = ones 2 := by funext j;simp [Hill.bump,zero]
  simp [joinV,pair,plusWord,smallTree,z]
  rfl

def series (V A : Matrix) := joinV V (ones 2) (rung V 2 A ++ smallTree)

theorem onBank (g : Bank V 2) : Local CommonFixed (summit V 2) (series V) := by
  constructor
  · intro A a
    have r := g.rungTree a.1 a.2
    have head : Head 2 (rung V 2 A) := ofFilled r.1.std r.1.ne (g.filled _)
    have l : 1 < (rung V 2 A).length := by
      rw [rung,joinV,List.length_append,plusSize,List.length_append]
      have := g.pos;simp;omega
    have w := attachSmall r.1 (headSmall head l)
    have u : MatLT (rung V 2 A ++ smallTree) (summit V 2) := by
      simpa using attachLess (C:=smallTree) r.2 r.1.ne g.tree.single rfl []
    refine ⟨?_,belowSummit w _ _⟩
    rw [series,smallImage]
    have x : Launch (joinV V (ones 2) (rung V 2 A)) :=
      ⟨by rw [← smallImage];exact g.standard w u,
        by rw [joinV,List.length_append];have := g.pos;omega,g.filled _⟩
    exact x.common
  intro A B a b l
  exact (joinVSign _ _ _ _).mpr (smallUp (rungUp _ _ l)
    (g.rungTree a.1 a.2).1.ne (g.rungTree b.1 b.2).1.single)

noncomputable def phiOmega := listBy CommonFixed

theorem omegaLists : Lists phiOmega CommonFixed := by
  apply localIndex (fun _ g => g.1)
  intro A a
  have u := railSpec a (by decide : 0 < 2)
  have y : MatLT A (numbered 3 A) := by
    apply Classical.byContradiction
    intro z
    have hi (X : Matrix) (b : Std X) : ¬MatLT (numbered 3 X) X := by
      induction X using orderWF.induction with
      | h X ih =>
        intro l
        have f := (numberedSpec b 3).1
        exact ih _ ⟨f,l⟩ f (numberedUp 3 l)
    have eq := ((matTri _ _).resolve_left z).resolve_right (hi _ a)
    have t := congrArg List.length eq
    simp [numbered,Numbered.size] at t
  exact ⟨_,_,matTrans y (extend _ _ (by simp)),onBank u⟩

#print axioms onBank
#print axioms omegaLists
end IHMS2.Ledge
