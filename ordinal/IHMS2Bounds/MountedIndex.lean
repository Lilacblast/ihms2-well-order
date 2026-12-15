import IHMS2Bounds.ForestInterval
namespace IHMS2.Ridge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

noncomputable def cover (X A : Matrix) := enumerate (addTree X A)

theorem coverSpec (x : Tree X) (a : Std A) :
    Tree (cover X A) ∧ ¬MatLT (cover X A) X := by
  have b := addTreeSpec x a
  refine ⟨trees.inSet b.1,?_⟩
  intro l
  rcases (matTri _ _).resolve_left (trees.above b.1) with e|e
  · exact b.2 (by rwa [← e])
  exact b.2 (matTrans e l)

theorem coverUp (x : Tree X) (a : Std A) (b : Std B) (l : MatLT A B) :
    MatLT (cover X A) (cover X B) :=
  trees.up (addTreeSpec x a).1 (addTreeSpec x b).1 (addTreeUp _ a l)

theorem putPair (a : Tree A) (b : Tree B) (w : ¬MatLT A B) : Std (A ++ B) := by
  have y : Trees [A,B] := by
    intro D u
    rcases List.mem_cons.mp u with rfl|u
    · exact a
    rw [List.mem_singleton.mp u];exact b
  simpa using assemble y (by simp [Sorted,w])

theorem indexBelow (x : Index X) (g : Bank V 2) : MatLT X (summit V 2) := by
  have u : ¬Below 2 (summit V 2) := by
    intro b
    have y := b (ones 3) (by simp [summit]) 2 (Nat.le_refl _)
    contradiction
  have a := (rowSegment x.1.std 2).mp x.2
  rcases (matTri _ _).resolve_left (mt (rowSegment g.top 2).mpr u) with e|e
  · rwa [e]
  exact matTrans a e

noncomputable def placed (V X A : Matrix) := mount V (cover X A ++ X)

theorem mountMap (x : Index X) (g : Bank V 2) :
    Local (Nest X) (summit V 2) (placed V X) := by
  constructor
  · intro A a
    have q := coverSpec x.1 a.1
    have c := putPair q.1 x.1 q.2
    have r := trees.up (addTreeSpec x.1 a.1).1 g.top
      (addTreeBelow x.1 g.tree (indexBelow x g) a)
    have f : enumerate (summit V 2) = summit V 2 := by
      simpa only [phi] using summitFixed g (by decide : 0 < 2)
    rw [f] at r
    have h : MatLT (cover X A ++ X) (summit V 2) := by
      simpa [cover] using attachLess (C:=X) r q.1.ne g.tree.single (starts x.1.std.domain.1 0) []
    refine ⟨⟨mount V (cover X A),g.single _,by rw [mountLen];have := g.pos;omega,
      g.standard c h,?_⟩,belowSummit c _ _⟩
    simp [placed,mount,joinV,plusJoin]
  intro A B a b l
  exact (joinVSign _ _ _ _).mpr (attachLess (coverUp x.1 a.1 b.1 l)
    (coverSpec x.1 a.1).1.ne (coverSpec x.1 b.1).1.single (starts x.1.std.domain.1 0) _)

#print axioms mountMap
end IHMS2.Ridge
