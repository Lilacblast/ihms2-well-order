import IHMS2Bounds.StackUpper
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem sizeBelow (x : Sized n X) (g : Bank V (n+1)) : MatLT X (summit V (n+1)) := by
  have u : ¬Below (n+1) (summit V (n+1)) := by
    intro b
    have y := b (ones (n+1+1)) (by simp [summit]) (n+1) (Nat.le_refl _)
    simp [ones] at y
  have a := (rowSegment x.1.std (n+1)).mp x.2
  rcases (matTri _ _).resolve_left (mt (rowSegment g.top (n+1)).mpr u) with e|e
  · rwa [e]
  exact matTrans a e

noncomputable def plantedPair (n : Nat) (V X A : Matrix) := stack (n+1) V (cover X A ++ X)

theorem plantMap (x : Sized n X) (g : Bank V (n+1)) :
    Local (Planted n X) (summit V (n+1)) (plantedPair n V X) := by
  constructor
  · intro A a
    have q := coverSpec x.1 a.1
    have c := putPair q.1 x.1 q.2
    have r := trees.up (addTreeSpec x.1 a.1).1 g.top
      (addTreeBelow x.1 g.tree (sizeBelow x g) a)
    have f : enumerate (summit V (n+1)) = summit V (n+1) := by
      simpa only [phi] using summitFixed g (Nat.succ_pos n)
    rw [f] at r
    have h : MatLT (cover X A ++ X) (summit V (n+1)) := by
      simpa [cover] using attachLess (C:=X) r q.1.ne g.tree.single (starts x.1.std.domain.1 0) []
    refine ⟨⟨stack (n+1) V (cover X A),fun i b l j k => g.filled _ i b l j (by omega),by rw [stackLen];have := g.pos;omega,
      g.standard c h,?_⟩,belowSummit c _ _⟩
    simp [plantedPair,stack,joinV,plusJoin]
  intro A B a b l
  exact (joinVSign _ _ _ _).mpr (attachLess (coverUp x.1 a.1 b.1 l)
    (coverSpec x.1 a.1).1.ne (coverSpec x.1 b.1).1.single (starts x.1.std.domain.1 0) _)

#print axioms plantMap
end IHMS2.Arc
