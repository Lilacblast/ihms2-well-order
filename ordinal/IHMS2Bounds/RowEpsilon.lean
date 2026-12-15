import IHMS2Bounds.CrownStandard
namespace IHMS2.Crown
open Columns Copies Spine Certificate Routes Forest
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {xs : List Matrix}

theorem belowOfLe (g : Std A) (f : Std B) (b : Below n B) (t : ¬MatLT B A) :
    Below n A := by
  rcases (matTri _ _).resolve_left t with e|e
  · exact e ▸ b
  exact (rowSegment g _).mpr (matTrans e ((rowSegment f _).mp b))

theorem enumBound (pos : 0 < n) (g : Std A) (b : Below n A) :
    ¬MatLT (wrap n A) (enumerate A) := by
  induction A using orderWF.induction with
  | h A ih =>
    apply (enumSpec g).2.1
    refine ⟨(wrapTree pos g b).1,?_⟩
    intro B l
    have m := ih B l l.1 (belowOfLe l.1 g b (matAsym l.2))
    rcases (matTri _ _).resolve_left m with e|e
    · rw [← e];exact wrapUp l.2 _
    exact matTrans e (wrapUp l.2 _)

theorem enumHeight (pos : 0 < n) (g : Std A) : Below n (enumerate A) ↔ Below n A :=
  ⟨fun b => belowOfLe g (enumTree g).std b (enumAbove g),
   fun b => belowOfLe (enumTree g).std (wrapStd g b) (wrapBound b) (enumBound pos g b)⟩

theorem apexFixed (pos : 0 < n) : enumerate [zero,ones (n+1)] = [zero,ones (n+1)] := by
  have g := (Public.topSharp n).1
  have t : NextTree [zero,ones (n+1)] [zero,ones (n+1)] := by
    refine ⟨⟨g,by simp,apexSingle _⟩,?_⟩
    intro B l
    exact (rowSegment (enumTree l.1).std _).mp
      ((enumHeight pos l.1).mpr ((rowSegment l.1 _).mpr l.2))
  exact ((matTri _ _).resolve_left (enumAbove g)).resolve_right ((enumSpec g).2.1 _ t)

def BWord (n : Nat) (xs : List Matrix) : Prop := CNF xs ∧ ∀ A, A ∈ xs → Below n A

theorem sumBound (g : Word xs) (pos : 0 < n) :
    Below n (sumPowers xs) ↔ ∀ A, A ∈ xs → Below n A := by
  constructor
  · intro b A m
    apply (enumHeight pos (g A m)).mp
    intro c u
    exact b c (List.mem_flatten.mpr ⟨_,List.mem_map_of_mem m,u⟩)
  intro b c u
  obtain ⟨T,t,v⟩ := List.mem_flatten.mp u
  obtain ⟨A,m,rfl⟩ := List.mem_map.mp t
  exact (enumHeight pos (g _ m)).mpr (b _ m) _ v

theorem rowEpsilon (pos : 0 < n) :
    (∀ xs, BWord n xs → Std (sumPowers xs) ∧ Below n (sumPowers xs)) ∧
    (∀ A, Std A → Below n A → ∃ xs, BWord n xs ∧ sumPowers xs = A) ∧
    (∀ xs ys, BWord n xs → BWord n ys → sumPowers xs = sumPowers ys → xs = ys) ∧
    (∀ xs ys, BWord n xs → BWord n ys →
      (MatLT (sumPowers xs) (sumPowers ys) ↔ List.Lex MatLT xs ys)) := by
  refine ⟨fun _ h => ⟨sumStd h.1,(sumBound h.1.1 pos).mpr h.2⟩,?_,
    fun _ _ a b => sumInj a.1.1 b.1.1,fun _ _ a b => sumSign a.1.1 b.1.1⟩
  intro A g t
  obtain ⟨xs,v,rfl⟩ := sumOnto g
  exact ⟨xs,⟨v,(sumBound v.1 pos).mp t⟩,rfl⟩

#print axioms enumHeight
#print axioms apexFixed
#print axioms rowEpsilon
end IHMS2.Crown
