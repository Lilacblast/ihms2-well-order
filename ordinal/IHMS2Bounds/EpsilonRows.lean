import IHMS2Bounds.FloorEpsilon
namespace IHMS2.Floor
open Columns Copies Spine Certificate Routes Forest Crown Spire
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

theorem ofFilled (std : Std A) (ne : A ≠ []) (f : Filled n A) : Head n A := by
  refine ⟨std,ne,?_⟩
  rintro i v w ⟨j,_,t⟩
  change rows A j i < ones n j at t
  rw [ones] at t
  split at t
  next b => have := f i v w j b;omega
  omega

theorem afterZero (a : Std A) (b : Below n A) :
    Std (A ++ [zero]) ∧ Below n (A ++ [zero]) ∧ (A ++ [zero]) ≠ [] := by
  refine ⟨addZero a,?_,by simp⟩
  intro c m j t
  rcases List.mem_append.mp m with u|u
  · exact b _ u _ t
  obtain rfl := List.mem_singleton.mp u
  rfl

def wrapNext (n : Nat) (A : Matrix) := wrap n (A ++ [zero])

theorem wrapNextSign (n A B) : MatLT (wrapNext n A) (wrapNext n B) ↔ MatLT A B := by
  rw [wrapNext,wrapNext,wrapSign]
  refine ⟨fun q => ?_,nextIncreasing⟩
  rcases matTri A B with u|rfl|u
  · exact u
  · exact False.elim (matIrrefl q)
  exact False.elim (matAsym q (nextIncreasing u))

theorem wrapNextFixed (n2 : 2 ≤ n) (a : Std A) (b : Below n A) :
    Eps (wrapNext n A) ∧ Below n (wrapNext n A) := by
  obtain ⟨s,w,_⟩ := afterZero a b
  have q := ofFilled (wrapStd s w) (by simp [wrap]) (filledWrap _ _)
  exact ⟨headFixed ⟨q.std,q.ne,q.high.lower n2⟩ (by simp [wrapNext,wrap]),wrapBound w⟩

theorem rowEpsilonEmbedding (n2 : 2 ≤ n) :
    ∃ f : Matrix → Matrix, (∀ A, Std A → Below n A → Eps (f A) ∧ Below n (f A)) ∧
      ∀ A B, MatLT (f A) (f B) ↔ MatLT A B :=
  ⟨wrapNext n,fun _ => wrapNextFixed n2,wrapNextSign _⟩

open Engine
-- The gain in the first row alone need not reflect standardness.
#guard accept [[0],[1,1],[2,1]]
#guard accept [[0],[1,1],[2],[3],[4,1]]
#guard validate [[0],[1],[2,1]]
#guard failure [[0],[1],[2,1]] == some 1

#print axioms rowEpsilonEmbedding
end IHMS2.Floor
