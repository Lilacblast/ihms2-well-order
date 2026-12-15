import IHMS2Bounds.PrefixMoves
namespace IHMS2.Forest
open Columns Copies Spine Certificate Routes
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {xs ys : List Matrix}

def Trees (xs : List Matrix) := ∀ A, A ∈ xs → Tree A
def Sorted (xs : List Matrix) := xs.Pairwise (fun A B => ¬MatLT A B)

theorem Trees.head (v : Trees (A::xs)) : Tree A := v _ List.mem_cons_self

theorem Trees.tail (v : Trees (A::xs)) : Trees xs :=
  fun _ h => v _ (List.mem_cons_of_mem _ h)

theorem Trees.starts (v : Trees xs) : rows xs.flatten 0 0 = 0 := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    rw [List.flatten_cons,preRows (List.length_pos_iff.mpr v.head.ne),Forest.starts v.head.std.domain.1]

theorem nilLess (h : Trees (A::xs)) : MatLT [] (A::xs).flatten := by
  have t : (A::xs).flatten ≠ [] := fun e =>
    h.head.ne (List.flatten_eq_nil_iff.mp e _ List.mem_cons_self)
  cases e : (A::xs).flatten with
  | nil => contradiction
  | cons => exact .shorter

theorem lexFlatten (t : List.Lex MatLT xs ys) (a : Trees xs) (b : Trees ys) :
    MatLT xs.flatten ys.flatten := by
  induction t with
  | nil => exact nilLess b
  | rel h => exact attachLess h a.head.ne b.head.single a.tail.starts _
  | cons _ ih =>
    rw [List.flatten_cons,List.flatten_cons,samePre]
    exact ih a.tail b.tail

theorem lexTri (xs ys : List Matrix) : List.Lex MatLT xs ys ∨ xs = ys ∨ List.Lex MatLT ys xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .inr (.inl rfl)
    | cons => exact .inl .nil
  | cons x xs ih =>
    cases ys with
    | nil => exact .inr (.inr .nil)
    | cons y ys =>
      rcases matTri x y with l|e|l
      · exact .inl (.rel l)
      · subst y
        rcases ih ys with u|u|u
        · exact .inl (.cons u)
        · rw [u];exact .inr (.inl rfl)
        exact .inr (.inr (.cons u))
      exact .inr (.inr (.rel l))

theorem flattenSign (a : Trees xs) (b : Trees ys) :
    MatLT xs.flatten ys.flatten ↔ List.Lex MatLT xs ys := by
  refine ⟨fun t => ?_,fun h => lexFlatten h a b⟩
  rcases lexTri xs ys with l|l|l
  · exact l
  · subst ys;exact False.elim (matIrrefl t)
  exact False.elim (matAsym t (lexFlatten l b a))

theorem flattenInj (a : Trees xs) (b : Trees ys) (e : xs.flatten = ys.flatten) : xs = ys := by
  rcases lexTri xs ys with t|t|t
  · exact False.elim (matIrrefl (e ▸ lexFlatten t a b))
  · exact t
  exact False.elim (matIrrefl (e ▸ lexFlatten t b a))

theorem powerMajor (a : Tree A) (v : Trees xs) (f : ∀ B, B ∈ xs → ¬MatLT A B) :
    ¬MatLT (power A xs.length) xs.flatten := by
  induction xs with
  | nil => exact matIrrefl
  | cons B xs ih =>
    rw [List.length_cons,powerSucc,List.flatten_cons]
    rcases (matTri A B).resolve_left (f B List.mem_cons_self) with e|l
    · subst B
      rw [samePre]
      exact ih v.tail (fun _ m => f _ (List.mem_cons_of_mem _ m))
    exact matAsym (attachLess l v.head.ne a.single v.tail.starts _)

theorem assemble (a : Trees xs) (q : Sorted xs) : Std xs.flatten := by
  induction xs with
  | nil => exact .zero
  | cons P xs ih =>
    obtain ⟨c,d⟩ := List.pairwise_cons.mp q
    have g := a.head.powerStd (xs.length+1)
    rw [powerSucc] at g
    exact replaceSuffix g (a.head.powerStd _) (ih a.tail d) (powerMajor a.head a.tail c)

#print axioms lexFlatten
#print axioms flattenSign
#print axioms flattenInj
#print axioms assemble
end IHMS2.Forest
