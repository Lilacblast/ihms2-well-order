import IHMS2Bounds.TreeEnumeration
namespace IHMS2.Forest
open Columns Copies Spine Certificate Routes
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {xs ys : List Matrix}

def Word (xs : List Matrix) := ∀ A, A ∈ xs → Std A
def CNF (xs : List Matrix) := Word xs ∧ Sorted xs
noncomputable def sumPowers (xs : List Matrix) := (xs.map enumerate).flatten

theorem enumSign (a : Std A) (b : Std B) :
    MatLT (enumerate A) (enumerate B) ↔ MatLT A B := by
  refine ⟨fun l => ?_,enumUp a b⟩
  rcases matTri A B with t|t|t
  · exact t
  · subst B;exact False.elim (matIrrefl l)
  exact False.elim (matAsym l (enumUp b a t))

theorem enumSorted (a : Word xs) :
    Sorted (xs.map enumerate) ↔ Sorted xs := by
  induction xs with
  | nil => simp [Sorted]
  | cons A xs ih =>
    have b : Word xs := fun _ m => a _ (List.mem_cons_of_mem _ m)
    have t : ∀ B, B ∈ xs → (MatLT (enumerate A) (enumerate B) ↔ MatLT A B) :=
      fun B m => enumSign (a A List.mem_cons_self) (b B m)
    rw [List.map_cons,Sorted,Sorted,List.pairwise_cons,List.pairwise_cons]
    refine and_congr ?_ (ih b)
    constructor
    · intro h B q
      exact fun e => h _ (List.mem_map_of_mem q) ((t _ q).mpr e)
    intro h B q
    obtain ⟨C,m,rfl⟩ := List.mem_map.mp q
    exact fun e => h C m ((t _ m).mp e)

theorem enumList (v : Trees ys) : ∃ xs, Word xs ∧ xs.map enumerate = ys := by
  induction ys with
  | nil => exact ⟨[],by simp [Word],rfl⟩
  | cons A ys ih =>
    obtain ⟨X,a,rfl⟩ := (enumOnto v.head).imp (fun _ h => And.intro h.1 h.2.symm)
    obtain ⟨xs,b,e⟩ := ih v.tail
    refine ⟨X::xs,?_,by rw [List.map_cons,e]⟩
    intro B t
    rcases List.mem_cons.mp t with rfl|t
    · exact a
    exact b _ t

theorem enumTrees (a : Word xs) : Trees (xs.map enumerate) := by
  intro A m
  obtain ⟨B,t,rfl⟩ := List.mem_map.mp m
  exact enumTree (a B t)

theorem sumStd (v : CNF xs) : Std (sumPowers xs) :=
  assemble (enumTrees v.1) ((enumSorted v.1).mpr v.2)

theorem sumOnto (g : Std A) : ∃ xs, CNF xs ∧ sumPowers xs = A := by
  obtain ⟨ys,t,o,rfl⟩ := factor g
  obtain ⟨xs,v,rfl⟩ := enumList t
  exact ⟨_,⟨v,(enumSorted v).mp o⟩,rfl⟩

theorem sumUp (t : List.Lex MatLT xs ys) (a : Word xs) (b : Word ys) :
    MatLT (sumPowers xs) (sumPowers ys) := by
  apply lexFlatten _ (enumTrees a) (enumTrees b)
  induction t with
  | nil => exact .nil
  | rel l => exact .rel (enumUp (a _ List.mem_cons_self) (b _ List.mem_cons_self) l)
  | cons _ ih =>
    exact .cons (ih (fun _ q => a _ (List.mem_cons_of_mem _ q))
      (fun _ q => b _ (List.mem_cons_of_mem _ q)))

theorem sumSign (a : Word xs) (b : Word ys) :
    MatLT (sumPowers xs) (sumPowers ys) ↔ List.Lex MatLT xs ys := by
  refine ⟨fun e => ?_,fun t => sumUp t a b⟩
  rcases lexTri xs ys with l|l|l
  · exact l
  · subst ys;exact False.elim (matIrrefl e)
  exact False.elim (matAsym e (sumUp l b a))

theorem sumInj (a : Word xs) (b : Word ys) (e : sumPowers xs = sumPowers ys) : xs = ys := by
  rcases lexTri xs ys with l|l|l
  · exact False.elim (matIrrefl (e ▸ sumUp l a b))
  · exact l
  exact False.elim (matIrrefl (e ▸ sumUp l b a))

/-- Finite standard terms are order-isomorphic to nonincreasing finite words of
    finite standard terms, the usual presentation of omega raised to this order. -/
theorem epsilonFixed :
    ∃ f : List Matrix → Matrix,
      (∀ xs, CNF xs → Std (f xs)) ∧
      (∀ A, Std A → ∃ xs, CNF xs ∧ f xs = A) ∧
      (∀ xs ys, CNF xs → CNF ys → f xs = f ys → xs = ys) ∧
      (∀ xs ys, CNF xs → CNF ys → (MatLT (f xs) (f ys) ↔ List.Lex MatLT xs ys)) :=
  ⟨sumPowers,fun _ => sumStd,fun _ => sumOnto,
    fun _ _ a b => sumInj a.1 b.1,fun _ _ a b => sumSign a.1 b.1⟩

#print axioms enumSorted
#print axioms sumStd
#print axioms sumOnto
#print axioms sumSign
#print axioms epsilonFixed
end IHMS2.Forest
