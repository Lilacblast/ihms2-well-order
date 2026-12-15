import IHMS2Bounds.ReturnUpper
namespace IHMS2.Ridge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem treePrefix (x : Tree X) (a : Std A) (l : MatLT A (X ++ [ones 1])) :
    Std (X ++ A) := by
  obtain ⟨xs,u,v,rfl⟩ := factor a
  have h (D) (m : D ∈ xs) : ¬MatLT X D := by
    apply (fun t => (treeNext x).2.2 D (u _ m) t ?_)
    cases xs with
    | nil => cases m
    | cons Y ys =>
      rw [List.flatten_cons] at l
      have z := prefixLess (List.prefix_append _ _) l
      rcases List.mem_cons.mp m with rfl|m
      · exact z
      rcases (matTri Y D).resolve_left ((List.pairwise_cons.mp v).1 D m) with rfl|b
      · exact z
      exact matTrans b z
  have w : Trees (X::xs) := by
    intro D m
    rcases List.mem_cons.mp m with rfl|m
    · exact x
    exact u _ m
  exact assemble w (List.pairwise_cons.mpr ⟨h,v⟩)

theorem beforeOne (X) (a : Std A) : MatLT (X ++ A) (X ++ [ones 1]) := by
  rw [samePre]
  cases A with
  | nil => exact .shorter
  | cons c cs =>
    have p : c 0 = 0 := starts a.domain.1 0
    exact .first ⟨0,fun _ b => by omega,by rw [p];exact Nat.zero_lt_one⟩

open Classical in
noncomputable def addTree (X A : Matrix) :=
  if MatLT A (X ++ [ones 1]) then X ++ A else A

theorem addTreeUp (X) (a : Std A) (l : MatLT A B) : MatLT (addTree X A) (addTree X B) := by
  unfold addTree
  split
  · split
    · exact (samePre X).mpr l
    · rename_i u
      rcases (matTri _ _).resolve_left u with e|e
      · rw [e];exact beforeOne X a
      exact matTrans (beforeOne X a) e
  · rename_i q
    rw [if_neg (fun b => q (matTrans l b))]
    exact l

theorem addTreeSpec (x : Tree X) (a : Std A) :
    Std (addTree X A) ∧ ¬MatLT (addTree X A) X := by
  unfold addTree
  split
  · rename_i t
    exact ⟨treePrefix x a t,preNoninc (List.prefix_append _ _)⟩
  · rename_i t
    exact ⟨a,fun l => t (extendRight l _)⟩

theorem addTreeBelow (x : Tree X) (t : Tree T) (l : MatLT X T) (a : earlier A T) :
    MatLT (addTree X A) T := by
  unfold addTree
  split
  · rcases (matTri _ _).resolve_left ((treeNext x).2.2 T t l) with r|r
    · rw [r];exact beforeOne _ a.1
    exact matTrans (beforeOne _ a.1) r
  exact a.2

#print axioms treePrefix
#print axioms addTreeBelow
end IHMS2.Ridge
