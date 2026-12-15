import IHMS2Bounds.NumberedStandard
namespace IHMS2.Forest
open Columns Copies Spine Certificate Routes
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

abbrev Std (A : Matrix) := Public.Standard (some A)

def Single (A : Matrix) := ∀ i, 0 < i → i < A.length → 0 < rows A 0 i

structure Tree (A : Matrix) : Prop where
  std : Std A
  ne : A ≠ []
  single : Single A

theorem starts (g : Legal A) (j) : rows A j 0 = 0 := by
  cases A with
  | nil => rfl
  | cons => exact Nat.eq_zero_of_le_zero (positionBound g (by simp) j)

theorem preRows (t : i < A.length) (B j) : rows (A ++ B) j i = rows A j i := by
  simp only [rows,List.getElem?_append_left t]

theorem postRows (A B : Matrix) (j i) : rows (A ++ B) j (A.length+i) = rows B j i := by
  simp only [rows,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

theorem Single.pre (f : Single B) (l : A <+: B) : Single A := by
  intro i v w
  obtain ⟨T,rfl⟩ := l
  rw [← preRows w T]
  exact f i v (by simp;omega)

theorem extendRight (t : MatLT A B) (D) : MatLT A (B ++ D) := by
  induction t with
  | shorter => exact .shorter
  | first e => exact .first e
  | rest _ ih => exact .rest ih

theorem extend (A B : Matrix) (v : B ≠ []) : MatLT A (A ++ B) := by
  have t : MatLT [] B := by cases B with
    | nil => contradiction
    | cons => exact .shorter
  simpa only [List.append_nil] using (samePre A).mpr t

theorem attachLess (t : MatLT A B) (a : A ≠ []) (b : Single B) (z : rows C 0 0 = 0)
    (D : Matrix) : MatLT (A ++ C) (B ++ D) := by
  apply extendRight
  rcases gap t with ⟨l,f⟩|⟨i,j,u,v,e⟩
  · by_cases n : C = []
    · simpa [n]
    have h := List.length_pos_iff.mpr a
    have g := List.length_pos_iff.mpr n
    have d : First (rows (A ++ C)) (rows B) A.length 0 := by
      refine ⟨fun x w j => (preRows w C j).trans (f x w j),fun _ q => by omega,?_⟩
      have r := postRows A C 0 0
      rw [Nat.add_zero,z] at r
      rw [r];exact b _ h l
    have m := firstAt d (a:=(A++C).length) (by simp;omega) l
    rwa [rowsCols,rowsCols] at m
  have d : First (rows (A ++ C)) (rows B) i j := by
    refine ⟨fun x w j => (preRows (Nat.lt_trans w u) C j).trans (e.1 x w j),
      fun k q => (preRows u C k).trans (e.2.1 k q),?_⟩
    rw [preRows u];exact e.2.2
  have m := firstAt d (a:=(A++C).length) (by simp;omega) v
  rwa [rowsCols,rowsCols] at m

theorem numberedTree (g : Std A) (a : A ≠ []) : Tree (Numbered.stamp 0 A) := by
  obtain ⟨s,n,t⟩ := Numbered.whole g a
  exact ⟨s,n,fun i b l => by rwa [t _ l]⟩

#print axioms attachLess
#print axioms numberedTree
end IHMS2.Forest
