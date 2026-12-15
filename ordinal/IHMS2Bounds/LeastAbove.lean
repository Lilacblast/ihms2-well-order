import IHMS2Bounds.WholeCopies
namespace IHMS2.Forest
open Columns Copies Spine Certificate Routes
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

theorem finiteLeast (P : Matrix → Prop) (a : ∀ i, P [zero,ones (i+1)]) (g : Std A) :
    ∃ R, Std R ∧ P R ∧ MatLT A R ∧ ∀ C, Std C → P C → MatLT C R → ¬MatLT A C := by
  obtain ⟨n,f⟩ := stdBounded g
  let S x := ∃ R, x = some R ∧ Std R ∧ P R ∧ MatLT A R
  have e : ∃ x, S x := ⟨_,_,rfl,(Public.topSharp n).1,a n,topAbove g.domain.1 f⟩
  have sub : ∀ x, S x → Public.Standard x := by
    rintro _ ⟨R,rfl,t,_⟩;exact t
  obtain ⟨_,⟨R,rfl,b,h,w⟩,l⟩ := Public.leastStandard S sub e
  refine ⟨R,b,h,w,?_⟩
  intro C t p v z
  rcases l _ ⟨C,rfl,t,p,z⟩ with i|i
  · rw [Option.some.inj i] at v;exact matIrrefl v
  exact matAsym v i

theorem splitUpper (l : MatLT A R) (g : Std R) (k : Nat) :
    ∃ p B, R.length = p+1 ∧ Next (rows R) p k B := by
  have ne : R ≠ [] := by intro e;subst R;cases l
  obtain ⟨p,t⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (List.length_pos_iff.mpr ne))
  obtain ⟨n,u⟩ := stdBounded g
  obtain ⟨B,x⟩ := Next.exists (n:=n) (g.domain.1 p (by omega))
    (fun j b => atRow u (by omega) b) k
  exact ⟨p,B,t,x⟩

theorem addZero (g : Std A) : Std (A ++ [zero]) := by
  obtain ⟨R,b,_,l,v⟩ := finiteLeast (fun _ => True) (fun _ => trivial) g
  obtain ⟨p,B,len,x⟩ := splitUpper l b A.length
  have u := b.domain.1
  have r := u p (by omega)
  have s := Public.FS.expand len x
  have y := x.less r
  rw [colsOfLength len] at y
  have no := v _ (.move b s) trivial y
  cases x with
  | copy h _ _ a =>
    exact False.elim (no (s.beyond g l u (stdBounded b) ⟨_,len,h,a.1⟩ (Nat.le_refl _)))
  | pop z =>
    have t : A = cols (rows R) 0 p := by
      rcases matTri A _ |>.resolve_left no with e|e
      · exact e
      obtain ⟨k,C,d,f⟩ := universal g.domain.2.1 R u (stdBounded b) l
      rw [Option.some.inj (d.unique (.expand len (.pop z)))] at f
      exact False.elim (f e)
    have w : (fun j => rows R j p) = zero := funext z
    have eq := colsOfLength len
    rw [colsEnd,w,← t] at eq
    rwa [eq]

theorem numberedAll (g : Std A) : Tree (Numbered.stamp 0 (A ++ [zero])) :=
  numberedTree (addZero g) (by simp)

theorem nextIncreasing (l : MatLT A B) : MatLT (A ++ [zero]) (B ++ [zero]) := by
  induction l with
  | shorter =>
    rename_i x xs
    by_cases h : ∀ j, x j = 0
    · have t : x = zero := funext h
      subst x
      apply MatLT.rest
      cases xs <;> exact .shorter
    have nz : ∃ j, 0 < x j := by
      apply Classical.byContradiction;intro z
      exact h (fun j => Nat.eq_zero_of_le_zero (Nat.le_of_not_gt (fun e => z ⟨j,e⟩)))
    obtain ⟨j,q,v⟩ := leastWitness nz
    exact .first ⟨j,fun i a => (Nat.eq_zero_of_le_zero (Nat.le_of_not_gt
      (fun t => Nat.not_le_of_gt a (v i t)))).symm,q⟩
  | first t => exact .first t
  | rest _ ih => exact .rest ih

#print axioms finiteLeast
#print axioms addZero
#print axioms numberedAll
#print axioms nextIncreasing
end IHMS2.Forest
