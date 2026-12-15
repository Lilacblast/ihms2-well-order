import IHMS2Bounds.CrestTrials
namespace IHMS2.Terrace
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc Sill Diagonal
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v u z : Col}
variable {P Q : Matrix → Prop} {f : Matrix → Matrix}

theorem peakFilled (a : Peak V n v) : Filled n (Arc.peak V n v) := by
  intro i b l j k
  rw [Arc.peakLen] at l
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with t|rfl
  · rw [Arc.peak,preRows t]
    exact a.rim.start.pos i b t _ k
  rw [atPeak,crest,if_pos k]
  exact a.rim.high _ k

theorem peakParent (a : Peak A n u) (z : ∀ j, n ≤ j → v j = 0)
    (g : Std (joinV V v (Arc.peak A n u))) :
    dad (rows (Arc.peak (joinV V v A) n (fun j => v j + u j))) n (joinV V v A).length
      = some V.length := by
  have e := (joinOffset a.top (Arc.peakLen _ _ _) (peakActive _ _ _) a.pos z g).parent a.originDad
  rw [Nat.add_zero,crestJoin _ _ _ _ _ z] at e
  rwa [show (joinV V v A).length = V.length+A.length by simp [joinV]]

theorem joinSelect (a : Peak A n u) (x : Peak X n z) (c : Tree C)
    (l : MatLT (Arc.peak X n z) C) (s : MatLT (Arc.peak X n z) (Arc.peak A n u))
    (lo : ∀ j, n ≤ j → v j = 0)
    (g : Rooted (joinV V v A) n (fun j => v j + u j))
    (q : Std (C ++ Arc.peak X n z))
    (y : Std (joinV (joinV V v A) (fun j => v j + u j) (C ++ Arc.peak X n z))) :
    IsPicked (rows (joinV (joinV V v A) (fun j => v j + u j) (C ++ Arc.peak X n z))) n
      ((joinV V v A).length + (C.length + X.length)) 0 := by
  have w : (C ++ Arc.peak X n z).length = C.length + X.length + 1 := by simp [Nat.add_assoc]
  have active : Active n (fun j => rows (C ++ Arc.peak X n z) j (C.length + X.length)) := by
    simp only [postRows];exact peakActive X n z
  have zero : rows (C ++ Arc.peak X n z) 0 C.length = 0 := by
    simpa using (postRows C (Arc.peak X n z) 0 0).trans (starts x.top.domain.1 0)
  have par : dad (rows (C ++ Arc.peak X n z)) n (C.length+X.length) = some C.length := by
    rw [boundaryDad zero,rowsDrop,x.originDad];simp
  have cg : Std (joinV V v (Arc.peak A n u)) := by rw [crestJoin _ _ _ _ _ lo];exact g.top
  have d := joinOffset q w active (by have := x.pos;omega) g.clear y
  apply entryBase a.depth d (joinSeam g q (by omega)) (peakParent a lo cg) zero par
  intro _
  let B := joinV V v A
  let b := fun j => v j + u j
  let U := joinV B b (C ++ Arc.peak X n z)
  have len : U.length = B.length + (C.length + X.length) + 1 := by
    simp only [U,joinV,List.length_append,plusSize,w,Nat.add_assoc]
  have l1 : V.length < B.length + (C.length + X.length) := by
    simp only [B,joinV,List.length_append,plusSize];have := a.pos;omega
  have yy (j) : rows (joinV A u (C ++ Arc.peak X n z)) j 0 = 0 := by
    rw [joinV,preRows a.pos];exact a.rim.start.start j
  have one := shiftedTrial yy (a.filled _) lo (nestedJoin V v A u (C ++ Arc.peak X n z)).symm len l1
  have size : (joinV B b C).length = B.length + C.length := by simp [joinV]
  have two := shiftedTrial (starts x.top.domain.1) (peakFilled x) g.clear
    (joinTail B b C (Arc.peak X n z)) len (by rw [size];have := x.pos;omega)
  rw [size] at two
  have above : MatLT (Arc.peak X n z) (joinV A u (C ++ Arc.peak X n z)) := by
    rw [joinTail];exact extendRight (shortPeak x.top c l s a.rim.clear) _
  intro loss
  unfold small at loss
  rw [one,two,samePre,plusSign] at loss
  exact matAsym above loss

#print axioms peakParent
#print axioms joinSelect
end IHMS2.Terrace
