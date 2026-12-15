import IHMS2Bounds.RootCone
namespace IHMS2.Hill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

def bump (v : Col) (c : Col) : Col := fun j => c j + v j
def plusWord (v : Col) (A : Matrix) := A.map (bump v)
def joinV (V : Matrix) (v : Col) (A : Matrix) := V ++ plusWord v A

@[simp] theorem plusSize (v A) : (plusWord v A).length = A.length := List.length_map _

theorem plusRead (v j) (l : i < A.length) :
    rows (plusWord v A) j i = rows A j i + v j := by
  simp [rows,plusWord,bump,List.getElem?_eq_getElem l]

theorem plusUp (g : MatLT A B) (v) : MatLT (plusWord v A) (plusWord v B) := by
  induction g with
  | shorter => exact .shorter
  | first g =>
    obtain ⟨j,u,w⟩ := g
    exact .first ⟨j,fun i a => congrArg (· + v i) (u i a),Nat.add_lt_add_right w _⟩
  | rest _ ih => exact .rest ih

theorem plusSign (v A B) : MatLT (plusWord v A) (plusWord v B) ↔ MatLT A B := by
  refine ⟨fun l => ?_,fun v => plusUp v _⟩
  rcases matTri A B with u|u|u
  · exact u
  · subst A;exact False.elim (matIrrefl l)
  exact False.elim (matAsym l (plusUp u v))

theorem joinVSign (V v A B) : MatLT (joinV V v A) (joinV V v B) ↔ MatLT A B := by
  rw [joinV,joinV,samePre,plusSign]

@[simp] theorem plusJoin (v A B) :
    plusWord v (A ++ B) = plusWord v A ++ plusWord v B := List.map_append


theorem plusAdd (v u A) : plusWord v (plusWord u A) =
    plusWord (fun i => v i + u i) A := by
  rw [plusWord,plusWord,plusWord,List.map_map]
  congr 1
  funext c j
  simp only [Function.comp_apply,bump]
  omega

def blocks (V : Matrix) (v : Col) : Nat → Matrix
  | 0 => []
  | k+1 => joinV V v (blocks V v k)

theorem blocksSize (V v k) : (blocks V v k).length = k * V.length := by
  induction k with
  | zero => simp [blocks]
  | succ k ih => simp only [blocks,joinV,List.length_append,plusSize,ih,Nat.succ_mul,Nat.add_comm]

theorem blocksHit (a : MatLT A (joinV V v A)) (l : A.length < k * V.length) :
    MatLT A (blocks V v k) := by
  have hit (n) : ∃ D, MatLT A (blocks V v n ++ D) := by
    induction n with
    | zero => exact ⟨_,a⟩
    | succ n ih =>
      obtain ⟨D,g⟩ := ih
      have z := matTrans a ((joinVSign V v _ _).mpr g)
      rw [joinV,plusJoin,← List.append_assoc] at z
      exact ⟨_,z⟩
  rw [← blocksSize V v k] at l
  obtain ⟨D,step⟩ := hit k
  rcases matTri A (blocks V v k) with w|w|w
  · exact w
  · rw [w] at l;omega
  exact False.elim (matAsym step (Public.appendLess w (Nat.le_of_lt l) D))

theorem blocksBelow (l : ¬MatLT (blocks V v (k+1)) A) :
    MatLT A (joinV V v A) ∨ A = [] ∧ V = [] := by
  by_cases z : MatLT A (joinV V v A)
  · exact .inl z
  right
  have low (x) : ¬MatLT A (blocks V v x) := by
    induction x with
    | zero => intro a;cases a
    | succ n ih =>
      rw [blocks]
      intro u
      rcases (matTri _ _).resolve_left ih with e|e
      · exact z (by rwa [← e] at u)
      exact z (matTrans u ((joinVSign _ _ _ _).mpr e))
  have e := ((matTri _ _).resolve_left l).resolve_right (low _)
  have y : V.length = 0 := by
    apply Classical.byContradiction;intro n
    have up (m) : MatLT (blocks V v m) (blocks V v (m+1)) := by
      induction m with
      | zero => cases V with
        | nil => contradiction
        | cons => exact .shorter
      | succ m ih => exact (joinVSign _ _ _ _).mpr ih
    exact low (k+2) (by rw [← e];exact up _)
  exact ⟨List.length_eq_zero_iff.mp (by rw [← e,blocksSize,y,Nat.mul_zero]),
    List.length_eq_zero_iff.mp y⟩

#print axioms blocksHit
#print axioms blocksBelow

end IHMS2.Hill
