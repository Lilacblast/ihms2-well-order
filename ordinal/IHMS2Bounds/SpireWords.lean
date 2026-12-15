import IHMS2Bounds.FirstEpsilon
namespace IHMS2.Spire
open Columns Copies Spine Certificate Routes Forest Crown
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

def inc (t j : Nat) := if j = 0 then t else 0
def liftRow (t : Nat) (c : Col) : Col := fun j => c j + inc t j
def liftWord (t : Nat) (A : Matrix) := A.map (liftRow t)
def graft (V : Matrix) (t : Nat) (A : Matrix) := V ++ liftWord t A

@[simp] theorem liftLen (t A) : (liftWord t A).length = A.length := List.length_map _

theorem liftRead (t j) (l : i < A.length) :
    rows (liftWord t A) j i = rows A j i + inc t j := by
  simp [rows,liftWord,liftRow,List.getElem?_eq_getElem l]

theorem liftUp (g : MatLT A B) (t) : MatLT (liftWord t A) (liftWord t B) := by
  induction g with
  | shorter => exact .shorter
  | first g =>
    obtain ⟨j,u,w⟩ := g
    exact .first ⟨j,fun i a => congrArg (· + inc t i) (u i a),Nat.add_lt_add_right w _⟩
  | rest _ ih => exact .rest ih

theorem liftSign (t A B) : MatLT (liftWord t A) (liftWord t B) ↔ MatLT A B := by
  refine ⟨fun l => ?_,fun t => liftUp t _⟩
  rcases matTri A B with u|u|u
  · exact u
  · subst A;exact False.elim (matIrrefl l)
  exact False.elim (matAsym l (liftUp u t))

theorem graftSign (V t A B) : MatLT (graft V t A) (graft V t B) ↔ MatLT A B := by
  rw [graft,graft,samePre,liftSign]

@[simp] theorem liftJoin (t A B) :
    liftWord t (A ++ B) = liftWord t A ++ liftWord t B := List.map_append

theorem liftPlus (t d A) : liftWord t (liftWord d A) = liftWord (t+d) A := by
  rw [liftWord,liftWord,liftWord,List.map_map]
  congr 1
  funext c j
  simp only [Function.comp_apply,liftRow,inc]
  split <;> omega

def tower (V : Matrix) (t : Nat) : Nat → Matrix
  | 0 => []
  | k+1 => graft V t (tower V t k)

theorem towerSize (V t k) : (tower V t k).length = k * V.length := by
  induction k with
  | zero => simp [tower]
  | succ k ih => simp only [tower,graft,List.length_append,liftLen,ih,Nat.succ_mul,Nat.add_comm]

theorem towerHit (a : MatLT A (graft V t A)) (l : A.length < k * V.length) :
    MatLT A (tower V t k) := by
  have hit (n) : ∃ D, MatLT A (tower V t n ++ D) := by
    induction n with
    | zero => exact ⟨_,a⟩
    | succ n ih =>
      obtain ⟨D,g⟩ := ih
      have z := matTrans a ((graftSign V t _ _).mpr g)
      rw [graft,liftJoin,← List.append_assoc] at z
      exact ⟨_,z⟩
  rw [← towerSize V t k] at l
  obtain ⟨D,v⟩ := hit k
  rcases matTri A (tower V t k) with w|w|w
  · exact w
  · rw [w] at l;omega
  exact False.elim (matAsym v (Public.appendLess w (Nat.le_of_lt l) D))

theorem towerBelow (l : ¬MatLT (tower V t (k+1)) A) :
    MatLT A (graft V t A) ∨ A = [] ∧ V = [] := by
  by_cases z : MatLT A (graft V t A)
  · exact .inl z
  right
  have low (x) : ¬MatLT A (tower V t x) := by
    induction x with
    | zero => intro a;cases a
    | succ n ih =>
      rw [tower]
      intro u
      rcases (matTri _ _).resolve_left ih with e|e
      · exact z (by rwa [← e] at u)
      exact z (matTrans u ((graftSign _ _ _ _).mpr e))
  have e := ((matTri _ _).resolve_left l).resolve_right (low _)
  have y : V.length = 0 := by
    apply Classical.byContradiction;intro n
    have up (m) : MatLT (tower V t m) (tower V t (m+1)) := by
      induction m with
      | zero => cases V with
        | nil => contradiction
        | cons => exact .shorter
      | succ m ih => exact (graftSign _ _ _ _).mpr ih
    exact low (k+2) (by rw [← e];exact up _)
  exact ⟨List.length_eq_zero_iff.mp (by rw [← e,towerSize,y,Nat.mul_zero]),
    List.length_eq_zero_iff.mp y⟩

#print axioms towerHit
#print axioms towerBelow
end IHMS2.Spire
