import IHMS2Bounds.VectorWords
namespace IHMS2.Hill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem boundRows {U : Rows} (l : p ≤ B.length)
    (le : ∀ i, i < p → ∀ j, U j i ≤ rows B j i) :
    ¬ MatLT B (cols U 0 p) := by
  intro q
  rcases gap q with d|⟨i,j,_,ir,_,_,e⟩
  · rw [colsSize] at d; omega
  rw [colsSize] at ir
  rw [colsRead U ir] at e
  exact (Nat.not_le_of_lt e) (le i ir j)

theorem coneBound {f : Nat → Nat} (a : Source (rows A) A.length f)
    (l : x < A.length) (z : rows A h x = 0) :
    ¬ MatLT (plusWord (anchor (rows A) x) A) (cols (drop (rows A) x) 0 (f x)) := by
  have w : f 0 ≤ A.length := by simpa using (a.sizes.bound 0 (by omega)).2
  have upper := shiftedRootBound a l z
  have le : ¬ MatLT (plusWord (anchor (rows A) x) A)
      (cols (raised h (anchor (rows A) x) (rows A)) 0 (f 0)) := by
    apply boundRows (by simpa using w)
    intro i u j
    rw [plusRead _ _ (Nat.lt_of_lt_of_le u w)]
    simp only [raised]
    split <;> omega
  intro q
  exact (coneBetweenMat q _ le upper)
where
  coneBetweenMat {L R} (q : MatLT L R) (T) (a : ¬MatLT L T) (b : ¬MatLT T R) :
      False := by
    rcases (matTri L T).resolve_left a with e|e
    · exact b (by rwa [← e])
    exact b (matTrans e q)

theorem afterCone (s : Single B) (v0 : v 0 = M 0 x)
    (sb : MatLT (cols (drop M x) 0 p) (plusWord v B))
    (l : 0 < p) (b : p ≤ k) (z : p < k → M 0 (x+p) ≤ M 0 x) :
    MatLT (cols (drop M x) 0 k) (plusWord v B) := by
  rcases gap sb with ⟨w,e⟩|⟨i,j,la,lb,d,r,u⟩
  · rw [colsSize,plusSize] at w
    rw [colsSize] at e
    rcases Nat.eq_or_lt_of_le b with t|t
    · rwa [← t]
    have g : First (drop M x) (rows (plusWord v B)) p 0 := by
      refine ⟨fun i u j => (colsRead _ u _).symm.trans (e i u j),fun j e => by omega,?_⟩
      rw [plusRead _ _ w,v0]
      unfold drop
      have := s _ l w
      have := z t
      omega
    simpa only [rowsCols] using firstAt g t (b:=(plusWord v B).length) (by simpa using w)
  rw [colsSize] at la
  have t := colsRead (drop M x) la
  have g : First (drop M x) (rows (plusWord v B)) i j :=
    ⟨fun u b k => (colsRead _ (Nat.lt_trans b la) _).symm.trans (d u b k),
      fun k a => (t k).symm.trans (r k a), by rwa [← t j]⟩
  simpa only [rowsCols] using firstAt g (Nat.lt_of_lt_of_le la b) lb

theorem suffixBelow (a : Std A) (s : Single B) (g : MatLT A B)
    (l : x < A.length) (z : rows A h x = 0) :
    MatLT (cols (drop (rows A) x) 0 (A.length-x)) (plusWord (anchor (rows A) x) B) := by
  obtain ⟨f,r⟩ := a.domain.2.2
  obtain ⟨pos,sz⟩ := r.sizes.bound _ l
  have u := coneBound r l z
  have v := plusUp g (anchor (rows A) x)
  refine afterCone (p:=f x) s rfl ?_ pos (by omega)
    (fun d => r.sizes.outside _ l (by omega))
  rcases (matTri _ _).resolve_left u with eq|lo
  · rwa [← eq]
  exact matTrans lo v

theorem suffixShift (a : Std A) (s : Single B) (g : MatLT A B) (l : x < A.length) :
    MatLT (cols (drop (rows A) x) 0 (A.length-x)) (plusWord (anchor (rows A) x) B) := by
  obtain ⟨n,b⟩ := stdBounded a
  apply suffixBelow (h:=n) a s g l
  simpa [rows,List.getElem?_eq_getElem l] using b A[x] (List.getElem_mem l) n (Nat.le_refl _)

#print axioms suffixShift
#print axioms coneBound
#print axioms suffixBelow

end IHMS2.Hill
