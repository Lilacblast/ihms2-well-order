import IHMS2Bounds.CrownBlocks
namespace IHMS2.Crown
open Columns Copies Spine Certificate Routes Forest
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {M' N' : Rows}

/-- If the shorter word ends with zeros above h, a loss is decided no
    later than row h of its last column. -/
theorem firstLoss (b : k < w) (z : ∀ j, h < j → N j k = 0)
    (t : MatLT (cols M 0 w) (cols N 0 (k+1))) :
    ∃ i j, i ≤ k ∧ (i < k ∨ j ≤ h) ∧ First M N i j := by
  rcases gap t with ⟨u,_⟩|⟨i,j,u,v,l⟩
  · rw [colsSize,colsSize] at u;omega
  rw [colsSize] at u v
  have d := l.2.2
  rw [colsRead _ u,colsRead _ v] at d
  refine ⟨i,j,by omega,?_,?_,?_,d⟩
  · by_cases a : i < k
    · exact .inl a
    obtain rfl : i = k := by omega
    exact .inr (Nat.le_of_not_gt (fun t => Nat.not_lt_zero _ ((z _ t) ▸ d)))
  · intro x y r
    have e := l.1 x y r
    rwa [colsRead _ (Nat.lt_trans y u),colsRead _ (Nat.lt_trans y v)] at e
  intro r e
  have a := l.2.1 r e
  rwa [colsRead _ u,colsRead _ v] at a

theorem lossEq (b : k < w) (z : ∀ j, h < j → N j k = 0)
    (z' : ∀ j, h < j → N' j k = 0)
    (l : ∀ i, i ≤ k → ∀ j, i < k ∨ j ≤ h →
      ((M j i = N j i ↔ M' j i = N' j i) ∧ (M j i < N j i ↔ M' j i < N' j i))) :
    MatLT (cols M 0 w) (cols N 0 (k+1)) ↔ MatLT (cols M' 0 w) (cols N' 0 (k+1)) := by
  constructor
  · intro t
    obtain ⟨i,j,v,q,d⟩ := firstLoss b z t
    have e : First M' N' i j := by
      refine ⟨fun x u r => (l x (by omega) r (.inl (by omega))).1.mp (d.1 x u r),
        fun r u => (l i v r (by omega)).1.mp (d.2.1 r u),(l i v j q).2.mp d.2.2⟩
    exact firstAt e (by omega) (by omega)
  intro t
  obtain ⟨i,j,v,q,d⟩ := firstLoss b z' t
  have e : First M N i j := by
    refine ⟨fun x u r => (l x (by omega) r (.inl (by omega))).1.mpr (d.1 x u r),
      fun r u => (l i v r (by omega)).1.mpr (d.2.1 r u),(l i v j q).2.mpr d.2.2⟩
  exact firstAt e (by omega) (by omega)

abbrev chunk (M : Rows) (p h r : Nat) := rebase (drop M r) (p-r) h (drop M r)

theorem chunkLast (z : Active h (fun j => M j p)) (l : s ≤ p) :
    ∀ j, h < j → chunk M p h s j (p-s) = 0 := by
  intro j h
  simp [chunk,rebase,drop,Nat.add_sub_of_le l,Nat.not_lt_of_ge (Nat.le_of_lt h),z.2 j h]

theorem Fits.chunkCell (f : Fits M Y p h n) (l : r+i ≤ p) (a : r+i < p ∨ j ≤ h) :
    chunk Y (p+1) h (r+1) j i = chunk M p h r j i + ones n j := by
  have e : Y j (r+i+1) = M j (r+i) + ones n j := by
    rcases Nat.lt_or_eq_of_le l with t|t
    · exact f.pre _ t _
    rw [t];exact f.edge _ (by omega)
  have d := f.deltaCell l j 1
  simp only [Nat.one_mul] at d
  rw [chunk,chunk,rebase,rebase,Nat.succ_sub_succ_eq_sub,d,drop,drop,
    show r+1+i=r+i+1 by omega,e]
  omega

theorem Fits.loss (f : Fits M Y p h n) (z : Active h (fun j => M j p))
    (z' : Active h (fun j => Y j (p+1))) (sp : s < p) (l : r ≤ s) :
    small Y h (p+1) (s+1) (r+1) ↔ small M h p s r := by
  simp only [small,trial,samePre]
  have t := chunkLast z' (Nat.succ_le_succ (Nat.le_of_lt sp))
  rw [Nat.succ_sub_succ_eq_sub] at t
  change MatLT (cols (chunk Y (p+1) h (r+1)) 0 (p+1-(r+1)+1))
    (cols (chunk Y (p+1) h (s+1)) 0 (p+1-(s+1)+1)) ↔
    MatLT (cols (chunk M p h r) 0 (p-r+1)) (cols (chunk M p h s) 0 (p-s+1))
  rw [Nat.succ_sub_succ_eq_sub,Nat.succ_sub_succ_eq_sub]
  apply lossEq (by omega) t (chunkLast z (Nat.le_of_lt sp))
  intro i u j v
  rw [f.chunkCell (by omega) (by omega),f.chunkCell (by omega) (by omega)]
  simp

#print axioms firstLoss
#print axioms lossEq
#print axioms Fits.loss
end IHMS2.Crown
