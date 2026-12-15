import IHMS2Bounds.CutExpansion
namespace IHMS2.Routes
open Columns Copies Certificate
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
/-- A route ends either at its target or at an actual obstruction in its own cone. -/
def EndAt (T R : Matrix) := R = T ∨ Barrier T R

theorem costStep (d : i < j) (len : B.length < T.length+p)
    (u : p < A.length)
    (v : k+R.length ≤ B.length + (T.length-1)*i) :
    (A.length-(p+1)+(k+1))+R.length ≤ A.length + (T.length-1)*j := by
  have b := Nat.mul_le_mul_left (T.length-1) (show i+1 ≤ j from d)
  rw [Nat.mul_succ] at b
  omega

theorem Pivot.measured (a : Pivot T A p) (g : Valid n A)
    (len : A.length = p+1) (bound : score T.length n p A < j) :
    ∃ R k, Walk A k R ∧ EndAt T R ∧
      k+R.length ≤ A.length+(T.length-1)*j := by
  induction j generalizing p A with
  | zero => omega
  | succ j ih =>
    obtain ⟨i,B,_,f,hi,lo⟩ := a.extend g len
    by_cases l : MatLT B T
    · exact ⟨A,0,.stay _,.inr (fullFailure g a.higher f hi l),by omega⟩
    have m : Move A B := ⟨List.length_pos_iff.mp (by omega),i,f⟩
    have b := m.valid g
    obtain ⟨R,k,path,z,cost⟩ :
        ∃ R k, Walk B k R ∧ EndAt T R ∧ k+R.length ≤ B.length+(T.length-1)*j := by
      rcases aboveSplit l with e|⟨q,e⟩
      · exact ⟨T,_,trim b e,.inl rfl,by omega⟩
      have pre : B.take (q+1) <+: B := List.take_prefix _ _
      have size : (B.take (q+1)).length = q+1 := by
        have := e.source
        rw [List.length_take];omega
      have old : score T.length n q (B.take (q+1)) = score T.length n q B := by
        simp only [score,rows,List.getElem?_take_of_lt (Nat.lt_succ_self q)]
      have v := a.next g len f hi e
      obtain ⟨R,k,w,y,c⟩ := ih e.cut (b.pre pre) size (by rw [old];omega)
      have := pre.length_le
      exact ⟨R,_,(trim b pre).concat w,y,by omega⟩
    have t := costStep (A:=A) (Nat.lt_succ_self j) lo a.source cost
    rw [len,Nat.sub_self,Nat.zero_add] at t
    exact ⟨R,_,.go m path,z,by rwa [len]⟩

def costBound (w n : Nat) := (w-1)*((w-1)*w^n)

theorem boundedRoute (g : Valid n A) (u : ¬ MatLT A T) :
    ∃ R k, Walk A k R ∧ EndAt T R ∧
      k+R.length ≤ A.length+costBound T.length n := by
  rcases aboveSplit u with e|⟨p,a⟩
  · have := e.length_le
    exact ⟨T,_,trim g e,.inl rfl,by omega⟩
  have pre : A.take (p+1) <+: A := List.take_prefix _ _
  have b := g.pre pre
  have l : (A.take (p+1)).length = p+1 := by
    have := a.source
    rw [List.length_take];omega
  obtain ⟨R,k,w,y,c⟩ := a.cut.measured b l (a.cut.bound b.mountain n)
  have := pre.length_le
  exact ⟨R,_,(trim g pre).concat w,y,by unfold costBound;omega⟩

#print axioms Pivot.measured
#print axioms boundedRoute
end IHMS2.Routes
