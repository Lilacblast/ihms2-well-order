import IHMS2Bounds.ShortestPath
import IHMS2Bounds.SharpCrossing
namespace IHMS2.Routes
open Columns Copies Certificate
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
theorem Choice.small (q : Choice A T (i+1) B) (g : Valid n A) :
    A.length ≤ T.length ∧ i+1 ≤ T.length-(A.length-1) ∧
    B.length+1 ≤ A.length + (T.length-1) := by
  have step := q.step
  cases step with
  | zero => exact False.elim (q.move.1 rfl)
  | @expand _ p _ _ l z =>
    have a := g.mountain p (by omega)
    cases z with
    | pop t =>
      have := q.first i _ (.expand l (.pop t)) q.high
      omega
    | copy h s r act d pick =>
      let R := output (rows A) h p s r i
      have f : Public.FS (some A) i (some R) := .expand l (.copy _ _ _ act d pick)
      have e : MatLT R T := Classical.byContradiction fun m =>
        Nat.not_succ_le_self i (q.first _ _ f m)
      have lt : R.length < T.length := Nat.lt_of_not_ge fun u =>
        (fullFailure g q.above f u e).skip _ _ q.step |> q.high
      have rp := ((pickIn d pick).1.candidate (a.canon h) d).1
      have := Nat.le_mul_of_pos_right i (Nat.sub_pos_of_lt rp)
      simp only [R,output,List.length_append,colsSize] at lt
      simp only [output,List.length_append,colsSize,Nat.succ_mul]
      omega

theorem Choice.width (q : Choice A T i B) (g : Valid n A) :
    B.length < A.length ∨ (A.length ≤ T.length ∧ B.length+1 ≤ A.length + (T.length-1)) := by
  cases i with
  | succ i => exact .inr ⟨(q.small g).1,(q.small g).2.2⟩
  | zero =>
    have e := q.step
    cases e with
    | zero => exact False.elim (q.move.1 rfl)
    | expand l z => left;rw [eraseLast z,colsSize];omega

theorem Shortest.space (a : Shortest A (i+j) T) (g : Valid n A)
    (b : Walk A i B) (c : Walk B j T) :
    B.length ≤ max A.length (2*T.length-2) := by
  induction i generalizing A with
  | zero => cases b;omega
  | succ i ih =>
    rw [Nat.succ_add] at a
    obtain ⟨k,X,q⟩ : ∃ k X, Choice A T k X := by
      have h := (optimal g).mpr a
      cases h with
      | more q => exact ⟨_,_,q⟩
    cases b with
    | go t r =>
      obtain rfl := a.start g q t (r.concat c)
      have z := ih (a.peel g q) (t.valid g) r
      rcases q.width g with u|⟨u,h⟩ <;> omega

theorem zeroOrder (l : i < j) : MatLT (Public.zeros i) (Public.zeros j) :=
  prefixLen l (fun _ _ _ => rfl)

theorem sharpIndex (k : Nat) :
    Choice (spike 1) (Public.zeros (k+1)) k (Public.zeros (k+1)) := by
  refine ⟨(Public.finiteSharp k).2.2.2.2.2.1,Public.allZeroOutput k,matIrrefl,?_⟩
  intro j C f v
  rw [Option.some.inj (f.unique (Public.allZeroOutput j))] at v
  exact Nat.le_of_not_gt fun h => v (zeroOrder (by omega))

#print axioms Choice.small
#print axioms Shortest.space
#print axioms sharpIndex
end IHMS2.Routes
