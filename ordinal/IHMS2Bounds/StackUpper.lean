import IHMS2Bounds.StackMaps
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem stackTree (dep : 0 < n) (y : Sized n B) (l : B.length = p+1)
    (act : Active n (fun j => rows B j p)) (e : dad (rows B) n p = some s)
    (pick : IsPicked (rows B) n p r) (k) :
    Sized n (output (rows B) n p s r k) := by
  have valid : Valid (n+1) B := ⟨y.1.std.domain.1,y.2⟩
  have mt := valid.1 p (by omega)
  have x := (pickIn e pick).1
  have b := (x.candidate (mt.canon n) e).1
  have on := priorRows x.2 dep
  have d := insideRank on (memLast (rows B) 0 p) b
  have step := Public.FS.expand l (.copy _ _ _ act e pick (k:=k))
  refine ⟨⟨.move y.1.std step,List.ne_nil_of_length_pos (by simp [output];omega),?_⟩,
    ((show Move B _ from ⟨y.1.ne,k,step⟩).valid valid).2⟩
  intro i h w
  simp only [output,List.length_append,colsSize] at w
  rcases Nat.lt_or_ge i p with c|c
  · rw [output,preRows (by rwa [colsSize]),colsRead _ c]
    exact y.1.single i h (by omega)
  obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le c
  have u := postRows (cols (rows B) 0 p)
    (cols (blockStream (rows B) n p s r) 0 (k*(p-r))) 0 z
  rw [colsSize,colsRead _ (show z < k*(p-r) by omega)] at u
  rw [output,u,blockStream]
  have root := Nat.lt_of_le_of_lt (Nat.zero_le _) d
  have c := Nat.lt_of_lt_of_le root (rootField mt e x dep (z/(p-r)))
  rcases Nat.eq_zero_or_pos (z%(p-r)) with l|l
  · rw [l];exact c
  exact Nat.lt_trans c (higherCopies mt e x on (Nat.mod_lt _ (Nat.sub_pos_of_lt b)) l _)

theorem stackCofinal (dep : 0 < n) (v : Filled n V) (b : 0 < V.length) (y : Sized n B)
    (l : B.length = p+1) (act : Active n (fun j => rows B j p))
    (std : Std (stack (n+1) V B)) (x : Tree X) (lt : MatLT X B)
    (a : earlier A (stack (n+1) V B)) :
    ∃ Z U, Sized n Z ∧ MatLT X Z ∧ MatLT Z B ∧ Planted n Z U ∧ MatLT A U ∧ MatLT U (stack (n+1) V B) := by
  have valid : Valid (n+1) B := ⟨y.1.std.domain.1,y.2⟩
  have mt := valid.1 p (by omega)
  obtain ⟨r,f⟩ := pickExists (mt.canon n) act.1
  obtain ⟨s,o,e,d⟩ := f
  have f : IsPicked (rows B) n p r := ⟨s,o,e,d⟩
  let k := X.length + A.length
  have q := Next.copy _ _ _ act e f (k:=k)
  have g := Public.FS.expand l q
  have w := stackUpper (fun i t u => v i t u 0 dep) b valid l act e f std k
  have j : (stack (n+1) V B).length = V.length+p+1 := by rw [stackLen,l,Nat.add_assoc]
  have hi : Public.LimitAt (some (stack (n+1) V B)) := by
    refine ⟨_,j,n,?_⟩
    rw [stackRow _ (by omega)]
    simp [ones]
  refine ⟨_,_,stackTree dep y l act e f k,g.beyond x.std lt valid.1 ⟨_,y.2⟩
    ⟨_,l,n,act.1⟩ (Nat.le_add_right _ _),?_,⟨V,v,b,.move std w,rfl⟩,
    w.beyond a.1 a.2 std.domain.1 (stdBounded std) hi (Nat.le_add_left _ _),?_⟩
  · simpa only [colsOfLength l] using q.less mt
  exact (joinVSign _ _ _ _).mpr (by simpa only [colsOfLength l] using q.less mt)

#print axioms stackCofinal
end IHMS2.Arc
