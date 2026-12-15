import IHMS2Bounds.ReturnMaps
namespace IHMS2.Ridge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem raiseTree (y : Index B) (l : B.length = p+1)
    (act : Active 1 (fun j => rows B j p)) (e : dad (rows B) 1 p = some s)
    (pick : IsPicked (rows B) 1 p r) (k) :
    Index (output (rows B) 1 p s r k) := by
  have valid : Valid 2 B := ⟨y.1.std.domain.1,y.2⟩
  have mt := valid.1 p (by omega)
  have x := (pickIn e pick).1
  have b := (x.candidate (mt.canon 1) e).1
  have d := insideRank x.2 (memLast (rows B) 0 p) b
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
    (cols (blockStream (rows B) 1 p s r) 0 (k*(p-r))) 0 z
  rw [colsSize,colsRead _ (show z < k*(p-r) by omega),streamRead mt e x] at u
  rw [output,u]
  exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _)
    (show 0 < inc (rows B 0 p-rows B 0 r) 0 from Nat.sub_pos_of_lt d)) (Nat.le_add_left _ _)

theorem upperCofinal (v : Single V) (b : 0 < V.length) (y : Index B)
    (l : B.length = p+1) (act : Active 1 (fun j => rows B j p))
    (std : Std (mount V B)) (x : Tree X) (lt : MatLT X B)
    (a : earlier A (mount V B)) :
    ∃ Z U, Index Z ∧ MatLT X Z ∧ MatLT Z B ∧ Nest Z U ∧ MatLT A U ∧ MatLT U (mount V B) := by
  have valid : Valid 2 B := ⟨y.1.std.domain.1,y.2⟩
  have mt := valid.1 p (by omega)
  obtain ⟨r,f⟩ := pickExists (mt.canon 1) act.1
  obtain ⟨s,o,e,d⟩ := f
  have f : IsPicked (rows B) 1 p r := ⟨s,o,e,d⟩
  let k := X.length + A.length
  have q := Next.copy _ _ _ act e f (k:=k)
  have g := Public.FS.expand l q
  have w := upperMount v b valid l act e f std k
  have j : (mount V B).length = V.length+p+1 := by rw [mountLen,l,Nat.add_assoc]
  have hi : Public.LimitAt (some (mount V B)) := by
    refine ⟨_,j,1,?_⟩
    rw [mountRow _ (by omega)]
    exact Nat.succ_pos _
  refine ⟨_,_,raiseTree y l act e f k,g.beyond x.std lt valid.1 ⟨_,y.2⟩
    ⟨_,l,1,act.1⟩ (Nat.le_add_right _ _),?_,⟨V,v,b,.move std w,rfl⟩,
    w.beyond a.1 a.2 std.domain.1 (stdBounded std) hi (Nat.le_add_left _ _),?_⟩
  · simpa only [colsOfLength l] using q.less mt
  exact (joinVSign _ _ _ _).mpr (by simpa only [colsOfLength l] using q.less mt)

#print axioms upperCofinal
end IHMS2.Ridge
