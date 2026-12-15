import IHMS2Bounds.ColumnFloor
namespace IHMS2.Floor
open Columns Copies Spine Certificate Routes Forest Crown Spire
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

theorem enlarge {c v : Col} (a : ¬ ColLT c (ones n)) (l : ∀ j, c j ≤ v j) :
    ¬ ColLT v (ones n) := by
  intro h
  rcases colTri c v with u|u|⟨i,_,e⟩
  · exact a (colTrans u h)
  · exact a (u ▸ h)
  exact Nat.not_lt_of_ge (l i) e

theorem keepFloor (g : Mountain M p) (zeroAt : ∀ j, M j 0 = 0)
    (src : ∀ i, 0 < i → i ≤ p → ¬ColLT (fun j => M j i) (ones n))
    (act : Active h (fun j => M j p)) (e : dad M h p = some s)
    (f : IsPicked M h p r) (ne : (fun j => M j p) ≠ ones n) (i) :
    ¬ColLT (fun j => blockStream M h p s r j i) (ones n) := by
  have m := (pickIn e f).1
  have rp := (m.candidate (g.canon _) e).1
  have l := Nat.mod_lt i (show 0 < p-r by omega)
  rcases Nat.eq_zero_or_pos (r+i%(p-r)) with z|z
  · obtain rfl : r = 0 := by omega
    have x : i%(p-0) = 0 := by omega
    have y := zeroDelta (g.canon _) e m
    rw [zeroAt] at y
    apply enlarge (firstRoot act y (src p rp (Nat.le_refl _)) ne)
    intro j
    rw [blockStream,actualColumn (g.canon _) e m,x,rootCopy]
    split
    next t =>
      rw [if_pos ⟨t,liveZero _ _⟩]
      simp only [delta,drop,Nat.sub_zero,Nat.zero_add,zeroAt]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    exact Nat.zero_le _
  apply enlarge (src _ z (by omega))
  intro j
  rw [blockStream,actualColumn (g.canon _) e m]
  exact Nat.le_add_right _ _

theorem outputFloor (b : Std B) (w : B.length = p+1) (a : Raised n B)
    (act : Active h (fun j => rows B j p)) (e : dad (rows B) h p = some s)
    (f : IsPicked (rows B) h p r) (ne : (fun j => rows B j p) ≠ ones n) (k) :
    Raised n (output (rows B) h p s r k) := by
  intro i x l
  simp only [output,List.length_append,colsSize] at l
  rw [output]
  rcases Nat.lt_or_ge i p with y|y
  · simp only [preRows (show i < (cols (rows B) 0 p).length by simpa),colsRead _ y]
    exact a i x (by omega)
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le y
  have t (j) := postRows (cols (rows B) 0 p)
    (cols (blockStream (rows B) h p s r) 0 (k*(p-r))) j u
  simp only [colsSize,colsRead _ (by omega : u < k*(p-r))] at t
  simp only [t]
  exact keepFloor (b.domain.1 p (by omega)) (starts b.domain.1)
    (fun i v z => a i v (by omega)) act e f ne u

#print axioms keepFloor
#print axioms outputFloor
end IHMS2.Floor
