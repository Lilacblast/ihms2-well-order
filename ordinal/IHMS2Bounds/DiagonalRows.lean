import IHMS2Bounds.CrownPrepare
namespace IHMS2.Crown
open Columns Copies Spine Certificate Routes Forest
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

def ladder (n : Nat) : Rows := fun j i => if j < n then i else 0
def diag (n k : Nat) : Matrix := cols (ladder n) 0 k

@[simp] theorem diagLen (n k) : (diag n k).length = k := colsSize _ _ _

theorem diagExpand (n k) : Public.FS (some [zero,ones (n+1)]) k (some (diag n (k+1))) := by
  let M := topRows (n+1)
  have g : Mountain M 1 := topMountain (n+1)
  have a : Active n (fun j => M j 1) := by
    exact ⟨by simp [M],fun j h => by simp [M,show ¬ j < n+1 by omega]⟩
  have d : dad M n 1 = some 0 := topDad (Nat.lt_succ_self n)
  obtain ⟨r,v⟩ := pickExists (g.canon n) a.1
  have := ((pickIn d v).1.candidate (g.canon n) d).1
  have r0 : r = 0 := by omega
  subst r
  have e : blockStream M n 1 0 0 = drop (ladder n) 1 := by
    funext j i
    simp [blockStream,M,Nat.mod_one,actualColumn (g.canon n) d (pickIn d v).1,delta,liveZero,drop,ladder]
    by_cases l : j < n
    · simp [l,Nat.lt_trans l (Nat.lt_succ_self n),Nat.add_comm]
    · simp [l]
  have eq : output M n 1 0 0 k = diag n (k+1) := by
    rw [output,e,Nat.sub_zero,Nat.mul_one,diag,Nat.add_comm k 1,prefixData]
    have t : SameUntil M (ladder n) 1 := by
      intro i l j
      obtain rfl : i = 0 := by omega
      simp [M,ladder]
    rw [equalLen t]
  rw [← eq]
  exact .expand (p:=1) rfl (.copy _ _ _ a d v)

theorem diagStd (n k) : Std (diag n k) := by
  cases k with
  | zero => exact .zero
  | succ k => exact .move (Public.topSharp n).1 (diagExpand n k)

theorem diagValid (n k) : Valid n (diag n k) := by
  refine ⟨(diagStd n k).domain.1,?_⟩
  intro x e j l
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
  simp [ladder,Nat.not_lt_of_ge l]

theorem diagMajor (g : Valid n A) : ¬MatLT (diag n A.length) A := by
  intro t
  rcases gap t with ⟨l,_⟩ | ⟨i,j,_,v,d⟩
  · simp [diagLen] at l
  have e := d.2.2
  rw [diag,colsRead _ v,ladder] at e
  split at e
  · exact Nat.not_lt_of_ge (positionBound g.mountain v j) e
  · rename_i h
    rw [atRow g.bound v (Nat.le_of_not_gt h)] at e
    omega

theorem diagWalk (a : Std L) (b : Below n L) : Reaches (diag n L.length) L :=
  (allAbove a (diagValid _ _)).mpr (diagMajor ⟨a.domain.1,b⟩)

theorem rise (n k) : diag n (k+1) = wrap n (diag n k) := by
  have e : (fun j => ladder n j 0) = zero := by funext j;simp [ladder,zero]
  rw [diag,stepCols,e,wrap,diag]
  congr 1
  have t : cols (ladder n) 1 k = cols (drop (ladder n) 1) 0 k := by simp [cols,drop]
  rw [Nat.zero_add,t]
  apply mappedCols
  intro i a j
  simp only [drop,ladder,ones]
  split <;> omega

#print axioms diagExpand
#print axioms diagMajor
#print axioms diagWalk
#print axioms rise
end IHMS2.Crown
