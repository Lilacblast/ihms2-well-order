import IHMS2Bounds.OrderLimit
import IHMS2Bounds.SharpBarriers
namespace IHMS2.Public
open Columns Copies Certificate
variable {M : Rows} {L R T S : Matrix} {p n k i j b s r d t x y h u w m : Nat}
variable {A B C D X Y Z : Option Matrix}

def zeros (w : Nat) : Matrix := cols (fun _ _ => 0) 0 w

theorem singlePeak : spike 1 = [zero,ones 1] := by
  have t : SameUntil (peak 1) (topRows 1) 2 := by
    intro i l j
    rcases Nat.eq_zero_or_pos i with e|e
    · subst i;exact peakBefore Nat.zero_lt_one _
    have : i = 1 := by omega
    subst i
    rw [topSecond];simp [peak,Nat.lt_one_iff]
  exact (equalLen t).trans (rowsCols [zero,ones 1])

theorem allZeroOutput (k : Nat) : FS (some (spike 1)) k (some (zeros (k+1))) := by
  have a : Active 0 (fun j => peak 1 j 1) :=
    ⟨by simp [peak],fun j b => by simp [peak,Nat.ne_of_gt b]⟩
  have g := peakMountain Nat.zero_lt_one
  have d := peakDad Nat.zero_lt_one
  obtain ⟨r,m⟩ := pickExists (g.canon _) a.1
  have := ((pickIn d m).1.candidate (g.canon _) d).1
  have eq : r = 0 := by omega
  subst r
  have step := FS.expand (spikeLength 1)
    ((Next.copy _ _ _ a d m (k:=k)).transfer g (colsPrefix _ _))
  let Z : Rows := fun _ _ => 0
  have u : SameUntil (peak 1) Z 1 := fun _ b j => peakBefore b j
  have e : blockStream (peak 1) 0 1 (1-1) 0 = Z := by
    funext j x;exact copyPeak Nat.zero_lt_one m j x
  have z : zeros (k+1) = cols Z 0 1 ++ cols Z 0 k := by
    unfold zeros;rw [Nat.add_comm,colsAdd];rfl
  rw [output,e,equalLen u,show 1-0 = 1 from rfl,Nat.mul_one,← z] at step
  exact step

theorem finiteSharp (n : Nat) :
    Standard (some (spike 1)) ∧ LimitAt (some (spike 1)) ∧
    Standard (some (zeros (n+1))) ∧ (zeros (n+1)).length = n+1 ∧
    Below 1 (zeros (n+1)) ∧ MatLT (zeros (n+1)) (spike 1) ∧
    ∀ k B, FS (some (spike 1)) k B → (Earlier (some (zeros (n+1))) B ↔ n+1 ≤ k) := by
  have a : Standard (some (spike 1)) := by rw [singlePeak];exact .move .limit (.limit 0)
  have v : LimitAt (some (spike 1)) := by
    rw [singlePeak];exact ⟨1,rfl,0,Nat.zero_lt_one⟩
  have b := allZeroOutput n
  refine ⟨a,v,.move a b,colsSize _ _ _,?_,b.descends a v.nonzero,?_⟩
  · exact Engine.colsBelow (w:=n+1) (fun _ _ _ _ => rfl) (by omega)
  intro k B f
  rw [b.strictIff a f]
  exact ⟨fun t => t.2,fun t => ⟨v,t⟩⟩

theorem topSharp (n : Nat) :
    Standard (some [zero,ones (n+1)]) ∧ Below (n+1) [zero,ones (n+1)] ∧
    ∀ k B, FS none k B → (Earlier (some [zero,ones (n+1)]) B ↔ n+1 ≤ k) := by
  refine ⟨.move .limit (.limit _),?_,?_⟩
  · intro c h j l
    simp at h
    rcases h with rfl|rfl
    · rfl
    simp [ones,Nat.not_lt_of_ge l]
  intro k B f
  rw [(FS.limit n).strictIff .limit f]
  exact ⟨fun t => t.2,fun t => ⟨trivial,t⟩⟩

#print axioms allZeroOutput
#print axioms finiteSharp
#print axioms topSharp
end IHMS2.Public
