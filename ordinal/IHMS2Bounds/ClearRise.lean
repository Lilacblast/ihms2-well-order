import IHMS2Bounds.OffsetStandard
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

def clip (n : Nat) (v : Col) : Col := fun j => if j < n then v j else 0

theorem eraseCrest (a : Std (peak V n v)) : Std (V ++ [clip n v]) := by
  let M := rows (peak V n v)
  have q : Mountain M V.length := a.domain.1 V.length (by simp)
  have z : M n V.length = 1 := by simp [M,atPeak,crest,ones]
  have act := peakActive V n v
  obtain ⟨r,f⟩ := pickExists (q.canon n) act.1
  obtain ⟨s,u,e,b,w⟩ := f
  have g : IsPicked M n V.length r := ⟨_,_,e,b,w⟩
  have t := (pickIn e g).1
  have l := (t.candidate (q.canon n) e).1
  have eq : M n V.length = M n r + 1 := zeroDelta (q.canon n) e t
  have zer : M n r = 0 := by omega
  have h : rootCopy n (fun j => M j V.length) (fun j => M j r) = clip n v := by
    funext j
    by_cases low : j < n
    · simp [rootCopy,clip,low,M,atPeak,crest]
    rw [rootCopy,clip,if_neg low,if_neg low]
    exact clearUp (q.shorter (Nat.le_of_lt l)) zer (Nat.le_of_not_gt low)
  obtain ⟨tail,sum⟩ := outputFirst q e g (k:=1) (by decide)
  have out : Std (output M n V.length s r 1) := .move a (.expand (peakLen _ _ _)
    (.copy _ _ _ act e g))
  apply takeStd out
  refine ⟨tail,?_⟩
  rw [sum,h,show cols M 0 V.length = V from rowsPre V _]
  simp

theorem clearRise (a : Std (V ++ [clip n v])) (l : m ≤ n)
    (band : ∀ j, m ≤ j → j < n → v j = 1) : Std (V ++ [clip m v]) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact a
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le l with rfl|w
    · exact a
    have low : m ≤ n := by omega
    have e : clip (n+1) v = crest n v := by
      funext j
      rcases Nat.lt_trichotomy j n with b|rfl|b
      · simp [clip,crest,b,show j<n+1 by omega]
      · simp [clip,crest,ones,band _ low (Nat.lt_succ_self _)]
      simp [clip,crest,ones,show ¬ j<n+1 by omega,show ¬j<n by omega]
    rw [e] at a
    exact ih (eraseCrest a) low (fun j u b => band j u (by omega))

#print axioms eraseCrest
#print axioms clearRise
end IHMS2.Arc
