import IHMS2.EngineRoots

namespace IHMS2.Engine
open Columns Copies Spine
variable {M N : Rows} {L R : Matrix} {p n k i j b s r d t x y h u w m : Nat}

def affected (M : Rows) (h p s r j x : Nat) :=
  (tmp M h p s).any fun z => decide (r ≤ z) && ancestor M z x j

theorem affectedIff :
    affected M h p s r j x = true ↔ Extrinsic M h p s r j x := by
  simp only [affected,List.any_eq_true,tmpMem,Bool.and_eq_true,decide_eq_true_eq,
    ancestorIff,Extrinsic]

theorem exactDelta (c : Canonical M h p) (e : dad M h p = some s)
    (m : Tmp M h p s r) :
    (∀ j, j < h → M j r + programDelta M h p r j = M j p) ∧
    M h r + 1 = M h p ∧ (∀ j, h ≤ j → programDelta M h p r j = 0) := by
  have top := zeroDelta c e m
  refine ⟨?_,top.symm,?_⟩
  · intro j l
    have u := insideRank (priorRows m.2 l) (memLast M j p) (m.candidate c e).1
    rw [programDelta,if_pos l,Nat.add_sub_of_le (Nat.le_of_lt u)]
  intro j l
  unfold programDelta
  split
  · omega
  split
  · subst j;omega
  rfl

def bx (M : Rows) (h p s r k : Nat) : Rows := fun j i =>
  M j (r+i) + k * programDelta M h p r j * (affected M h p s r j (r+i)).toNat

theorem bxEq (M : Rows) (h p s r k : Nat) : bx M h p s r k = getBx M h p s r k := by
  funext j i
  by_cases c : affected M h p s r j (r+i) = true
  · simp [bx,getBx,c,affectedIff.mp c]
  have t := mt affectedIff.mpr c
  simp [bx,getBx,t,Bool.eq_false_iff.mpr c]

theorem bxFits (a : Fits M (p+1) n) (l : h < n) (bound : r ≤ p) (s k) :
    Fits (bx M h p s r k) (p-r+1) n := by
  intro x u j v
  simp [bx,programDelta,a (r+x) (by omega) j v,show ¬j<h by omega,show j ≠ h by omega]

def getB (M : Rows) (h p s r k : Nat) := cols (bx M h p s r k) 0 (p-r)

theorem getBZero (l : r ≤ p) (M : Rows) (h s) :
    cols M 0 r ++ getB M h p s r 0 = cols M 0 p := by
  have t := colsAdd M 0 r (p-r)
  rw [Nat.add_sub_of_le l,Nat.zero_add] at t
  rw [t]
  simp [getB,cols,bx]

def trialAt (M : Rows) (h p s r : Nat) :=
  cols M 0 r ++ getB M h p s r 0 ++ getB M h p s r 1 ++
    [fun j => bx M h p s r 1 j (p-r)]

theorem trialData (l : r ≤ p) (M : Rows) (h s) :
    trialAt M h p s r = cols M 0 p ++ cols (bx M h p s r 1) 0 (p-r+1) := by
  rw [trialAt,getBZero l,List.append_assoc,colsEnd];rfl

theorem trialAtEq (c : Canonical M h p) (e : dad M h p = some s)
    (m : Tmp M h p s r) : trialAt M h p s r = trial M h p r := by
  rw [trialData (pathLimit m.2),bxEq,actualTrial c e m]

theorem belowJoin (a : Below n L) (b : Below n R) : Below n (L ++ R) :=
  fun z m => (List.mem_append.mp m).elim (a z) (b z)

theorem trialBelow (a : Fits M (p+1) n) (l : h < n) (bound : r ≤ p) (s) :
    Below n (trialAt M h p s r) := by
  rw [trialData bound]
  exact belowJoin (colsBelow a (by omega)) (colsBelow (bxFits a l bound s 1) (by omega))

def trialFlat (M : Rows) (n h p s r : Nat) :=
  List.replicate (n+1) 0 ++ block n (trialAt M h p s r)

def smaller (M : Rows) (n h p s r : Nat) :=
  vLT (trialFlat M n h p s r) (trialFlat M n h p s s)

theorem smallerIff (a : Fits M (p+1) n) (l : h < n) (c : Canonical M h p)
    (e : dad M h p = some s) (m : Tmp M h p s r) :
    smaller M n h p s r = true ↔ small M h p s r := by
  have f := (ordinaryRoot e).1
  rw [smaller,trialFlat,trialFlat,rawSign (trialBelow a l (pathLimit m.2) s)
    (trialBelow a l (pathLimit f.2) s),trialAtEq c e m,trialAtEq c e f,small]

#print axioms exactDelta
#print axioms bxEq
#print axioms trialAtEq
#print axioms smallerIff
end IHMS2.Engine
