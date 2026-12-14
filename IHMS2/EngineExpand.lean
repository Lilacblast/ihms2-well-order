import IHMS2.EngineSelection

namespace IHMS2.Engine
open Columns Copies Spine
variable {M N : Rows} {L R : Matrix} {p n k i j b s r d t x y h u w m : Nat}

def repeatBlocks (M : Rows) (h p s r k : Nat) :=
  (List.range k).flatMap fun i => getB M h p s r (i+1)

theorem blockAt (M : Rows) (h p s r k) :
    cols (blockStream M h p s r) (k*(p-r)) (p-r) = getB M h p s r (k+1) := by
  unfold getB cols
  apply List.map_congr_left
  intro i m
  have d : loc (p-r) (k*(p-r)+i) = (k,i) := locFlat (v:=(k,i)) (List.mem_range.mp m)
  have q : (k*(p-r)+i)/(p-r) = k := congrArg Prod.fst d
  have t : (k*(p-r)+i)%(p-r) = i := congrArg Prod.snd d
  funext j
  rw [blockStream,q,t,bxEq,Nat.zero_add]

theorem repeatEq (M : Rows) (h p s r k) :
    repeatBlocks M h p s r k = cols (blockStream M h p s r) 0 (k*(p-r)) := by
  induction k with
  | zero => simp [repeatBlocks,cols]
  | succ k ih =>
    rw [Nat.succ_mul,colsAdd,Nat.zero_add,blockAt,← ih]
    simp only [repeatBlocks,List.range_succ,List.flatMap_append,List.flatMap_singleton]

def connectBlocks (M : Rows) (h p s r k : Nat) :=
  cols M 0 r ++ getB M h p s r 0 ++ repeatBlocks M h p s r k

theorem connectEq (l : r ≤ p) (M : Rows) (h s k) :
    connectBlocks M h p s r k = output M h p s r k := by
  rw [connectBlocks,getBZero l,repeatEq,output]

theorem connectFits (a : Fits M (p+1) n) (l : h < n) (b : r ≤ p) (s k) :
    Below n (connectBlocks M h p s r k) := by
  rw [connectBlocks,getBZero b]
  apply belowJoin (colsBelow a (by omega))
  intro c m
  obtain ⟨i,_,t⟩ := List.mem_flatMap.mp m
  exact colsBelow (bxFits a l b s (i+1)) (x:=0) (t:=p-r) (by omega) c t

def expand (M : Rows) (n p k : Nat) : Matrix :=
  match pivot M n p with
  | none => cols M 0 p
  | some h =>
    match parent M h p with
    | none => cols M 0 (p+1)
    | some s =>
      match selectRoot M n h p s (roots M n h p s) with
      | none => cols M 0 (p+1)
      | some r => connectBlocks M h p s r k

theorem expandCorrect (a : Fits M (p+1) n) (g : Mountain M p) (k) :
    Next M p k (expand M n p k) ∧ Below n (expand M n p k) := by
  unfold expand
  cases e : pivot M n p with
  | none =>
    have z := (pivotNone a).mp e
    exact ⟨.pop (fun j => congrFun z j),colsBelow a (by omega)⟩
  | some h =>
    obtain ⟨l,act⟩ := pivotSome a e
    obtain ⟨s,d⟩ := posDad g act.1
    obtain ⟨r,b,pick⟩ := selectCorrect a g l d
    simp only [parentEq,d,b]
    have t := pathLimit (pickIn d pick).1.2
    refine ⟨?_,connectFits a l t s k⟩
    rw [connectEq t]
    exact .copy h s r act d pick

#print axioms blockAt
#print axioms repeatEq
#print axioms connectEq
#print axioms expandCorrect
end IHMS2.Engine
