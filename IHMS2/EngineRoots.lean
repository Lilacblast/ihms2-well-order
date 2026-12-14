import IHMS2.TailFields

namespace IHMS2.Engine
open Columns Copies Spine
variable {M N : Rows} {L R : Matrix} {p n k i j b s r d t x y h u w m : Nat}

def pivot (M : Rows) (n p : Nat) :=
  (List.range n).reverse.find? (fun j => decide (0 < M j p))

theorem pivotNone (a : Fits M (p+1) n) :
    pivot M n p = none ↔ (fun j => M j p) = zero := by
  rw [pivot,List.find?_eq_none]
  constructor
  · intro e;funext j
    change M j p = 0
    rcases Nat.lt_or_ge j n with l|l
    · have b := e j (List.mem_reverse.mpr (List.mem_range.mpr l))
      simpa using b
    exact a p (by omega) j l
  intro e j _
  have z : M j p = 0 := congrFun e j
  simp [z]

theorem pivotSome (a : Fits M (p+1) n) (e : pivot M n p = some h) :
    h < n ∧ Active h (fun j => M j p) := by
  unfold pivot at e
  have l := List.mem_range.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some e))
  obtain ⟨pos,xs,ys,eq,neg⟩ := List.find?_eq_some_iff_append.mp e
  refine ⟨l,of_decide_eq_true pos,?_⟩
  intro j hi
  rcases Nat.lt_or_ge j n with u|u
  · have pw : (List.range n).reverse.Pairwise (· > ·) :=
      List.pairwise_reverse.mpr List.pairwise_lt_range
    have t := List.mem_reverse.mpr (List.mem_range.mpr u)
    rw [eq,List.mem_append,List.mem_cons] at t
    rw [eq,List.pairwise_append,List.pairwise_cons] at pw
    have f := t.resolve_right (fun b => b.elim (Nat.ne_of_gt hi)
      (fun m => Nat.lt_asymm hi (pw.2.1.1 j m)))
    simpa using neg j f
  exact a p (by omega) j u

def ancestor (M : Rows) (r x j : Nat) : Bool :=
  (walk (parent M j) (x+1) x).contains r

theorem ancestorIff : ancestor M r x j = true ↔ r ∈ path M (j+1) x := by
  rw [ancestor,List.contains_iff_mem,anEq]

def potential (M : Rows) (h p s r : Nat) : Bool :=
  (parent M h r == parent M h s) && (h == 0 || ancestor M r p (h-1))

theorem potentialIff (l : r < p+1) :
    potential M h p s r = true ↔ Tmp M h p s r := by
  cases h with
  | zero => simp [potential,Tmp,parentEq,path,l]
  | succ h => simp [potential,Tmp,parentEq,ancestorIff]

def tmp (M : Rows) (h p s : Nat) :=
  ((List.range (p+1)).filter (potential M h p s)).reverse

theorem tmpMem : r ∈ tmp M h p s ↔ Tmp M h p s r := by
  rw [tmp,List.mem_reverse,List.mem_filter,List.mem_range]
  constructor
  · exact fun t => (potentialIff t.1).mp t.2
  intro t
  have l := Nat.lt_succ_of_le (pathLimit t.2)
  exact ⟨l,(potentialIff l).mpr t⟩

def roots (M : Rows) (n h p s : Nat) :=
  (tmp M h p s).filter fun r => slice M n h r == slice M n h s

theorem rootsEq (a : Fits M (p+1) n) (e : dad M h p = some s) :
    roots M n h p s = physical M h p s := by
  classical
  have eq : tmp M h p s =
      ((List.range (p+1)).filter fun r => decide (Tmp M h p s r)).reverse := by
    unfold tmp
    apply congrArg List.reverse
    apply List.filter_congr
    intro r m
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,potentialIff (List.mem_range.mp m)]
  rw [roots,physical,← eq]
  apply List.filter_congr
  intro r m
  have t := pathLimit (tmpMem.mp m).2
  have := (dadPath e).2
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq,sliceEq a (by omega) (by omega)]

theorem rootsStart (a : Fits M (p+1) n) (g : Mountain M p)
    (e : pivot M n p = some h) :
    ∃ s xs, parent M h p = some s ∧ roots M n h p s = s::xs ∧ ∀ r ∈ xs, r < s := by
  obtain ⟨s,d⟩ := posDad g (pivotSome a e).2.1
  obtain ⟨xs,x⟩ := physicalFirst (g.canon h) d
  have ord := physicalOrdered M h p s
  rw [x] at ord
  rw [parentEq]
  exact ⟨s,xs,d,(rootsEq a d).trans x,(List.pairwise_cons.mp ord).1⟩

#print axioms pivotNone
#print axioms pivotSome
#print axioms tmpMem
#print axioms rootsEq
#print axioms rootsStart
end IHMS2.Engine
