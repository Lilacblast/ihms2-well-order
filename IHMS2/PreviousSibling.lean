import IHMS2.EngineParents

namespace IHMS2.Engine
open Columns Copies Spine
variable {M N : Rows} {L R : Matrix} {p n k i j b s r d t x y h u w m : Nat}

def seek (f : Nat → Option Nat) (p : Option Nat) : List Nat → Option Nat
  | [] => none
  | x::xs => if x < indexOf p then none else
      if f x = p then some x else seek f p xs

def sibling (M : Rows) (j x : Nat) :=
  seek (parent M j) (parent M j x) (ancestry M j x).tail

theorem seekFind {f : Nat → Option Nat} {xs : List Nat} {z : Option Nat}
    (bound : ∀ x, indexOf (f x) ≤ x)
    (desc : xs.Pairwise (· > ·)) : seek f z xs = xs.find? (fun y => decide (f y = z)) := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨b,a⟩ := List.pairwise_cons.mp desc
    rw [seek]
    split
    next l =>
      refine Eq.symm (List.find?_eq_none.mpr ?_)
      intro x m
      have u : x ≤ t := (List.mem_cons.mp m).elim Nat.le_of_eq (fun q => Nat.le_of_lt (b x q))
      simp only [decide_eq_true_eq]
      intro e
      have k := bound x
      rw [e] at k;omega
    rw [List.find?_cons]
    by_cases h : f t = z <;> simp [h,ih a]

theorem earlierSorted (M : Rows) (j x : Nat) :
    (past M j x).reverse.Pairwise (· > ·) := by
  rw [List.pairwise_reverse]
  have v := ordered M j x
  rw [pathEnd M j x,List.pairwise_append] at v
  exact v.1

theorem siblingFind (M : Rows) (j x : Nat) :
    sibling M j x = (past M j x).reverse.find? (fun y => decide (dad M j y = dad M j x)) := by
  rw [sibling,pastWalk,show parent M j = dad M j by funext z;exact parentEq _ _ _]
  exact seekFind (ptrBound M j) (earlierSorted _ _ _)

theorem siblingSpec (e : sibling M j x = some y) : ChainPair M j y x ∧ y < x := by
  rw [siblingFind] at e
  have mem := pastMem.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some e))
  have t := List.find?_some e
  exact ⟨⟨mem.1,of_decide_eq_true t⟩,mem.2⟩

theorem siblingLatest (a : ChainPair M j u x) (l : u < x) :
    ∃ y, sibling M j x = some y ∧ u ≤ y := by
  have m := List.mem_reverse.mpr (pastMem.mpr ⟨a.1,l⟩)
  rw [siblingFind]
  cases b : (past M j x).reverse.find? (fun y => decide (dad M j y = dad M j x)) with
  | none => exact False.elim (List.find?_eq_none.mp b _ m (decide_eq_true a.2))
  | some y =>
    refine ⟨y,rfl,?_⟩
    obtain ⟨_,left,right,t,bad⟩ := List.find?_eq_some_iff_append.mp b
    have q := earlierSorted M j x
    rw [t,List.mem_append] at m
    rw [t,List.pairwise_append,List.pairwise_cons] at q
    rcases m with z|z
    · have := bad u z
      simp [a.2] at this
    exact (List.mem_cons.mp z).elim Nat.le_of_eq (fun p => Nat.le_of_lt (q.2.1.1 _ p))

theorem allSiblings
    (law : ∀ y, y ≤ p → ∀ u, sibling M j y = some u → OrderedTail M j u y)
    (xp : x ≤ p) (a : ChainPair M j u x) : OrderedTail M j u x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases Nat.lt_or_eq_of_le (pathLimit a.1) with l|l
    · obtain ⟨y,e,t⟩ := siblingLatest a l
      obtain ⟨b,yx⟩ := siblingSpec e
      exact (ih y yx (by omega)
        ⟨comparable a.1 b.1 t,a.2.trans b.2.symm⟩).trans (law _ xp _ e)
    subst u;exact fun _ _ _ => Nat.le_refl _

#print axioms siblingSpec
#print axioms siblingLatest
#print axioms allSiblings
end IHMS2.Engine
