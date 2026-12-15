import IHMS2.EngineBlocks

namespace IHMS2.Engine
open Columns Copies Spine
variable {M N : Rows} {L R : Matrix} {p n k i j b s r d t x y h u w m : Nat}

variable {rs xs : List Nat}

theorem maximumRoot (ord : (s::xs).Pairwise (· > ·)) : (s::xs).max? = some s := by
  first
  | apply List.max?_eq_some_iff.mpr
  | apply (List.max?_eq_some_iff Nat.le_refl (by intros;omega) (fun _ _ _ => Nat.max_le)).mpr
  exact ⟨List.mem_cons_self,fun x m => (List.mem_cons.mp m).elim (fun e => Nat.le_of_eq e)
    (fun t => Nat.le_of_lt ((List.pairwise_cons.mp ord).1 x t))⟩

def cut (check : Nat → Bool) (rs : List Nat) := (rs.find? check).elim 0 Nat.succ

theorem cutEq {check : Nat → Bool} {test : Nat → Prop}
    (eq : ∀ r ∈ rs, check r = true ↔ test r) :
    cut check rs = excluded test rs := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    have f := eq _ List.mem_cons_self
    have b := ih (fun y m => eq _ (List.mem_cons_of_mem _ m))
    unfold cut at *
    rw [List.find?_cons,excluded]
    cases e : check x
    · rw [if_neg (mt f.mpr (by simp [e]))]
      exact b
    rw [if_pos (f.mp e)];rfl

def minimumRoot (rs : List Nat) (c : Nat) := (rs.filter (fun x => decide (c ≤ x))).min?

theorem minimumEq (ord : (s::xs).Pairwise (· > ·)) :
    minimumRoot (s::xs) (excluded (small M h p s) (s::xs)) = some (initial M h p s xs) := by
  obtain ⟨m,l,least⟩ := initialSpec (Y:=M) (h:=h) (p:=p) ord
  first
  | apply List.min?_eq_some_iff.mpr
  | apply (List.min?_eq_some_iff Nat.le_refl (by intros;omega) (fun _ _ _ => Nat.le_min)).mpr
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨⟨m,l⟩,fun _ v => least _ v.1 v.2⟩

def adjust (M : Rows) (n v : Nat) : List Nat → Nat
  | [] => v
  | x::xs => adjust M n (if pad n (fun j => M j v) == pad n (fun j => M j x)
                         then max v x else v) xs

theorem adjustEq (a : Fits M w n) (v : Nat) (l : v < w)
    (t : ∀ r ∈ rs, r < w) : adjust M n v rs = bias M v rs := by
  induction rs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    have k := t x List.mem_cons_self
    have e : (pad n (fun j => M j v) == pad n (fun j => M j x)) = true ↔
        SameColumn M v x := by
      rw [beq_iff_eq,padEq (a v l) (a x k)]
      exact ⟨fun f j => congrFun f j,fun f => funext f⟩
    rw [adjust,bias]
    by_cases b : SameColumn M v x
    · rw [if_pos (e.mpr b),if_pos b]
      exact ih _ (by omega) (fun y m => t y (List.mem_cons_of_mem _ m))
    rw [if_neg (mt e.mp b),if_neg b]
    exact ih _ l (fun y m => t y (List.mem_cons_of_mem _ m))

/-- The option uses none for JS column 0 and some x for JS column x+1. -/
def selectRoot (M : Rows) (n h p s : Nat) (rs : List Nat) : Option Nat := do
  let top ← rs.max?
  let beyond := cut (fun r => vLT (trialFlat M n h p s r) (trialFlat M n h p s top)) rs
  let v ← (minimumRoot rs beyond).or (if beyond > 0 then some beyond.pred else rs.head?)
  return adjust M n v rs

theorem selectEq (a : Fits M (p+1) n) (l : h < n) (c : Canonical M h p)
    (e : dad M h p = some s) (b : physical M h p s = s::xs) :
    selectRoot M n h p s (s::xs) = some (selected M h p s xs) := by
  have ord := physicalOrdered M h p s
  rw [b] at ord
  have inc : ∀ r ∈ s::xs, Tmp M h p s r := fun _ m => (physicalMem.mp (b.symm ▸ m)).1
  have ce := cutEq (rs:=s::xs) (check:=smaller M n h p s) (test:=small M h p s)
    (fun r m => smallerIff a l c e (inc r m))
  rw [selectRoot,maximumRoot ord]
  change (do
    let v ← (minimumRoot (s::xs) (cut (smaller M n h p s) (s::xs))).or _
    return adjust M n v (s::xs)) = _
  rw [ce,minimumEq ord]
  have t : ∀ r ∈ s::xs, r < p+1 := fun r m => Nat.lt_succ_of_le (pathLimit (inc r m).2)
  exact congrArg some (adjustEq a _ (t _ (initialSpec (Y:=M) (h:=h) (p:=p) ord).1) t)

theorem selectCorrect (a : Fits M (p+1) n) (g : Mountain M p) (l : h < n)
    (e : dad M h p = some s) :
    ∃ r, selectRoot M n h p s (roots M n h p s) = some r ∧ IsPicked M h p r := by
  obtain ⟨xs,b⟩ := physicalFirst (g.canon h) e
  rw [rootsEq a e,b]
  exact ⟨_,selectEq a l (g.canon h) e b,s,xs,e,b,rfl⟩

#print axioms maximumRoot
#print axioms minimumEq
#print axioms adjustEq
#print axioms selectCorrect
end IHMS2.Engine
