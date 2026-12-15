import IHMS2Bounds.NumberedPaths
namespace IHMS2.Numbered
open Columns Copies Spine Certificate
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m a : Nat}
@[simp] theorem liveBase (a M x) : Live (line a M) 0 x := by
  change 0 ∈ path (line a M) (0+1) x
  rw [linePath,path,List.mem_range];omega

@[simp] theorem liveUp (a M j x) : Live (line a M) (j+1) x ↔ Live M j x := by
  simp only [Live,linePath]

theorem trialLine (M h p r) (rp : r ≤ p) :
    trial (line 0 M) (h+1) p r = stamp 0 (trial M h p r) := by
  have t : rebase (drop (line 0 M) r) (p-r) (h+1) (drop (line 0 M) r) =
      line p (rebase (drop M r) (p-r) h (drop M r)) := by
    rw [dropLine]
    funext j x
    cases j with
    | zero => simp [rebase,delta,line];omega
    | succ j => simp [rebase,delta,line]
  rw [trial,t,trial,stampAppend,colsSize,Nat.zero_add]
  rw [show stamp 0 (cols M 0 p) = cols (line 0 M) 0 p from stampCols _ 0 0 _,
    show stamp p (cols _ 0 (p-r+1)) = _ from stampCols _ p 0 _]

theorem streamLine (g : Canonical M h p) (e : dad M h p = some s) (u : Tmp M h p s r) :
    blockStream (line 0 M) (h+1) p s r = line p (blockStream M h p s r) := by
  have c := (canonEq _ _ _).mpr g
  have d : dad (line 0 M) (h+1) p = some s := by rw [lineDad,e]
  have v := (lineTmp 0 _ _ _ _ _).mpr u
  have rp := (u.candidate g e).1
  funext j i
  cases j with
  | zero =>
    rw [blockStream,actualColumn c d v,dropLine]
    simp only [Nat.zero_add,liveBase,Nat.zero_lt_succ,and_self,if_true,delta,line,
      Nat.add_zero,Nat.add_sub_cancel_left,Nat.succ_mul]
    have a := Nat.div_add_mod i (p-r)
    rw [Nat.mul_comm (p-r)] at a;omega
  | succ j =>
    rw [blockStream,actualColumn c d v,dropLine]
    change _ = getBx M h p s r _ _ _
    rw [actualColumn g e u];simp [delta,line]

theorem outputLine (g : Canonical M h p) (e : dad M h p = some s)
    (u : Tmp M h p s r) (k) :
    output (line 0 M) (h+1) p s r k = stamp 0 (output M h p s r k) := by
  rw [output,streamLine g e u,output,stampAppend,colsSize,Nat.zero_add]
  exact congr (congrArg List.append (stampCols M 0 0 p).symm) (stampCols _ p 0 _).symm

theorem excludeEq {f t : Nat → Prop} {xs : List Nat}
    (e : ∀ x ∈ xs, f x ↔ t x) : excluded f xs = excluded t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [excluded,excluded]
    by_cases q : f x
    · rw [if_pos q,if_pos ((e x List.mem_cons_self).mp q)]
    rw [if_neg q,if_neg (fun t => q ((e x List.mem_cons_self).mpr t))]
    exact ih (fun y m => e y (List.mem_cons_of_mem _ m))

#print axioms trialLine
#print axioms streamLine
#print axioms outputLine
end IHMS2.Numbered
