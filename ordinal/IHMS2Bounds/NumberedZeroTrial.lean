import IHMS2Bounds.NumberedChoice
namespace IHMS2.Numbered
open Columns Copies Spine Certificate
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m a : Nat}
theorem zeroTrial (g : Canonical M 0 p) (e : dad M 0 p = some s) (u : Tmp M 0 p s r) :
    trial M 0 p r = output M 0 p s r 1 ++ [fun j => M j p] := by
  have rp := (u.candidate g e).1
  have t : rebase (drop M r) (p-r) 0 (drop M r) = drop M r :=
    by funext j x;simp [rebase]
  have b : SameUntil (blockStream M 0 p s r) (drop M r) (p-r) := by
    intro i l j
    rw [blockStream,actualColumn g e u,Nat.mod_eq_of_lt l];simp
  rw [trial,t,output,Nat.one_mul,colsEnd,equalLen b,List.append_assoc]
  simp only [drop,Nat.add_sub_of_le (Nat.le_of_lt rp)]

theorem zeroLess (g : Canonical M 0 p) (e : dad M 0 p = some s) (k) :
    MatLT (output M 0 p s s k) (trial M 0 p s) := by
  have u := (ordinaryRoot e).1
  have sp := (dadPath e).2
  have v := zeroDelta g e u
  rw [zeroTrial g e u]
  cases k with
  | zero =>
    obtain ⟨D,t⟩ := Public.outputExtend (Nat.zero_le 1) M 0 p s s
    apply Routes.prefixLess (A:=output M 0 p s s 0) (B:=output M 0 p s s 1) ⟨D,t.symm⟩
    simpa using (samePre (output M 0 p s s 1) (M:=[]) (N:=[fun j => M j p])).mpr .shorter
  | succ k =>
    have t : (k+1)*(p-s) = (p-s)+k*(p-s) := by rw [Nat.succ_mul,Nat.add_comm]
    rw [output,output,t,Nat.one_mul,colsAdd,← List.append_assoc,samePre]
    cases h : k*(p-s) with
    | zero => exact .shorter
    | succ x =>
      rw [stepCols,Nat.zero_add]
      refine .first ⟨0,fun _ a => by omega,?_⟩
      simp only [blockStream,actualColumn g e u,Nat.mod_self,drop,Nat.add_zero,
        Nat.lt_irrefl,false_and,if_false]
      omega

theorem earlierBeats (g : Canonical M 0 p) (e : dad M 0 p = some s)
    (u : Tmp M 0 p s r) (l : r < s) (b : ¬ MatLT (trial M 0 p r) (trial M 0 p s)) (k) :
    MatLT (output M 0 p s s k) (output M 0 p s r 1) := by
  have sp := (dadPath e).2
  have m : ¬ MatLT (output M 0 p s r 1) (trial M 0 p s) := by
    intro t;apply b;rw [zeroTrial g e u];apply Public.appendLess t
    simp only [trial,output,List.length_append,colsSize,Nat.one_mul];omega
  have v := zeroLess g e k
  rcases (matTri _ _).resolve_left m with h|h
  · rwa [h]
  exact matTrans v h

theorem dominates (g : Mountain M p) (f : Next M p k R) :
    ∃ j B, Next (line 0 M) p j B ∧ ¬ MatLT B (stamp 0 R) := by
  cases f with
  | pop z =>
    have t := (mountain _ _).mpr g
    obtain ⟨S,v⟩ := Next.exists (n:=1) t (by
      rintro (_|j) u
      · omega
      exact z _) 0
    refine ⟨_,_,v,?_⟩
    rw [eraseLast v,← show stamp 0 (cols M 0 p) = _ from stampCols M 0 0 p]
    exact matIrrefl
  | copy h s r a d m =>
    have act : Active (h+1) (fun j => line 0 M j p) := by
      refine ⟨a.1,?_⟩
      rintro (_|j) v
      · omega
      exact a.2 _ (by omega)
    have e := (lineDad 0 _ _ _).trans d
    by_cases b : 0 < h
    · refine ⟨k,_,.copy _ _ _ act e (highPick (g.canon _) b m),?_⟩
      rw [outputLine (g.canon _) d (pickIn d m).1];exact matIrrefl
    obtain rfl : h = 0 := by omega
    obtain rfl := zeroPick (g.canon _) d m
    obtain ⟨x,pick,u,l,w⟩ := zeroPossible (g.canon _) d
    rcases Nat.lt_or_eq_of_le l with v|v
    · refine ⟨1,_,.copy _ _ _ act e pick,?_⟩
      rw [outputLine (g.canon _) d u,sign]
      exact matAsym (earlierBeats (g.canon _) d u v w _)
    subst x
    refine ⟨k,_,.copy _ _ _ act e pick,?_⟩
    rw [outputLine (g.canon _) d u];exact matIrrefl

#print axioms zeroTrial
#print axioms zeroLess
#print axioms earlierBeats
#print axioms dominates
end IHMS2.Numbered
