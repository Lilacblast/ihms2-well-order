import IHMS2Bounds.BashicuSeparation
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

abbrev virtual (M : Rows) (h p s : Nat) := splice M h p s M

theorem identity (M : Rows) (h p) : Unchanged M M h p :=
  ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem represented (M : Rows) (h p r : Nat) :
    trial M h p r = cols (virtual M h p r) 0 (p+(p-r)+1) := by
  rw [Nat.add_assoc,prefixData,virtual,spliceDrop,equalLen (splicePre M M h p r)]
  rfl

theorem trialEnd (g : Mountain M p) (e : dad M h p = some s) (t : Tmp M h p s r) :
    trial M h p r = output M h p s r 1 ++ [fun j => getBx M h p s r 1 j (p-r)] := by
  have b := Engine.blockAt M h p s r 0
  rw [Nat.zero_mul] at b
  rw [← Engine.trialAtEq (g.canon _) e t,Engine.trialAt,Engine.getBZero (pathLimit t.2),
    output,Nat.one_mul,b,Engine.bxEq]

theorem virtPrefix (g : Mountain M p) (e : dad M h p = some s) (t : InR M h p s r) :
    SameUntil (virtual M h p r) (roll M h p r) (p+(p-r)) := by
  have b := trialEnd g e t.1
  rw [represented,colsEnd,isOutput g e t,Nat.one_mul] at b
  intro i l j
  have m := congrArg (fun D => rows D j i) b
  try dsimp only at m
  rw [preRows (by simpa using l),preRows (by simpa using l),colsRead _ l,colsRead _ l] at m
  exact m

theorem virtValid (g : Mountain M p) (e : dad M h p = some s) (m : InR M h p s r) :
    Mountain (virtual M h p r) (p+(p-r)) :=
  spliceValid g e m (identity M h p) g

theorem virtActive (g : Mountain M p) (e : dad M h p = some s)
    (a : Active h (fun j => M j p)) :
    Active h (fun j => virtual M h p s j (p+(p-s))) ∧
    dad (virtual M h p s) h (p+(p-s)) = some p := by
  have o := joinInsert g e (ordinaryRoot e) (identity M h p)
  have l := (dadPath e).2
  refine ⟨?_,?_⟩
  · have eq : ∀ j, h ≤ j → virtual M h p s j (p+(p-s)) = M j p :=
      fun _ b => o.top (Nat.le_of_lt l) b
    exact ⟨by simp only [eq h (Nat.le_refl _)];exact a.1,fun j b =>
      (eq j (Nat.le_of_lt b)).trans (a.2 j b)⟩
  rw [virtual,o.father l,e]
  simp [jump,Nat.add_sub_of_le (Nat.le_of_lt l)]

theorem virtualLegal (g : Mountain M p) (e : dad M h p = some s)
    (a : Engine.Fits M (p+1) n) (l : h < n) :
    Routes.Valid n (trial M h p s) := by
  refine ⟨?_,?_⟩
  · rw [represented]
    exact legalCols (fun _ b => (virtValid g e (ordinaryRoot e)).shorter (Nat.le_of_lt_succ b))
  rw [← Engine.trialAtEq (g.canon _) e (ordinaryRoot e).1]
  exact Engine.trialBelow a l (Nat.le_of_lt (dadPath e).2) _

#print axioms trialEnd
#print axioms virtPrefix
#print axioms virtActive
#print axioms virtualLegal
end IHMS2.Bashicu
