import IHMS2Bounds.BashicuDecision
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

open Engine

def exampleWord : Data := [[0],[1,1],[2],[3],[4,1]]
def gapWord := Engine.read exampleWord

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem gapStd : Std gapWord := by
  exact (acceptIff (a:=exampleWord)).mp (by decide +kernel)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem gapFailure : ordinaryCheck exampleWord = false := by decide +kernel

theorem notGenerated (f : Nat → Nat → Nat) : ¬Term f gapWord := by
  intro t
  have a := t.sound
  have b := (intrinsic shortCofinal).mpr ⟨a.1.domain.1,stdBounded a.1,a.2⟩
  have e := (accepted exampleWord shortCofinal).mpr (algorithm.mpr b)
  rw [gapFailure] at e; contradiction

theorem proper (f : Nat → Nat → Nat) :
    (∀ A, FromTable f A → Std A) ∧ ∃ A, Std A ∧ ¬FromTable f A :=
  ⟨fun _ => standardEmbedding,gapWord,gapStd,fun b => notGenerated _ (algorithm.mp b)⟩

theorem strictlyMore (c : Cofinal f) :
    (∀ A, FromTable f A ↔ Legal A ∧ Bounded A ∧ Checks A) ∧
    (∀ A, FromTable f A → Std A) ∧ ∃ A, Std A ∧ ¬FromTable f A :=
  ⟨fun _ => algorithm.trans (intrinsic c),proper f⟩

#print axioms gapStd
#print axioms gapFailure
#print axioms notGenerated
#print axioms strictlyMore
end IHMS2.Bashicu
