import IHMS2Bounds.ForestFactor
namespace IHMS2.Forest
open Columns Copies Spine Certificate Routes
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

/-- Restrict the possible predecessors to the standard domain. -/
def earlier (A B : Matrix) : Prop := Std A ∧ MatLT A B

theorem minStd {P : Matrix → Prop} (sub : ∀ A, P A → Std A) (e : ∃ A, P A) :
    ∃ A, P A ∧ ∀ B, P B → ¬MatLT B A := by
  let Q x := ∃ A, x = some A ∧ P A
  have q : ∀ x, Q x → Public.Standard x := by
    rintro _ ⟨A,rfl,p⟩;exact sub A p
  obtain ⟨_,⟨A,rfl,p⟩,l⟩ := Public.leastStandard Q q ⟨_,_,rfl,e.choose_spec⟩
  refine ⟨A,p,?_⟩
  intro B b
  rcases l _ ⟨B,rfl,b⟩ with u|u
  · rw [Option.some.inj u];exact matIrrefl
  exact matAsym u

theorem orderWF : WellFounded earlier := by
  constructor;intro A
  apply Acc.intro
  intro B v
  apply Classical.byContradiction;intro n
  obtain ⟨X,⟨_,bad⟩,l⟩ := minStd (P:=fun Y => Std Y ∧ ¬Acc earlier Y)
    (fun _ t => t.1) ⟨B,v.1,n⟩
  exact bad (Acc.intro _ (fun Y h => Classical.byContradiction
    (fun a => l Y ⟨h.1,a⟩ h.2)))

noncomputable def chooseLeast (P : Matrix → Prop) : Matrix := by
  classical
  exact if h : ∃ A, P A ∧ ∀ B, P B → ¬MatLT B A then h.choose else []

theorem chosenLeast {P : Matrix → Prop} (sub : ∀ A, P A → Std A) (e : ∃ A, P A) :
    P (chooseLeast P) ∧ ∀ B, P B → ¬MatLT B (chooseLeast P) := by
  classical
  have w := minStd sub e
  rw [chooseLeast,dif_pos w]
  exact w.choose_spec

noncomputable def enumerate : Matrix → Matrix :=
  orderWF.fix (C:=fun _ => Matrix) (fun A f =>
    chooseLeast (fun T => Tree T ∧ ∀ B, ∀ h : earlier B A, MatLT (f B h) T))

def NextTree (A T : Matrix) : Prop := Tree T ∧ ∀ B, earlier B A → MatLT (enumerate B) T

def roof (A : Matrix) : Matrix := Numbered.stamp 0 (A ++ [zero])

theorem roofUp (l : MatLT A B) : MatLT (roof A) (roof B) :=
  Numbered.increasing (nextIncreasing l) _

theorem enumSpec (a : Std A) :
    NextTree A (enumerate A) ∧ (∀ T, NextTree A T → ¬MatLT T (enumerate A)) ∧
    ¬ MatLT (roof A) (enumerate A) := by
  induction A using orderWF.induction with
  | h A ih =>
    have r : NextTree A (roof A) := by
      refine ⟨numberedAll a,?_⟩
      intro B b
      have z := (ih B b b.1).2.2
      rcases (matTri _ _).resolve_left z with e|l
      · rw [← e];exact roofUp b.2
      exact matTrans l (roofUp b.2)
    have eq : enumerate A = chooseLeast (NextTree A) := by
      conv => lhs;rw [enumerate,WellFounded.fix_eq]
      rfl
    have spec := chosenLeast (P:=NextTree A) (fun _ t => t.1.std) ⟨_,r⟩
    rw [← eq] at spec
    exact ⟨spec.1,spec.2,spec.2 _ r⟩

theorem enumTree (a : Std A) : Tree (enumerate A) := (enumSpec a).1.1

theorem enumUp (a : Std A) (b : Std B) (l : MatLT A B) :
    MatLT (enumerate A) (enumerate B) := (enumSpec b).1.2 _ ⟨a,l⟩

theorem enumAbove (a : Std A) : ¬ MatLT (enumerate A) A := by
  induction A using orderWF.induction with
  | h A ih =>
    intro l
    have g := (enumTree a).std
    exact ih _ ⟨g,l⟩ g (enumUp g a l)

theorem enumOnto (b : Tree B) : ∃ A, Std A ∧ enumerate A = B := by
  obtain ⟨A,⟨a,h⟩,v⟩ := minStd (P:=fun X => Std X ∧ ¬ MatLT (enumerate X) B)
    (fun _ m => m.1) ⟨B,b.std,enumAbove b.std⟩
  have z : NextTree A B := ⟨b,fun C c =>
    Classical.byContradiction (fun l => v C ⟨c.1,l⟩ c.2)⟩
  exact ⟨A,a,((matTri _ _).resolve_left h).resolve_right ((enumSpec a).2.1 _ z)⟩

#print axioms orderWF
#print axioms enumSpec
#print axioms enumAbove
#print axioms enumOnto
end IHMS2.Forest
