import IHMS2Bounds.BM4Rows

namespace IHMS2.LocalRank
open Columns Copies Certificate Forest BM4Bridge Bashicu

variable {X : Type} {D : X → X → Prop} {m : Nat}

/-- A chart is allowed to give the same matrix many states.  To make
    progress towards a smaller term it suffices to hit any term in the
    half-open interval, with a lower state. -/
structure Chart (m : Nat) (D : X → X → Prop) where
  fits : Matrix → X → Prop
  initial : ∃ a, fits (start m) a
  progress : ∀ {A B a}, Std A → fits A a → Std B → MatLT B A →
    ∃ C c, Std C ∧ fits C c ∧ MatLT C A ∧ ¬MatLT C B ∧ D c a

/-- A sufficient special case using actual strict steps. -/
def ofSteps (fits : Matrix → X → Prop) (initial : ∃ a, fits (start m) a)
    (step : ∀ {A B a}, Std A → fits A a → Routes.Move A B → ∃ b, fits B b ∧ D b a) :
    Chart m D where
  fits := fits
  initial := initial
  progress := by
    intro A B a s ok t l
    have ne : A ≠ [] := by intro eq; subst A; cases l
    obtain ⟨k,C,e,hit⟩ := cofinal s t l
    cases C with
    | none => cases e
    | some C =>
      have move : Routes.Move A C := ⟨ne,k,e⟩
      obtain ⟨c,good,down⟩ := step s ok move
      exact ⟨C,c,.move s e,good,move.strict s.domain.1,hit,down⟩

variable {A B : Matrix} {a : X}

/-- The intermediate matrix is minimized in the original IHMS2 order.
    No infinite path through states has to be chosen. -/
theorem Chart.descend (p : Chart m D) (s : Std A) (f : p.fits A a)
    (t : Std B) (lt : MatLT B A) :
    ∃ b, p.fits B b ∧ Relation.TransGen D b a := by
  let P C := Std C ∧ ¬ MatLT C B ∧ ∃ c, p.fits C c ∧ Relation.TransGen D c a
  obtain ⟨C,c,u,v,_,hit,d⟩ := p.progress s f t lt
  obtain ⟨L,⟨g,z,y,r,e⟩,least⟩ := minStd (P:=P) (fun _ h => h.1)
    ⟨C,u,hit,c,v,.single d⟩
  rcases matTri L B with h|eq|h
  · exact False.elim (z h)
  · exact ⟨y,eq ▸ r,e⟩
  obtain ⟨K,k,j,q,l,w,d'⟩ := p.progress g r t h
  exact False.elim (least K ⟨j,w,k,q,Relation.TransGen.trans (.single d') e⟩ l)

theorem Chart.embeds (p : Chart m D) (val : X → Item)
    (lower : ∀ {x y}, D x y → Earlier (val x) (val y)) :
    Embeds (Box Std m) (Term short) := by
  let P (A C : Matrix) := ∃ a, p.fits A a ∧ C = code (val a)
  have sub {A C} (v : P A C) : Term short C := by
    obtain ⟨a,_,rfl⟩ := v
    exact fromBM4 (val a).property
  have chosen (A) : ∃ C, Box Std m A → P A C ∧ ∀ T, P A T → ¬ MatLT T C := by
    by_cases h : Box Std m A
    · obtain ⟨s,f⟩ := p.initial
      obtain ⟨a,g,_⟩ := p.descend (apexB m).sound.1 f h.1 ((Crown.rowSegment h.1 m).mp h.2)
      obtain ⟨C,v,minimal⟩ := minStd (P:=P A) (fun _ b => (sub b).sound.1) ⟨_,a,g,rfl⟩
      exact ⟨C,fun _ => ⟨v,minimal⟩⟩
    exact ⟨[],fun q => False.elim (h q)⟩
  obtain ⟨g,sel⟩ := Classical.axiomOfChoice chosen
  refine ⟨g,fun A h => sub (sel A h).1,?_⟩
  intro B A t s l
  obtain ⟨a,fa,ea⟩ := (sel A s).1
  obtain ⟨b,fb,path⟩ := p.descend s.1 fa t.1 l
  have down : Earlier (val b) (val a) := by
    clear fa fb ea
    induction path with
    | single d => exact lower d
    | tail _ d ih => exact Relation.TransGen.trans ih (lower d)
  rw [ea]
  have u := ltOfEarlier down
  rcases matTri (g B) (code (val b)) with v|v|v
  · exact matTrans v u
  · rwa [v]
  exact False.elim ((sel B t).2 _ ⟨b,fb,rfl⟩ v)

#print axioms Chart.embeds
end IHMS2.LocalRank
