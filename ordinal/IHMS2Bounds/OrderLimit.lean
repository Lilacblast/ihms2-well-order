import IHMS2Bounds.UniformCrossing
namespace IHMS2.Public
open Columns Copies Certificate
variable {M : Rows} {L R T S : Matrix} {p n k i j b s r d t x y h u w m : Nat}
variable {A B C D X Y Z : Option Matrix}

/-- Order-theoretic definition on generated terms, independent of the expansion rules. -/
def OrderLimit (A : Option Matrix) : Prop :=
  (∃ B, Standard B ∧ Earlier B A) ∧
    ∀ B, Standard B → Earlier B A → ∃ C, Standard C ∧ Earlier B C ∧ Earlier C A

def Predecessor (B A : Option Matrix) : Prop :=
  Standard B ∧ Earlier B A ∧ ∀ C, Standard C → Earlier C A → ¬ Earlier B C

theorem FS.eventuallyAbove (a : Standard A) (v : LimitAt A)
    (b : Standard B) (lt : Earlier B A) : ∃ i, ∀ k C, i ≤ k → FS A k C → Earlier B C := by
  obtain ⟨j,D,d,u⟩ := cofinal a b lt
  refine ⟨j+1,fun k C l c => ?_⟩
  have step := d.increasing a v l c
  rcases earlierTri B D with e|e|e
  · rwa [e]
  · exact earlierTrans e step
  exact False.elim (u e)

theorem FS.previous (a : Standard A) (nz : A ≠ some []) (v : ¬LimitAt A) (f : FS A i B) :
    Predecessor B A := by
  refine ⟨.move a f,f.descends a nz,?_⟩
  intro C c l
  obtain ⟨k,D,d,u⟩ := cofinal a c l
  rwa [f.constant v d]

theorem limitOrder (a : Standard A) : LimitAt A ↔ OrderLimit A := by
  obtain ⟨B,b⟩ := a.exists 0
  constructor
  · intro v
    refine ⟨⟨_,.move a b,b.descends a v.nonzero⟩,?_⟩
    intro C c l
    obtain ⟨k,t⟩ := FS.eventuallyAbove a v c l
    obtain ⟨D,d⟩ := a.exists k
    exact ⟨D,.move a d,t _ _ (Nat.le_refl _) d,d.descends a v.nonzero⟩
  rintro ⟨⟨C,_,l⟩,noLast⟩
  have ne : A ≠ some [] := by
    intro e;subst A;cases C with
    | none => cases l
    | some T => change MatLT T [] at l;cases l
  apply Classical.byContradiction;intro h
  obtain ⟨m,p,u⟩ := b.previous a ne h
  obtain ⟨D,d,f,g⟩ := noLast B m p
  exact u D d g f

theorem FS.supremum (a : Standard A) (v : LimitAt A) (b : Standard B) :
    (∀ i C, FS A i C → ¬ Earlier B C) ↔ ¬ Earlier B A := by
  constructor
  · intro u l
    obtain ⟨i,g⟩ := FS.eventuallyAbove a v b l
    obtain ⟨C,c⟩ := a.exists i
    exact u _ _ c (g _ _ (Nat.le_refl _) c)
  exact fun u _ _ f t => u (earlierTrans t (f.descends a v.nonzero))

theorem previousIff (a : Standard A) (f : FS A k B) :
    Predecessor B A ↔ A ≠ some [] ∧ ¬ LimitAt A := by
  constructor
  · rintro ⟨b,l,u⟩
    refine ⟨?_,fun v => ?_⟩
    · intro e;subst A;cases B with
      | none => cases l
      | some T => change MatLT T [] at l;cases l
    obtain ⟨C,c,p,q⟩ := (limitOrder a |>.mp v).2 B b l
    exact u C c q p
  exact fun ⟨nz,v⟩ => f.previous a nz v

#print axioms FS.eventuallyAbove
#print axioms FS.previous
#print axioms limitOrder
#print axioms FS.supremum
#print axioms previousIff
end IHMS2.Public
