import IHMS2Bounds.AllBarriers

namespace IHMS2.Certificate
open Columns Copies Spine
variable {M N Y : Rows} {L R T S : Matrix} {p n k i j b s r d t x y h u w m : Nat}

structure Ceiling (T R : Matrix) : Prop where
  std : Public.Standard (some R)
  major : ¬MatLT R T
  least : ∀ S, Public.Standard (some S) → ¬MatLT S T → ¬MatLT S R

theorem ceilingExists (g : Legal T) (b : Bounded T) : ∃ R, Ceiling T R := by
  obtain ⟨n,v⟩ := b
  let P A := Public.Standard A ∧ ¬Public.Earlier A (some T)
  have ex : P (some [zero,ones (n+1)]) :=
    ⟨.move .limit (.limit n),matAsym (topAbove g v)⟩
  obtain ⟨A,⟨a,hi⟩,least⟩ := Public.leastStandard P (fun _ t => t.1) ⟨_,ex⟩
  cases A with
  | none =>
    rcases least _ ex with l|l
    · contradiction
    exact False.elim l
  | some R =>
    refine ⟨R,a,hi,?_⟩
    intro S u l z
    rcases least (some S) ⟨u,l⟩ with e|e
    · obtain rfl := Option.some.inj e;exact matIrrefl z
    exact matAsym z e

theorem Ceiling.unique (a : Ceiling T R) (b : Ceiling T S) : R = S := by
  rcases matTri R S with e|e|e
  · exact False.elim (b.least R a.std a.major e)
  · exact e
  exact False.elim (a.least S b.std b.major e)

theorem Ceiling.fixed (a : Ceiling T R) : R = T ↔ Public.Standard (some T) := by
  constructor
  · rintro rfl;exact a.std
  intro m
  exact a.unique ⟨m,matIrrefl,fun _ _ l => l⟩

theorem Ceiling.barrier (a : Ceiling T R) (ne : R ≠ T) : Barrier T R := by
  have lt := ((matTri R T).resolve_left a.major).resolve_left ne
  refine ⟨a.std.domain.1,stdBounded a.std,lt,?_⟩
  intro k S q
  have nz : some R ≠ some [] := by
    intro e;obtain rfl := Option.some.inj e;cases lt
  apply Classical.byContradiction
  exact fun v => a.least S (.move a.std q) v (q.descends a.std nz)

theorem maxBarrier (g : Legal T) (b : Bounded T) (d : Barrier T R)
    (maximal : ∀ S, Barrier T S → ¬MatLT R S) : Ceiling T R := by
  obtain ⟨S,a⟩ := ceilingExists g b
  have l := d.noStandard a.std a.major
  have ne : S ≠ T := by
    rintro rfl;exact l d.lt
  have m := maximal S (a.barrier ne)
  have eq := ((matTri S R).resolve_left l).resolve_right m
  exact eq ▸ a

theorem firstCeiling (g : Legal T) (b : Bounded T) (l : p < T.length)
    (prev : ∀ i, i < p → Pass T i) (q : Site (rows T) h s p) (bad : ¬Hit T p h) :
    Ceiling T (upper T p h) := by
  apply maxBarrier g b (upperBarrier b l (q.legal (g _ l)) bad)
  intro S d
  obtain ⟨i,j,r,u,t,neg,rfl⟩ := d.locate g
  rcases Nat.lt_trichotomy p i with e|e|e
  · exact matAsym (upperOrder e T h j)
  · subst i;obtain ⟨rfl,_⟩ := siteUnique q t;exact matIrrefl
  exact False.elim (neg ((passIff u (g _ u)).mp (prev _ e) j r t))

theorem Ceiling.monotone (a : Ceiling T R) (b : Ceiling L S) (le : ¬MatLT L T) :
    ¬MatLT S R := by
  apply a.least S b.std
  intro v
  rcases (matTri S L).resolve_left b.major with e|e
  · subst L;exact le v
  exact le (matTrans e v)

#print axioms ceilingExists
#print axioms Ceiling.fixed
#print axioms Ceiling.barrier
#print axioms firstCeiling
#print axioms Ceiling.monotone
end IHMS2.Certificate
