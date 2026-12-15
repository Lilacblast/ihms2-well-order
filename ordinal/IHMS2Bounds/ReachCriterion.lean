import IHMS2Bounds.BoundedRoute
import IHMS2Bounds.LeastCeiling
namespace IHMS2.Routes
open Columns Copies Certificate
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
theorem dropAfterBarrier (b : Barrier T R) (a : Reaches R S) :
    R = S ∨ MatLT S T := by
  obtain ⟨k,w⟩ := a
  cases w with
  | stay => exact .inl rfl
  | @go _ B _ _ m rest =>
    obtain ⟨n,p⟩ := b.bound
    have g : Valid n B := m.valid ⟨b.legal,p⟩
    obtain ⟨_,i,f⟩ := m
    have t := b.skip i B f
    rcases rest.lower g with e|e
    · right;rwa [e]
    exact .inr (matTrans e t)

theorem EndAt.major (a : EndAt T R) : ¬ MatLT R T := by
  rcases a with e|b
  · subst R;exact matIrrefl
  exact matAsym b.lt

theorem EndAt.least (a : EndAt T R) (g : Valid n A) (r : Reaches A R)
    (s : Reaches A S) (hi : ¬ MatLT S T) : Reaches S R := by
  apply (shared g s r).mpr
  intro l
  rcases a with e|b
  · subst R;exact hi l
  have v := (shared g r s).mpr (matAsym l)
  rcases dropAfterBarrier b v with e|e
  · subst S;exact matIrrefl l
  exact hi e

theorem EndAt.unique (a : EndAt T R) (b : EndAt T S) (g : Valid n A)
    (r : Reaches A R) (s : Reaches A S) : R = S := by
  have i := a.least g r s b.major
  have j := b.least g s r a.major
  exact ((matTri R S).resolve_left (j.noninc (r.choose_spec.valid g))).resolve_right
    (i.noninc (s.choose_spec.valid g))

theorem routeIff (g : Valid n A) (h : ¬ MatLT A T) :
    Reaches A T ↔ ¬ ∃ R, Reaches A R ∧ Barrier T R := by
  constructor
  · rintro w ⟨R,r,b⟩
    have e := EndAt.unique (Or.inr b) (Or.inl rfl) g r w
    subst R;exact matIrrefl b.lt
  intro neg
  obtain ⟨R,k,w,e,_⟩ := boundedRoute g h
  rcases e with rfl|b
  · exact ⟨k,w⟩
  exact False.elim (neg ⟨R,⟨k,w⟩,b⟩)

theorem exactLength (g : Valid n A) (a : Reaches A T) :
    ∃ k, Walk A k T ∧ k+T.length ≤ A.length+costBound T.length n := by
  obtain ⟨R,k,w,e,b⟩ := boundedRoute g (a.noninc g)
  obtain rfl := e.unique (Or.inl rfl) g ⟨k,w⟩ a
  exact ⟨_,w,b⟩

theorem allAbove (b : Public.Standard (some T)) (g : Valid n A) :
    Reaches A T ↔ ¬ MatLT A T := by
  refine ⟨fun a => a.noninc g,fun l => (routeIff g l).mpr ?_⟩
  rintro ⟨R,_,u⟩
  exact u.noStandard b matIrrefl u.lt

theorem standardRoute (l : Legal T) (f : Bounded T) :
    Public.Standard (some T) ↔ ∀ A n, Valid n A → MatLT T A → Reaches A T := by
  constructor
  · exact fun b _ _ g t => (allAbove b g).mpr (matAsym t)
  intro h
  obtain ⟨R,c⟩ := ceilingExists l f
  apply c.fixed.mp
  apply Classical.byContradiction;intro ne
  obtain ⟨n,b⟩ := stdBounded c.std
  have g : Valid n R := ⟨c.std.domain.1,b⟩
  have d := c.barrier ne
  exact (routeIff g (matAsym d.lt)).mp (h _ _ g d.lt) ⟨R,.same _,d⟩

theorem reachableCeiling (g : Valid n A) (c : Ceiling T R) (h : ¬ MatLT A R) :
    Reaches A R ∧ ∀ S, Reaches A S → ¬ MatLT S T → Reaches S R := by
  have r := (allAbove c.std g).mpr h
  have e : EndAt T R := by
    by_cases q : R = T
    · exact Or.inl q
    exact Or.inr (c.barrier q)
  exact ⟨r,fun _ => e.least g r⟩

#print axioms EndAt.unique
#print axioms routeIff
#print axioms exactLength
#print axioms allAbove
#print axioms standardRoute
#print axioms reachableCeiling
end IHMS2.Routes
