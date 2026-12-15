import IHMS2Z2.BM4ChartFirstColumn

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

namespace Arithmetic
open Mirror FiniteRules
variable {D : Type}

open IHMS2.Copies IHMS2.Marked IHMS2.Field IHMS2.Field.Letter
open IHMS2.Spine IHMS2.Link

namespace Tables
variable (K : Tables)
variable {p q i j k h l w x y z n r : Nat}

theorem lowerKey {a b : Letter} (l : key a < key b) : lt a b := by
  cases a <;> cases b <;> simp [key,lt] at * <;> omega

theorem positiveMatch {a b : Letter} (d : 0 < key a) (e : key a = key b) : a = b := by
  cases a <;> cases b <;> simp [key] at * <;> assumption

theorem returnColumn (g : K.Geo w h p) (m : K.Geo w h q)
    (t : K.Track w h (K.ops.point p x) q n) (u : K.ops.plain p (K.ops.lit h) (K.ops.root p))
    (e : K.ops.revisit h p x) :
    K.ops.agrees (K.stream w 0) p q (K.ops.lit w) := by
  have f := ((K.revisitIff w ..).mp e).2.2
  apply K.headsEq
  intro j _
  rcases Nat.lt_trichotomy j h with l|rfl|l
  · exact (g.1.positive.base j l).trans (m.1.positive.base j l).symm
  · rw [K.columnMatch t _ (Nat.le_refl _)]
    exact positiveMatch ((K.numberIff ..).mp u) f.1.2.1
  rw [K.columnMatch t _ (Nat.le_of_lt l)]
  exact f.2 j l

theorem horizontalRoot (g : K.Geo w h p) : K.Horizontal w h p (K.ops.root p) := by
  refine ⟨g.1.active,memLast ..,rfl,?_⟩
  intro i a l
  rw [Nat.le_antisymm (pathLimit a) l]
  exact Nat.le_refl _

theorem exitLevel (e : K.ops.exit p h x)
    (a : keys (K.T p) h (K.ops.root p) = keys (K.T p) h x) :
    SameLevel (keys (K.T p)) h (K.ops.root p) x := by
  have f := (K.gateIff ..).mp e.2.2
  refine ⟨f.1,a,?_⟩
  intro z b l
  rcases Nat.eq_or_lt_of_le l with v|v
  · rw [v];exact Nat.le_refl _
  rcases Nat.eq_or_lt_of_le (pathLimit b) with rfl|u
  · exact Nat.le_of_eq a
  exact Nat.le_of_lt (f.2 z b v u)

theorem shallowExit (g : K.Geo w h p) (m : K.Geo w h q)
    (t : K.Track w h (K.ops.point p x) q n)
    (u : K.ops.plain p (K.ops.lit h) (K.ops.root p)) (e : K.ops.exit p h x)
    (c : K.HorizontalLaw w h p) (l : ¬ K.ops.rises p h (K.ops.root p) x) :
    K.ops.firstReturn h p x ∨ K.ops.headBefore w (K.stream w 0) q p := by
  have lo := (K.numberIff ..).mp u
  change 0 < keys (K.T p) h (K.ops.root p) at lo
  have low := Nat.le_of_not_gt (mt (K.risesIff ..).mpr l)
  have r : K.ops.root p < x := e.1
  have f := (K.gateIff ..).mp e.2.2
  have pos : support (K.E w p) (K.T p) h (K.ops.root p) x := ⟨g.1.reg,f.1,e.2.1⟩
  have base (i) (v : i < h) : K.T q i (K.ops.root q) = K.T p i (K.ops.root p) :=
    (m.1.positive.base i v).trans (g.1.positive.base i v).symm
  rcases Nat.lt_or_eq_of_le low with b|b
  · right
    have hw : h < w := by
      apply Nat.lt_of_not_ge
      intro v
      simp only [keys,g.1.pad _ _ v] at b
      exact Nat.lt_irrefl _ b
    apply K.headsLt hw base
    rw [K.columnMatch t h (Nat.le_refl _)]
    exact lowerKey b
  have s := K.exitLevel e b.symm
  by_cases a : TailSame (K.T p) h (K.ops.root p) x
  · left
    apply (K.firstIff w ..).mpr
    refine ⟨pos,⟨s,a⟩,r,?_⟩
    intro z j d k w'
    exact Nat.ne_of_lt (f.2 _ j.1 d k) w'.1.2.1
  right
  have ex : ∃ j, h < j ∧ K.T p j (K.ops.root p) ≠ K.T p j x := by
    apply Classical.byContradiction
    exact fun no => a fun j d => Classical.byContradiction fun k => no ⟨j,d,k⟩
  obtain ⟨j,⟨d,k⟩,z⟩ := leastWitness ex
  have v : j < w := Nat.lt_of_not_ge fun p' =>
    k ((g.1.pad _ j p').trans (g.1.pad _ j p').symm)
  have old i (e : h < i) (a : i < j) : K.T p i (K.ops.root p) = K.T p i x :=
    Classical.byContradiction fun b => (Nat.not_lt_of_ge (z i ⟨e,b⟩)) a
  have no := c.tail (K.horizontalRoot g) ⟨pos,s⟩ s j d old
  apply K.headsLt v
  · intro i a
    rcases Nat.lt_trichotomy i h with r|r|r
    · exact base i r
    · subst i
      rw [K.columnMatch t _ (Nat.le_refl _)]
      exact (positiveMatch lo b.symm).symm
    rw [K.columnMatch t _ (Nat.le_of_lt r),old i r a]
  rw [K.columnMatch t _ (Nat.le_of_lt d)]
  exact ((IHMS2.Field.total _ _).resolve_left k).resolve_left no

end Tables
end Arithmetic

#print axioms Arithmetic.Tables.returnColumn
#print axioms Arithmetic.Tables.shallowExit

end IHMS2.Internal.Chart
