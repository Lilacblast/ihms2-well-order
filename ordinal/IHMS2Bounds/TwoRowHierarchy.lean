import IHMS2Bounds.TreeLevels
namespace IHMS2.Ridge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem bankLevels (g : Bank V n) (b : 2 ≤ n) (x : Index X) :
    veb X (summit V n) = summit V n := by
  induction n using Nat.strongRecOn generalizing V X with
  | ind n ih =>
    induction X using orderWF.induction with
    | h X lo =>
      have q : Tier X (summit V n) := ⟨g.tree,lo⟩
      have t := (levels x).1
      rcases Nat.eq_or_lt_of_le b with y|y
      · subst n
        have m := mountMap x g
        apply t.fixed q _ m.up
        intro A a
        obtain ⟨f,h⟩ := m.hit A a
        exact ⟨(levels x).2 _ f,h⟩
      cases n with
      | zero => omega
      | succ n =>
        apply t.fixed (f:=rung V (n+1)) q _ (fun _ _ _ _ l => rungUp _ _ l)
        intro A a
        have z := g.descend (by omega) a.1 a.2
        refine ⟨?_,(g.rungTree a.1 a.2).2⟩
        rw [rungEq]
        exact ⟨z.tree,fun _ _ u => ih n (Nat.lt_succ_self _) z (by omega) u⟩

noncomputable def levelAt (A : Matrix) := veb (enumerate A)

def EarlierFixed (A T : Matrix) :=
  Tree T ∧ ∀ D, earlier D A → levelAt D T = T

theorem codes (a : Std A) (b : Below 2 A) : Index (enumerate A) :=
  ⟨trees.inSet a,(enumHeight (by decide) a).mpr b⟩

theorem tierCodes (a : Std A) (b : Below 2 A) :
    Tier (enumerate A) = EarlierFixed A := by
  funext T
  apply propext
  constructor
  · rintro ⟨t,z⟩
    refine ⟨t,?_⟩
    intro D e
    have q : Below 2 D := (rowSegment e.1 2).mpr (matTrans e.2 ((rowSegment a 2).mp b))
    exact z _ ⟨trees.image e.1,trees.up e.1 a e.2⟩ (codes e.1 q)
  rintro ⟨t,z⟩
  refine ⟨t,?_⟩
  intro X m x
  obtain ⟨D,d,rfl⟩ := trees.onto x.1
  exact z _ ⟨d,(trees.sign d a).mp m.2⟩

theorem hierarchy (a : Std A) (b : Below 2 A) : Lists (levelAt A) (EarlierFixed A) := by
  rw [← tierCodes a b]
  exact (levels (codes a b)).1

theorem rowClosure (a : Std A) (b : Below 2 A) (w : 2 ≤ n) :
    levelAt A [zero,ones (n+1)] = [zero,ones (n+1)] :=
  bankLevels (V:=[zero]) (n:=n) ⟨(Public.topSharp n).1,by simp,by omega,
    by intro i b w;simp at w;omega⟩ w (codes a b)

theorem within (a : Std A) (b : Below 2 A) (w : 2 ≤ n) (d : Std D) :
    Below n (levelAt A D) ↔ Below n D := by
  have l := hierarchy a b
  rw [rowSegment (l.image d),rowSegment d,← rowClosure a b w]
  rw [l.sign d (Public.topSharp n).1,rowClosure a b w]

theorem exactRange (a : Std A) (b : Below 2 A) (w : 2 ≤ n) (T) :
    (∃ D, Std D ∧ Below n D ∧ levelAt A D = T) ↔ EarlierFixed A T ∧ Below n T := by
  have l := hierarchy a b
  constructor
  · rintro ⟨D,d,h,rfl⟩
    exact ⟨l.inSet d,(within a b w d).mpr h⟩
  rintro ⟨m,h⟩
  obtain ⟨D,d,rfl⟩ := l.onto m
  exact ⟨_,d,(within a b w d).mp h,rfl⟩

#print axioms bankLevels
#print axioms hierarchy
#print axioms rowClosure
#print axioms exactRange
end IHMS2.Ridge
