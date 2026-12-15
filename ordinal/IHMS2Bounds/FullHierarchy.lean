import IHMS2Bounds.GeneralLevels
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem bankSeries (g : Bank V (n+1)) (dep : 0 < n) (x : Sized n X) :
    series X (summit V (n+1)) = summit V (n+1) := by
  induction X using orderWF.induction with
  | h X lo =>
    have q : ClassAt X (summit V (n+1)) := ⟨g.tree,fun _ e y => lo _ e (x.under y e.2)⟩
    have m := plantMap x g
    apply (ranges dep x).1.fixed q _ m.up
    intro A a
    obtain ⟨f,h⟩ := m.hit A a
    exact ⟨(ranges dep x).2 _ f,h⟩

noncomputable def varphi (A : Matrix) := series (enumerate A)

def Common (A T : Matrix) :=
  Tree T ∧ ∀ D, earlier D A → varphi D T = T

theorem codesAll (a : Std A) : ClassAt (enumerate A) = Common A := by
  funext T
  apply propext
  constructor
  · rintro ⟨t,z⟩
    exact ⟨t,fun D e => z _ ⟨trees.image e.1,trees.up e.1 a e.2⟩ (trees.inSet e.1)⟩
  rintro ⟨t,z⟩
  refine ⟨t,?_⟩
  intro X m x
  obtain ⟨D,d,rfl⟩ := trees.onto x
  exact z _ ⟨d,(trees.sign d a).mp m.2⟩

theorem fullHierarchy (a : Std A) : Lists (varphi A) (Common A) := by
  rw [← codesAll a]
  exact allSeries (trees.inSet a)

theorem bankCommon (g : Bank V n) (w : 2 ≤ n) (a : Std A) (b : Below n A) :
    varphi A (summit V n) = summit V n := by
  cases n with
  | zero => omega
  | succ n => exact bankSeries g (by omega) ⟨trees.inSet a,(enumHeight (by omega) a).mpr b⟩

theorem heightFixed (a : Std A) (b : Below n A) (w : 2 ≤ n) :
    varphi A [zero,ones (n+1)] = [zero,ones (n+1)] :=
  bankCommon (V:=[zero]) (n:=n) ⟨(Public.topSharp n).1,by simp,by omega,
    by intro i b w;simp at w;omega⟩ w a b

theorem heightIff (a : Std A) (b : Below n A) (w : 2 ≤ n) (d : Std D) :
    Below n (varphi A D) ↔ Below n D := by
  have l := fullHierarchy a
  rw [rowSegment (l.image d),rowSegment d,← heightFixed a b w]
  rw [l.sign d (Public.topSharp n).1,heightFixed a b w]

theorem heightRange (a : Std A) (b : Below n A) (w : 2 ≤ n) (T) :
    (∃ D, Std D ∧ Below n D ∧ varphi A D = T) ↔ Common A T ∧ Below n T := by
  have l := fullHierarchy a
  constructor
  · rintro ⟨D,d,h,rfl⟩
    exact ⟨l.inSet d,(heightIff a b w d).mpr h⟩
  rintro ⟨m,h⟩
  obtain ⟨D,d,rfl⟩ := l.onto m
  exact ⟨_,d,(heightIff a b w d).mp h,rfl⟩

#print axioms fullHierarchy
#print axioms bankCommon
#print axioms heightFixed
#print axioms heightRange
end IHMS2.Arc
