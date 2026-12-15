import IHMS2Bounds.StrataRows
namespace IHMS2.Diagonal
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc Sill
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}
variable {P Q : Matrix → Prop} {f : Matrix → Matrix}

noncomputable def layer (A : Matrix) := strata (enumerate A)

theorem layerEq (a : Std A) (T) :
    layer A T ↔ Tree T ∧ ∀ B, earlier B A → Strong (layer B) T := by
  rw [layer,strataEq]
  constructor
  · rintro ⟨t,m⟩
    exact ⟨t,fun B b => m _ ⟨trees.image b.1,trees.up b.1 a b.2⟩ (trees.inSet b.1)⟩
  rintro ⟨t,m⟩
  refine ⟨t,?_⟩
  intro X h x
  obtain ⟨B,b,rfl⟩ := trees.onto x
  exact m _ ⟨b,(trees.sign b a).mp h.2⟩

theorem layerZero : layer [] = Tree := by
  funext T
  exact propext ((layerEq .zero T).trans ⟨And.left,
    fun t => ⟨t,by intro _ b;cases b.2⟩⟩)

theorem layerComplete (a : Std A) (b : Below 2 A) :
    Closed (layer A) ∧ Supply (layer A) :=
  ⟨(complete (codes a b)).closed,(complete (codes a b)).supply⟩

theorem layerLists (a : Std A) (b : Below 2 A) (u : Std U) :
    Lists (level (layer A) U) (Domain (layer A) U) :=
  (stages (layerComplete a b).2 u).1

theorem rowDiagonal (a : Std A) (b : Below 2 A) (w : 2 ≤ n) :
    level (layer A) [zero,ones (n+1)] [] = [zero,ones (n+1)] :=
  (diagonalIff (layerComplete a b).2 (Public.topSharp n).1).mp (rowStrong (codes a b) w)

theorem rowLayer (a : Std A) (b : Below 2 A) (w : 2 ≤ n)
    (u : Std U) (d : Below n U) :
    level (layer A) U [zero,ones (n+1)] = [zero,ones (n+1)] :=
  (rowStrong (codes a b) w).2 U ⟨u,(rowSegment u n).mp d⟩

theorem layerRange (a : Std A) (b : Below 2 A) (w : 2 ≤ n)
    (u : Std U) (d : Below n U) (T) :
    (∃ D, Std D ∧ Below n D ∧ level (layer A) U D = T) ↔
      Domain (layer A) U T ∧ Below n T := by
  have r := layerLists a b u
  have h (D) (e : Std D) : Below n (level (layer A) U D) ↔ Below n D := by
    rw [rowSegment (r.image e),rowSegment e,← rowLayer a b w u d]
    rw [r.sign e (Public.topSharp n).1,rowLayer a b w u d]
  constructor
  · rintro ⟨D,e,f,rfl⟩
    exact ⟨r.inSet e,(h D e).mpr f⟩
  rintro ⟨y,k⟩
  obtain ⟨D,e,rfl⟩ := r.onto y
  exact ⟨D,e,(h D e).mp k,rfl⟩

theorem firstAtTwo : layer [zero,ones 3] [zero,ones 3] ∧
    ∀ T, layer [zero,ones 3] T → ¬MatLT T [zero,ones 3] := by
  simp only [layer,apexFixed (by decide : 0 < 2)]
  exact diagonalAtTwo

#print axioms layerEq
#print axioms rowDiagonal
#print axioms layerRange
#print axioms firstAtTwo
end IHMS2.Diagonal
