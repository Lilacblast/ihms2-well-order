import IHMS2Bounds.VeblenLevels
namespace IHMS2.Level
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem rowFixed (l : k < n) : phi k [zero,ones (n+1)] = [zero,ones (n+1)] :=
  summitFixed (V:=[zero]) (n:=n) ⟨(Public.topSharp n).1,by simp,by omega,
    by intro i b w;simp at w;omega⟩ l

theorem rowSign (l : k < n) (a : Std A) :
    Below n (phi k A) ↔ Below n A := by
  rw [rowSegment ((phiLists _).image a),rowSegment a,← rowFixed l]
  have g := (Public.topSharp n).1
  rw [phiSign k a g,rowFixed l]

theorem fixedRange (k) (b : Std B) :
    (∀ i, i ≤ k → phi i B = B) ↔ phi k B = B := by
  refine ⟨fun t => t k (Nat.le_refl _),?_⟩
  induction k with
  | zero =>
    intro t i l
    rwa [Nat.eq_zero_of_le_zero l]
  | succ k ih =>
    intro u i l
    rcases Nat.eq_or_lt_of_le l with rfl|r
    · exact u
    exact ih ((phiRange k B).mp ⟨_,b,u⟩).2 i (Nat.le_of_lt_succ r)

theorem rowIndex (l : k+1 < n) (B) :
    (∃ A, Std A ∧ Below n A ∧ phi (k+1) A = B) ↔
      Std B ∧ Below n B ∧ ∀ i, i ≤ k → phi i B = B := by
  constructor
  · rintro ⟨A,a,b,rfl⟩
    have c := (phiRange k _).mp ⟨A,a,rfl⟩
    exact ⟨c.1,(rowSign l a).mpr b,(fixedRange k c.1).mpr c.2⟩
  rintro ⟨t,z,w⟩
  obtain ⟨A,a,rfl⟩ := (phiRange k _).mpr ⟨t,w _ (Nat.le_refl _)⟩
  exact ⟨A,a,(rowSign l a).mp z,rfl⟩

theorem finiteHierarchy :
    ∀ k, Lists (phi k) (Family k) ∧
    (∀ B, (∃ A, Std A ∧ phi (k+1) A = B) ↔ Std B ∧ phi k B = B) ∧
    (∀ n, k < n → phi k [zero,ones (n+1)] = [zero,ones (n+1)]) :=
  fun k => ⟨phiLists k,phiRange k,fun _ => rowFixed⟩

#print axioms rowFixed
#print axioms rowIndex
#print axioms finiteHierarchy
end IHMS2.Level
