import IHMS2Bounds.FullHierarchy
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem compatible (a : Index X) : series X = veb X := by
  induction X using orderWF.induction with
  | h X ih =>
    rw [seriesEq,vebEq]
    apply congrArg listBy
    funext T
    apply propext
    constructor
    · rintro ⟨t,h⟩
      refine ⟨t,fun Y u b => ?_⟩
      rw [← ih Y u b];exact h _ u b.1
    rintro ⟨t,h⟩
    refine ⟨t,fun Y u b => ?_⟩
    have y : Index Y := Sized.under (n:=1) a b u.2
    rw [ih Y u y];exact h _ u y

theorem compatibleTwo (a : Std A) (b : Below 2 A) : varphi A = levelAt A :=
  compatible (codes a b)

theorem diagonalBound (s : Std A) (t : Common A T) : ¬MatLT T A := by
  induction A using orderWF.induction generalizing T with
  | h A ih =>
    intro l
    have d := t.1.std
    have h := t.2 _ ⟨d,l⟩
    have q := fullHierarchy d
    have z := q.up .zero d (by
      obtain ⟨c,L,e⟩ := List.exists_cons_of_ne_nil t.1.ne
      rw [e];exact .shorter)
    rw [h] at z
    exact ih _ ⟨d,l⟩ d (q.inSet .zero) z

def Critical (T : Matrix) := Common T T

theorem criticalIff (a : Std A) : Critical A ↔ varphi A [] = A := by
  have l := fullHierarchy a
  constructor
  · intro t
    refine ((matTri _ _).resolve_left (diagonalBound a (l.inSet .zero))).resolve_right
      (l.least _ .zero _ ⟨t,?_⟩)
    intro D b;cases b.2
  intro t
  have y := l.inSet .zero
  rw [t] at y
  exact y

theorem heightCritical (w : 2 ≤ n) : Critical [zero,ones (n+1)] :=
  ⟨⟨(Public.topSharp n).1,by simp,apexSingle n⟩,
    fun _ e => heightFixed e.1 ((rowSegment e.1 n).mpr e.2) w⟩

theorem heightDiagonal (w : 2 ≤ n) :
    varphi [zero,ones (n+1)] [] = [zero,ones (n+1)] :=
  (criticalIff (Public.topSharp n).1).mp (heightCritical w)

theorem criticalCofinal (a : Std A) : ∃ T, Critical T ∧ MatLT A T := by
  obtain ⟨n,u⟩ := stdBounded a
  exact ⟨_,heightCritical (by omega : 2 ≤ n+2),
    (rowSegment a _).mp (fun x h j l => u x h j (by omega))⟩

theorem noAbsolute (t : Std T) : ∃ A, Std A ∧ MatLT T (varphi A []) := by
  obtain ⟨X,h,w⟩ := criticalCofinal t
  exact ⟨X,h.1.std,by rwa [(criticalIff h.1.std).mp h]⟩

#print axioms compatibleTwo
#print axioms diagonalBound
#print axioms criticalIff
#print axioms heightDiagonal
#print axioms criticalCofinal
#print axioms noAbsolute
end IHMS2.Arc
