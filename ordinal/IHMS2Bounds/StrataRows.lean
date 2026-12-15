import IHMS2Bounds.IteratedDiagonal
namespace IHMS2.Diagonal
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc Sill
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}
variable {P Q : Matrix → Prop} {f : Matrix → Matrix}

theorem bankStrong (x : Index X) (g : Bank V n) (w : 2 ≤ n) :
    Strong (strata X) (summit V n) := by
  have r := complete x
  induction n using Nat.strongRecOn generalizing V with
  | ind n ih =>
    apply strongClosed r.supply r.closed g.tree
    intro A a
    have len : 1 < (summit V n).length := by
      have := g.pos;simp [summit];omega
    rcases Nat.eq_or_lt_of_le w with e|e
    · subst n
      have y := nextKey x
      obtain ⟨U,m,k,l⟩ := localCofinal (mountMap y g) (fun _ v => v.tree.std) g.tree len a
      have u := (complete y).nest U m
      rw [successor x.1] at u
      exact ⟨U,u,k,l⟩
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨rung V (n+1) A,?_,?_,(g.rungTree a.1 a.2).2⟩
      · rw [rungEq]
        exact ih n (Nat.lt_succ_self _) (g.descend (by omega) a.1 a.2) (by omega)
      rw [rungEq]
      exact extendRight (g.rise a.1 a.2) _

theorem rowStrong (x : Index X) (w : 2 ≤ n) : Strong (strata X) [zero,ones (n+1)] :=
  bankStrong (V:=[zero]) x ⟨(Public.topSharp n).1,by simp,by omega,
    by intro i b w;simp at w;omega⟩ w

theorem fixedLow (s : Supply P) (t : Strong P T) : listBy P T = T := by
  have y := s.tree t.1
  obtain ⟨c,L,u⟩ := List.exists_cons_of_ne_nil y.ne
  have g := t.2 [] ⟨.zero,by rw [u];exact .shorter⟩
  rwa [baseLevel] at g

theorem gammaRow (w : 2 ≤ n) : gamma [zero,ones (n+1)] = [zero,ones (n+1)] := by
  have z : Index [zero] := by
    refine ⟨⟨takeStd smallSingle.std ⟨[ones 2],rfl⟩,by simp,?_⟩,?_⟩
    · intro i b l;simp at l;omega
    intro c m j _
    obtain rfl := List.mem_singleton.mp m;rfl
  have h := fixedLow (complete (nextKey z)).supply (rowStrong (nextKey z) w)
  rw [successor z.1,firstStratum,firstStrong] at h
  exact h

theorem gammaHeight (w : 2 ≤ n) (a : Std A) : Below n (gamma A) ↔ Below n A := by
  rw [rowSegment (gammaLists.image a),rowSegment a,← gammaRow w]
  rw [gammaLists.sign a (Public.topSharp n).1,gammaRow w]

theorem strataLower (t : strata X T) (x : Index X) : ¬MatLT T X := by
  induction X using orderWF.induction generalizing T with
  | h X ih =>
    intro l
    obtain ⟨a,v⟩ := (strataEq _ _).mp t
    have y := smallerKey x a l
    have d := (complete y).supply
    have u := fixedLow d (v T ⟨a.std,l⟩ a)
    obtain ⟨c,L,e⟩ := List.exists_cons_of_ne_nil a.ne
    have g := (baseLists d).up .zero a.std (by rw [e];exact .shorter)
    rw [u] at g
    exact ih T ⟨a.std,l⟩ ((baseLists d).inSet .zero) y g

theorem diagonalAtTwo : strata [zero,ones 3] [zero,ones 3] ∧
    ∀ T, strata [zero,ones 3] T → ¬MatLT T [zero,ones 3] := by
  constructor
  · refine (strataEq _ _).mpr ⟨(heightCritical (n:=2) (by decide)).1,?_⟩
    intro X e x
    exact rowStrong ⟨x,(rowSegment x.std 2).mpr e.2⟩ (Nat.le_refl 2)
  intro T t l
  obtain ⟨a,v⟩ := (strataEq _ _).mp t
  have y : Index T := ⟨a,(rowSegment a.std 2).mpr l⟩
  have d := (complete y).supply
  have u := fixedLow d (v T ⟨a.std,l⟩ a)
  obtain ⟨c,L,e⟩ := List.exists_cons_of_ne_nil a.ne
  have g := (baseLists d).up .zero a.std (by rw [e];exact .shorter)
  rw [u] at g
  exact strataLower ((baseLists d).inSet .zero) y g

#print axioms rowStrong
#print axioms gammaRow
#print axioms gammaHeight
#print axioms diagonalAtTwo
end IHMS2.Diagonal
