import IHMS2Bounds.OmegaRange
namespace IHMS2.Ledge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem fixedByLocal {f : Matrix → Matrix} (g : Tree T) (v : Local CommonFixed T f) :
    CommonFixed T ∧ phiOmega T = T := by
  have full : CommonFixed T := by
    refine ⟨g.std,?_⟩
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have t : Family i T := by
        cases i with
        | zero => exact g
        | succ i => exact ⟨g.std,ih i (Nat.lt_succ_self _)⟩
      apply (phiLists i).fixed (f:=f) t _ v.up
      intro A a
      obtain ⟨c,w⟩ := v.hit _ a
      have y := (phiLists i).inSet c.1
      rw [c.2 i] at y
      exact ⟨y,w⟩
  exact ⟨full,omegaLists.fixed full v.hit v.up⟩

theorem allAtBank (g : Bank V n) (u : 2 ≤ n) :
    CommonFixed (summit V n) ∧ phiOmega (summit V n) = summit V n := by
  have high {V : Matrix} {n : Nat} (g : Bank V n) (b : ∃ f, Local CommonFixed (summit V n) f) :
      CommonFixed (summit V n) ∧ phiOmega (summit V n) = summit V n := by
    obtain ⟨f,v⟩ := b
    exact fixedByLocal g.tree v
  induction n using Nat.strongRecOn generalizing V with
  | ind n ih =>
    rcases Nat.eq_or_lt_of_le u with l|l
    · subst n;exact high g ⟨_,onBank g⟩
    cases n with
    | zero => omega
    | succ n =>
      apply high g
      refine ⟨rung V (n+1),?_,fun _ _ _ _ v => rungUp _ _ v⟩
      intro A a
      have b := g.descend (by omega) a.1 a.2
      refine ⟨?_,(g.rungTree a.1 a.2).2⟩
      rw [rungEq]
      exact (ih n (Nat.lt_succ_self _) b (by omega)).1

theorem omegaRange (B) :
    (∃ A, Std A ∧ phiOmega A = B) ↔ Std B ∧ ∀ k, phi k B = B :=
  ⟨by rintro ⟨A,a,rfl⟩;exact omegaLists.inSet a,omegaLists.onto⟩

theorem omegaRow (w : 2 ≤ n) :
    phiOmega [zero,ones (n+1)] = [zero,ones (n+1)] :=
  (allAtBank (V:=[zero]) (n:=n) ⟨(Public.topSharp n).1,by simp,by omega,
    by intro i b w;simp at w;omega⟩ w).2

theorem omegaBound (w : 2 ≤ n) (a : Std A) :
    Below n (phiOmega A) ↔ Below n A := by
  rw [rowSegment (omegaLists.image a),rowSegment a,← omegaRow w]
  rw [omegaLists.sign a (Public.topSharp n).1,omegaRow w]

theorem commonInRows (w : 2 ≤ n) (B) :
    (∃ A, Std A ∧ Below n A ∧ phiOmega A = B) ↔ Std B ∧ Below n B ∧ ∀ k, phi k B = B := by
  constructor
  · rintro ⟨A,a,b,rfl⟩
    have c := omegaLists.inSet a
    exact ⟨c.1,(omegaBound w a).mpr b,c.2⟩
  rintro ⟨t,z,d⟩
  obtain ⟨A,a,rfl⟩ := omegaLists.onto ⟨t,d⟩
  exact ⟨A,a,(omegaBound w a).mp z,rfl⟩

#print axioms allAtBank
#print axioms omegaRange
#print axioms omegaRow
#print axioms commonInRows
end IHMS2.Ledge
