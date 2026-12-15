import IHMS2Bounds.UpperCoverage

namespace IHMS2.Certificate
open Columns Copies Spine
variable {M N Y : Rows} {L R T S : Matrix} {p n k i j b s r d t x y h u w m : Nat}

variable {A B C : Option Matrix}

theorem positionBound (g : Legal T) (l : i < T.length) (j : Nat) : rows T j i ≤ i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    change rows T j i ≤ i
    have z := (g i l).canon j i (Nat.le_refl _)
    cases e : dad (rows T) j i with
    | none => simp [e] at z;omega
    | some s =>
      have b := (dadPath e).2
      have := ih s b (by omega)
      simp [e] at z;omega

theorem topAbove (g : Legal T) (a : Below n T) : MatLT T [zero,ones (n+1)] := by
  have pre : SameUntil (rows T) (topRows (n+1)) (min T.length 1) := by
    intro i l j
    have : i = 0 := by omega
    subst i
    exact Nat.eq_zero_of_le_zero (positionBound g (by omega : 0 < T.length) j)
  rcases Nat.lt_or_ge T.length 2 with l|l
  · rw [Nat.min_eq_left (by omega)] at pre
    have f := prefixLen l pre
    rwa [rowsCols,show cols (topRows (n+1)) 0 2 = [zero,ones (n+1)] from rowsCols _] at f
  have len : 1 < T.length := by omega
  rw [Nat.min_eq_right (by omega)] at pre
  have diff : ¬∀ j, rows T j 1 = topRows (n+1) j 1 := by
    intro e;have := e n
    simp [atRow a len (Nat.le_refl n)] at this
  obtain ⟨j,s,d⟩ := colSplit diff
  have p : rows T j 1 < topRows (n+1) j 1 := by
    rcases d with d|d
    · exact d
    have := positionBound g len j
    rw [topSecond] at d
    split at d
    · omega
    rw [atRow a len (by omega)] at d;omega
  have t := firstAt (M:=rows T) (N:=topRows (n+1)) (i:=1) (j:=j)
    ⟨pre,s,p⟩ len (b:=2) (by omega)
  rwa [rowsCols,show cols (topRows (n+1)) 0 2 = [zero,ones (n+1)] from rowsCols _] at t

def Approaches (B A : Option Matrix) :=
  ∃ k C, Public.FS A k C ∧ ¬Public.Earlier C B

theorem approach (g : Legal T) (b : Bounded T) (t : Tests T)
    (a : Public.Standard A) (lt : Public.Earlier (some T) A) : Approaches (some T) A := by
  cases A with
  | none =>
    obtain ⟨n,z⟩ := b
    exact ⟨n,_,.limit n,matAsym (topAbove g z)⟩
  | some L =>
    obtain ⟨k,R,s,u⟩ := universal t L a.domain.1 (stdBounded a) lt
    exact ⟨k,_,s,u⟩

theorem tightSufficient (g : Legal T) (b : Bounded T) (t : Tests T) :
    Public.Standard (some T) := by
  let P A := Public.Standard A ∧ ¬ Public.Earlier A (some T)
  have init : P none := ⟨.limit,fun v => v⟩
  obtain ⟨A,⟨a,upper⟩,least⟩ := Public.leastStandard P (fun _ m => m.1) ⟨none,init⟩
  rcases Public.earlierTri A (some T) with e|bad|lt
  · exact e ▸ a
  · exact False.elim (upper bad)
  obtain ⟨k,B,s,u⟩ := approach g b t a lt
  have ne : A ≠ some [] := by intro e;subst A;change MatLT T [] at lt;cases lt
  have l := s.descends a ne
  rcases least B ⟨.move a s,u⟩ with e|v
  · subst B;exact False.elim (Public.earlierIrrefl _ l)
  exact False.elim (Public.earlierIrrefl _ (Public.earlierTrans l v))

theorem standardTests :
    Public.Standard (some T) ↔ Legal T ∧ Bounded T ∧ Tests T :=
  ⟨fun a => ⟨a.domain.1,stdBounded a,a.domain.2.1⟩,fun s => tightSufficient s.1 s.2.1 s.2.2⟩

theorem standardUniversal :
    Public.Standard (some T) ↔ Legal T ∧ Bounded T ∧ Universal T := by
  rw [standardTests]
  exact and_congr_right fun _ => and_congr_right fun b => (universalIff b).symm

theorem cofinal (a : Public.Standard A) (b : Public.Standard B) (lt : Public.Earlier B A) :
    Approaches B A := by
  cases B with
  | none => cases A <;> cases lt
  | some T => exact approach b.domain.1 (stdBounded b) b.domain.2.1 a lt

#print axioms topAbove
#print axioms tightSufficient
#print axioms standardTests
#print axioms standardUniversal
#print axioms cofinal
end IHMS2.Certificate
