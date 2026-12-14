import IHMS2.InsertOrder

namespace IHMS2.Copies
open Columns Spine

variable {M N : Rows} {p s h x y j r : Nat}

structure Seam (M N : Rows) (p s h : Nat) : Prop extends Unchanged N M h p where
  active : dad M h p = some s
  upper : ∀ i, h ≤ i → N i p = M i s

namespace Seam
variable (a : Seam M N p s h)
include a

theorem lowPath (l : j ≤ h) : path N j p = path M j p := by
  apply pathEq
  intro i u x v
  rcases Nat.lt_or_eq_of_le v with q|q
  · exact a.pre _ q _
  subst x;exact a.below _ (by omega)

theorem lowDad (l : j < h) : dad N j p = dad M j p := by
  rw [dad,dad,a.lowPath l]

theorem atRow : past N (h+1) p = past N (h+1) s := by
  have sp := (dadPath a.active).2
  have old : past N (h+1) s = past M (h+1) s := by
    rw [past,past,a.pre.pathAt sp]
  have t : past N h p = past M h p := by rw [past,past,a.lowPath (Nat.le_refl _)]
  have m : s ∈ past M h p := pastMem.mpr ⟨mem_of_records (dadPath a.active).1,sp⟩
  obtain ⟨u,b⟩ := pastPair m
  have high : WeakAbove (M h) (M h s) u := by
    intro z q
    have pw := ordered M h p
    rw [pathEnd M h p,b,List.pairwise_append,List.pairwise_append] at pw
    have l := pw.1.2.2 _ (memLast _ _ _) _ q
    exact Nat.le_of_lt (insideRank (dadPath a.active).1
      (by rw [pathEnd M h p,b];simp [q]) l)
  have z : records (N h) (past M h p) = records (M h) (past M h p) := by
    apply recordsOn
    intro x m y n
    rw [a.pre _ (pastMem.mp m).2,a.pre _ (pastMem.mp n).2]
  have e : records (M h) (past M h p ++ [s]) = records (M h) (past M h s ++ [s]) := by
    rw [b,pathEnd M h s]
    have cut : WeakAbove (M h) (M h s) (s::u) := by
      intro x l
      rcases List.mem_cons.mp l with rfl|v
      · exact Nat.le_refl _
      exact high _ v
    rw [List.append_assoc (past M h s) [s] u,List.singleton_append]
    exact eraseBlock _ _ _ [] cut
  rw [old,pastNext,t,z,a.upper _ (Nat.le_refl _)]
  rw [beforeEnd,← pathEnd,← path,pathEnd M _ s] at e
  have f := List.append_cancel_right e
  rw [← f]
  apply List.filter_congr
  intro x m
  rw [a.pre _ (pastMem.mp (mem_of_records m)).2]

theorem highPast (l : h < j) : past N j p = past N j s :=
  pastHigher a.atRow l (fun i v _ => (a.upper _ (by omega)).trans
    (a.pre _ (dadPath a.active).2 _).symm)

theorem highDad (l : h ≤ j) : dad N j p = dad M j s := by
  rw [← a.pre.dadEq (dadPath a.active).2]
  exact congrArg (fun t => t.getLast?) (a.highPast (j:=j+1) (by omega))

#print axioms highDad

theorem seamCanon (g : Mountain M p) (j : Nat) :
    N j p = (dad N j p).elim 0 (fun z => N j z + 1) := by
  have old (x) (l : x ≤ p) (d : dad N j p = dad M j x) (v : N j p = M j x) :
      N j p = (dad N j p).elim 0 (fun z => N j z + 1) := by
    rw [v,d,g.canon _ _ l]
    cases e : dad M j x with
    | none => rfl
    | some z => simp [a.pre z (Nat.lt_of_lt_of_le (dadPath e).2 l)]
  rcases Nat.lt_or_ge j h with l|l
  · exact old _ (Nat.le_refl _) (a.lowDad l) (a.below j l)
  exact old _ (Nat.le_of_lt (dadPath a.active).2) (a.highDad l) (a.upper j l)

theorem branch (g : Mountain M p) (q : x < p) (m : ChainPair N j x p) (l : h ≤ j) :
    ChainPair M j x s := by
  have same := ((a.pre.dadEq q j).symm.trans m.2).trans (a.highDad l)
  refine ⟨?_,same⟩
  rcases Nat.eq_or_lt_of_le l with e|e
  · subst j
    have t : Tmp M h p s x := ⟨same,by rw [← a.lowPath (Nat.le_refl _)];exact m.1⟩
    exact comparable t.2 (ordinaryRoot a.active).1.2 (t.bound (g.canon h) a.active)
  have earlier := pastMem.mpr ⟨m.1,q⟩
  rw [a.highPast e] at earlier
  rw [← a.pre.pathAt (dadPath a.active).2]
  exact (pastMem.mp earlier).1

theorem law (g : Mountain M p) (q : x < p) (m : ChainPair N j x p) :
    OrderedTail N j x p := by
  intro k hi eq
  rcases Nat.lt_or_ge j h with l|l
  · have old : ChainPair M j x p :=
      ⟨by rw [← a.lowPath (Nat.le_of_lt l)];exact m.1,
        ((a.pre.dadEq q j).symm.trans m.2).trans (a.lowDad l)⟩
    have comp (i) (t : j < i) (u : i ≤ k) (v : i ≤ h) : M i p ≤ M i x := by
      apply g.law j x p (Nat.le_refl _) old i t
      intro z b c
      rw [← a.pre _ q,← a.below z (by omega)]
      exact eq _ b (by omega)
    rcases Nat.lt_or_ge k h with b|b
    · rw [a.below _ b,a.pre _ q]
      exact comp k hi (Nat.le_refl _) (by omega)
    have lt := comp h l b (Nat.le_refl _)
    have val := zeroDelta (g.canon h) a.active (ordinaryRoot a.active).1
    have rise := a.upper h (Nat.le_refl _)
    have same := a.pre x q h
    rcases Nat.eq_or_lt_of_le b with z|z
    · subst k;omega
    have := eq h l z
    omega
  rw [a.pre _ q,a.upper _ (by omega)]
  apply g.law j x s (Nat.le_of_lt (dadPath a.active).2) (a.branch g q m l) k hi
  intro z b c
  rw [← a.pre _ q,← a.upper _ (by omega : h ≤ z)]
  exact eq _ b c

theorem legal (g : Mountain M p) : Mountain N p := by
  have pre (x) (l : x < p) := a.pre.flip.legal l (g.shorter (Nat.le_of_lt l))
  constructor
  · intro j x b
    rcases Nat.lt_or_eq_of_le b with v|v
    · exact (pre x v).canon j x (Nat.le_refl _)
    subst x;exact a.seamCanon g _
  intro j x y b m
  rcases Nat.lt_or_eq_of_le b with v|v
  · exact (pre y v).law j x y (Nat.le_refl _) m
  subst y
  rcases Nat.lt_or_eq_of_le (pathLimit m.1) with q|q
  · exact a.law g q m
  subst x;exact fun _ _ _ => Nat.le_refl _

#print axioms legal
end Seam
end IHMS2.Copies
