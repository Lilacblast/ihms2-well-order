import IHMS2.RootLabel

namespace IHMS2.Real
open Supply Marked Copies Link Cell

variable {P Q R : Site} {T : Canvas} {x y z w h i k j m n : Nat} {a b : Rank} {A : Group}

def Child (h : Nat) (P Q : Site) :=
  ∃ x, P.on h x ∧ Edge (cols P.T) h P.r x ∧ Draw h (P.atPos x) Q

theorem Draw.key (d : Draw h (P.atPos x) Q) :
    cols P.T h x = cols Q.T h Q.r := by
  unfold cols;rw [← d.column (Nat.le_refl _ )];rfl

theorem edgeExit (e : Edge (cols P.T) h P.r x) (l : x < P.E.n) : P.exit h x := by
  refine ⟨e.2.1,l,e.1,?_⟩
  intro v t a b
  exact False.elim (Nat.ne_of_gt a (e.2.2 v ⟨t,Nat.le_of_lt a⟩ b))

theorem Site.exit.same (e : P.exit h x) (n : cols P.T h x = cols P.T h P.r) :
    SameLevel (cols P.T) h P.r x := by
  refine ⟨e.2.2.1,n.symm,?_⟩
  intro z q l
  rcases Nat.eq_or_lt_of_le l with rfl|l
  · exact Nat.le_refl _
  rcases Nat.eq_or_lt_of_le (pathLimit q) with rfl|d
  · exact Nat.le_of_eq n.symm
  exact Nat.le_of_lt (e.2.2.2 z q l d)

theorem Site.exit.firstPoint (e : P.exit h x) (v : Point h P x) : Entry h P x := by
  refine ⟨v,?_⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y g
  obtain ⟨u,l,r⟩ := inPrev.mp g
  exact Nat.ne_of_lt (e.2.2.2 _ r u.1 l) u.2.2.1.2.1

theorem Laws.tail (l : Laws h P) (s : SameLevel (cols P.T) h P.r x) (onX : P.on h x)
    (hi : h < j) (eq : ∀ t, h < t → t < j → P.T t P.r = P.T t x) :
    ¬ earlierCell (P.T j P.r) (P.T j x) := by
  obtain ⟨u,f,w⟩ := (l.both (renderLt (P.T j P.r) (P.T j x))).get
  intro small
  apply f.tail (Band.root onX.self) ⟨onX,s.2.2⟩ (by rw [keyPaint];exact s) j hi _ (w.mpr small)
  intro t ht tj
  unfold paint;rw [eq t ht tj]

theorem atHeight (d : Level h P) (q : Draw h (P.atPos x) Q) (w : P.E.m = m)
    (p : 0 < cols P.T h P.r) (l : Laws h P)
    (e : P.exit h x) (same : cols P.T h x = cols P.T h P.r) :
    Step h P Q ∨ smaller (label m Q) (label m P) := by
  have onX := e.on d.geo.first.2.2
  have s := e.same same
  by_cases t : ∀ j, h < j → P.T j P.r = P.T j x
  · exact .inl ⟨d,x,e.firstPoint ⟨e.1,onX,s,t⟩,q⟩
  have ex : ∃ j, h < j ∧ P.T j P.r ≠ P.T j x := by
    apply Classical.byContradiction;intro n
    exact t fun j z => Classical.byContradiction fun k => n ⟨j,z,k⟩
  obtain ⟨j,⟨hj,ne⟩,mn⟩ := leastWitness ex
  have beforeEq : ∀ t, h < t → t < j → P.T t P.r = P.T t x := fun i b c =>
    Classical.byContradiction fun no => Nat.not_lt_of_le (mn i ⟨b,no⟩) c
  have lf := l.tail s onX hj beforeEq
  right;apply labelLess (j:=j) q.1.geo d.geo (q.width.trans w) w
  · intro i g
    rcases Nat.lt_trichotomy i h with b|rfl|b
    · exact (q.1.geo.base b).trans (d.geo.base b).symm
    · exact (q.column (Nat.le_refl _)).trans (sameNum s p).symm
    exact (q.column (Nat.le_of_lt b)).trans (beforeEq i b g).symm
  rw [q.column (Nat.le_of_lt hj)]
  exact alphabet.rev.mp (fun r => r.elim ne lf)

theorem underHeight (d : Level h P) (q : Draw h (P.atPos x) Q) (w : P.E.m = m)
    (p : 0 < cols P.T h P.r) (lt : cols P.T h x < cols P.T h P.r) :
    smaller (label m Q) (label m P) := by
  apply labelLess (j:=h) q.1.geo d.geo (q.width.trans w) w
  · intro i v;exact (q.1.geo.base v).trans (d.geo.base v).symm
  obtain ⟨n,e⟩ := byNumber p
  rw [q.column (Nat.le_refl _),Real.column,e]
  unfold cols at lt;rw [e] at lt
  cases c : P.T h x <;> simp_all only [earlierCell, c] <;> omega

theorem notHigher (d : Level h P) (q : Draw h (P.atPos x) Q) (w : P.E.m = m)
    (p : 0 < cols P.T h P.r) (l : Laws h P) (e : P.exit h x)
    (u : cols P.T h x ≤ cols P.T h P.r) :
    Step h P Q ∨ smaller (label m Q) (label m P) := by
  rcases Nat.lt_or_eq_of_le u with t|t
  · exact .inr (underHeight d q w p t)
  exact atHeight d q w p l e t

#print axioms notHigher
end IHMS2.Real
