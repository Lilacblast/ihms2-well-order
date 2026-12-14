import IHMS2.LocalParents

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

structure Peer (M : Rows) (h q u : Nat) : Prop where
  dadEq : dad M h q = dad M h u
  upper : TailEq M h q u

theorem Match.peer (m : Match M h q u) : Peer M h q u := ⟨m.chain.2,m.tail⟩

theorem Peer.flip (m : Peer M h q u) : Peer M h u q :=
  ⟨m.dadEq.symm,fun i l => (m.upper i l).symm⟩

theorem Peer.join (a : Peer M h q u) (b : Peer M h u x) : Peer M h q x :=
  ⟨a.dadEq.trans b.dadEq,fun i l => (a.upper i l).trans (b.upper i l)⟩

theorem Peer.ptr (m : Peer M h q u) (le : h ≤ j) :
    Copies.ptr M j q = Copies.ptr M j u := by
  have e := pastHigher (sharedPast m.dadEq) (k:=j+1) (by omega) (fun i l _ => m.upper i l)
  exact congrArg (fun t => indexOf t.getLast?) e

theorem gateExternal (v : 0 < n) (high : Loses (trace M u) (gate (trace M u) n h)) :
    ptr M h (u+n) ≤ u := by
  obtain ⟨i,j,e,l⟩ := high
  by_cases b : BeforeCell i j n h
  · exact False.elim (apart _ _ l ((gateBefore _ _ _).cell b))
  by_cases a : BeforeCell n h i j
  · rw [gateLater a] at l;exact False.elim (traceMin _ _ _ _ l)
  unfold BeforeCell at a b
  obtain rfl : i = n := by omega
  obtain rfl : j = h := by omega
  rw [gateAt,trace,if_neg (by omega)] at l
  unfold edge at l
  split at l
  · assumption
  simp [lt] at l

theorem replicaPair (v : 0 < n) (m : Match M h q (q+n)) (a : Peer M h q u)
    (low : ¬Loses (trace M u) (trace M q)) (high : Loses (trace M u) (gate (trace M q) n h)) :
    ChainPair M h u (u+n) := by
  obtain ⟨before,same,le⟩ := gateInside low high
  have path : u ∈ Copies.path M h (u+n) :=
    segmentPath (i:=0) before (Nat.le_refl _) m.chain.1
  rw [same] at high
  have l := gateExternal v high
  have k := ptrOfPair m.chain (Nat.le_refl _)
  rw [traceExternal v l,traceExternal v k,lt] at le
  have t : ptr M h (q+n) = ptr M h u := ((m.peer.flip).join a).ptr (Nat.le_refl _)
  exact ⟨path,indexInj (Nat.le_antisymm (by omega : ptr M h u ≤ ptr M h (u+n))
    (ptrExternal path l))⟩

theorem equalTail (g : ∀ i, Mountain M i) (v : 0 < n) (m : Match M h q (q+n))
    (a : Peer M h q u) (b : ChainPair M h u (u+n))
    (same : EarlierCode (trace M q) (trace M u) n h)
    (low : ¬Loses (trace M u) (trace M q)) :
    ∀ j, h ≤ j → ptr M j (q+n) = ptr M j (u+n) := by
  have dad0 := m.chain.2.symm.trans (a.dadEq.trans b.2)
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro l
    rcases Nat.lt_or_eq_of_le l with hlt|hEq
    · have old (i) (l : h ≤ i) (t : i < j) := ptrDigit (g _) (g _) (ih i t l)
      have before : EarlierCode (trace M q) (trace M u) n j := by
        refine ⟨same.1,?_⟩
        intro k bnd
        rcases Nat.lt_or_ge k h with u1|u1
        · exact same.2 _ u1
        rw [traceExternal v (ptrOfPair m.chain u1),traceExternal v (ptrOfPair b u1),ih k bnd u1]
      have a1 : M j (u+n) ≤ M j (q+n) := by
        rw [← m.tail j hlt,a.upper j hlt]
        apply (g (u+n)).law h _ _ (Nat.le_refl _) b j hlt
        intro k t z
        rw [← a.upper k t,m.tail k t,old _ (by omega) z]
      have e := pastHigher (sharedPast dad0) (k:=j) hlt (fun i l t => old i (by omega) t)
      refine Nat.le_antisymm (Nat.le_of_not_gt fun lt => low ⟨n,j,before.rev,?_⟩)
        (ptrOfLower e.symm a1)
      rw [traceExternal v (ptrOfPair m.chain l),traceExternal v (ptrOfPair b l)]
      exact lt
    subst j;exact congrArg indexOf dad0

theorem replicaEnd (g : ∀ i, Mountain M i) (v : 0 < n) (m : Match M h q (q+n))
    (a : Peer M h q u) (low : ¬Loses (trace M u) (trace M q))
    (high : Loses (trace M u) (gate (trace M q) n h)) :
    Match M h u (u+n) ∧ Twin (trace M q) (trace M u) (n+1) := by
  have b := replicaPair v m a low high
  have e := (gateInside low high).1
  have t := equalTail g v m a b e low
  refine ⟨⟨b,?_⟩,?_⟩
  · intro j l
    rw [← a.upper _ l,m.tail _ l,ptrDigit (g _) (g _) (t j (Nat.le_of_lt l))]
  intro i l j
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with x|x
  · exact e.1 _ x _
  subst i
  rcases Nat.lt_or_ge j h with u1|u1
  · exact e.2 _ u1
  rw [traceExternal v (ptrOfPair m.chain u1),traceExternal v (ptrOfPair b u1),t _ u1]

#print axioms replicaPair
#print axioms replicaEnd
end IHMS2.Copies
