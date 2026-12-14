import IHMS2.ReplicaEnd

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

theorem Twin.path (t : Twin (trace M u) (trace M q) (n+1)) (j)
    (a : u+i ∈ Copies.path M j (u+n)) : q+i ∈ Copies.path M j (q+n) :=
  segmentPath (h:=j) ⟨fun _ l k => t _ (by omega) k,fun _ _ => t n (by omega) _⟩
    (Nat.le_refl _) a

theorem Twin.dads (t : Twin (trace M u) (trace M q) (n+1)) (b : 0 < i) (l : i ≤ n)
    (a : dad M j (u+i) = dad M j (u+n)) :
    dad M j (q+i) = dad M j (q+n) := by
  have nz : 0 < n := by omega
  have eq : trace M u j i = trace M u j n := by
    simp only [trace,if_neg (Nat.ne_of_gt b),if_neg (Nat.ne_of_gt nz),ptr,a]
  rw [t i (by omega),t n (by omega)] at eq
  simp only [trace,if_neg (Nat.ne_of_gt b),if_neg (Nat.ne_of_gt nz)] at eq
  exact indexInj ((edgeSign _ _ _).1.mp eq)

theorem replicaNearest (g : Mountain M (q+n)) (a : Nearest M h q (q+n))
    (m : Match M h u (u+n)) (t : Twin (trace M u) (trace M q) (n+1)) :
    Nearest M h u (u+n) := by
  have l := a.2.1
  refine ⟨m,by omega,?_⟩
  intro z pair zp
  apply Nat.le_of_not_gt
  intro uz
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt uz)
  have b : ChainPair M h (q+i) (q+n) :=
    ⟨t.path _ pair.chain.1,t.dads (by omega) (by omega) pair.chain.2⟩
  have y := a.2.2 _ (Match.between g a.1 b.1 (by omega) (b.rank (g.canon h))) (by omega)
  omega

theorem replicaFree (g : ∀ i, Mountain M i) (a : Site M h q (q+n))
    (m : Match M h u (u+n)) (t : Twin (trace M u) (trace M q) (n+1)) :
    FreeAt M h (u+n) := by
  intro j low z zp pair
  have l := a.near.2.1
  have inside : u ∈ past M h z := by
    rw [(peers pair low).1]
    exact pastMem.mpr ⟨m.chain.1,by omega⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (pastMem.mp inside).2)
  have b := (pastMem.mp inside).2
  have transfer (k) (fit : j ≤ k) : dad M k (q+i) = dad M k (q+n) := by
    apply t.dads (by omega) (by omega)
    rcases Nat.lt_or_eq_of_le fit with v|v
    · exact (peers pair v).2.1
    subst k;exact pair.chain.2
  have obs : Obstacle M h (q+n) j (q+i) :=
    ⟨low,by omega,⟨t.path _ pair.chain.1,transfer _ (Nat.le_refl _)⟩,
      fun k l _ => ptrDigit (g _) (g _) (congrArg indexOf (transfer k (Nat.le_of_lt l)))⟩
  exact a.free j low (q+i) obs.early (Obstacle.profile (g _) a.near obs)

theorem barAdd (M : Rows) (h s n) : bar M h s (s+n) = gate (trace M s) n h := by simp [bar]

theorem replicaSite (g : ∀ i, Mountain M i) (a : Site M h q (q+n)) (b : Peer M h q u)
    (low : ¬Loses (trace M u) (trace M q)) (high : Loses (trace M u) (bar M h q (q+n))) :
    Site M h u (u+n) ∧ bar M h q (q+n) = bar M h u (u+n) ∧
      Twin (trace M q) (trace M u) (n+1) := by
  have l := a.near.2.1
  rw [barAdd] at high
  obtain ⟨m,t⟩ := replicaEnd g (by omega) a.near.1 b low high
  refine ⟨⟨replicaNearest (g _) a.near m t.flip,replicaFree g a m t.flip⟩,?_,t⟩
  rw [barAdd,barAdd]
  exact (gateInside low high).2.1

#print axioms replicaNearest
#print axioms replicaFree
#print axioms replicaSite
end IHMS2.Copies
