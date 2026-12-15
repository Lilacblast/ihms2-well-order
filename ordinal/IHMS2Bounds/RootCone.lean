import IHMS2Bounds.EpsilonRows

namespace IHMS2.Hill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

theorem clearUp (g : Mountain M p) (z : M j p = 0) (l : j ≤ h) :
    M h p = 0 := by
  rw [g.canon h p (Nat.le_refl _)]
  cases e : dad M h p with
  | none => rfl
  | some r =>
    have a := dadPath e
    have b := insideRank (priorRows a.1 (Nat.succ_le_succ l)) (memLast _ _ _) a.2
    omega

theorem lowEntry (g : Mountain M x) (j : Nat) :
    ∃ u, u ∈ path M (j+1) x ∧ M j u = 0 ∧ FirstAt M (j+1) u := by
  obtain ⟨u,a,l⟩ := leastWitness (p:=fun u => u ∈ path M (j+1) x) ⟨x,memLast _ _ _⟩
  refine ⟨u,a,?_,fun y d q => (Nat.not_le_of_lt q) (l y (transit d.chain.1 a))⟩
  rw [g.canon j u (pathLimit a)]
  cases e : dad M j u with
  | none => rfl
  | some r =>
    have b := dadPath e
    exact False.elim ((Nat.not_le_of_lt b.2) (l r (transit b.1 a)))

theorem rootBound {f : Nat → Nat} (a : Source (rows A) A.length f)
    (l : x < A.length) (z : rows A h x = 0) :
    ¬ ConeLT (rows A) h f 0 x := by
  have ini := starts a.mountain
  induction h generalizing x with
  | zero =>
    apply a.ordered _ l
    exact ⟨⟨by simp [path],(dadWhenZero (ini 0)).trans (dadWhenZero z).symm⟩,
      fun j _ => (ini j).trans (clearUp (a.mountain _ l) z (Nat.zero_le j)).symm⟩
  | succ j ih =>
    obtain ⟨u,m,v,b⟩ := lowEntry (a.mountain _ l) j
    have uw := Nat.lt_of_le_of_lt (pathLimit m) l
    have up {i : Nat} (il : j+1 ≤ i) := clearUp (a.mountain _ uw) v (by omega : j ≤ i)
    have d : Match (rows A) (j+1) u x :=
      ⟨⟨m,(dadWhenZero (up (Nat.le_refl _))).trans (dadWhenZero z).symm⟩,
       fun i il => (up (by omega)).trans (clearUp (a.mountain _ l) z (by omega : j+1 ≤ i)).symm⟩
    intro q
    have y := (coneBetween q u).resolve_right (firstBound a _ _ l _ d b)
    apply ih uw v
    apply (localBridge (Nat.le_succ j) _).mp y
    intro i lo hi
    have : i = j := by omega
    subst i
    simp [drop,ini,v]

theorem shiftedRootBound {f : Nat → Nat} (a : Source (rows A) A.length f)
    (l : x < A.length) (z : rows A h x = 0) :
    ¬ MatLT (cols (raised h (anchor (rows A) x) (rows A)) 0 (f 0))
      (cols (drop (rows A) x) 0 (f x)) := by
  have root := rootBound a l z
  have first : Common (anchor (rows A) x) h (drop (rows A) 0) :=
    fun j _ => by simp [drop,starts a.mountain]
  have other : Common (anchor (rows A) x) h (drop (rows A) x) :=
    fun j _ => by simp [drop,anchor]
  rw [ConeLT,localDict,← commonBase first other,targetEq] at root
  have eq : drop (rows A) 0 = rows A := by funext j i; simp [drop]
  rwa [eq] at root

#print axioms rootBound
#print axioms shiftedRootBound

end IHMS2.Hill
