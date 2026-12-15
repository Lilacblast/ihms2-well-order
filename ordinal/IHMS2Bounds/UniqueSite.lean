import IHMS2Bounds.IntrinsicStandard

namespace IHMS2.Certificate
open Columns Copies Spine
variable {M N Y : Rows} {L R T S : Matrix} {p n k i j b s r d t x y h u w m : Nat}

/-- A tight legal raise whose root fails to match all upper fields
already clears the target in the first new column. -/
theorem skipMismatched (l : p < T.length) (v : Mountain (rows T) p)
    (g : Mountain Y p) (o : Unchanged Y (rows T) h p)
    (inc : Y h p = rows T h p + 1) (d : dad Y h p = some s)
    (pick : IsPicked Y h p r) (bad : ¬TailEq (rows T) h s p) :
    MatLT T (output Y h p s r 1) := by
  have q := raisePair o inc g d
  obtain ⟨j,b,e,t⟩ := biggerTail v q bad
  obtain ⟨tail,w⟩ := splitTarget l
  obtain ⟨_,z⟩ := outputFirst g d pick (k:=1) (by decide)
  have c : ColLT (fun j => rows T j p)
      (rootCopy h (fun i => Y i p) (fun i => Y i r)) := by
    have a := rootColumn o g d (pickIn d pick)
    refine ⟨j,?_,by rw [a,if_neg (by omega)]; exact t⟩
    intro i f
    rw [a];split
    · rfl
    rcases Nat.eq_or_lt_of_le (show h ≤ i by omega) with u|u
    · subst i;exact (q.rank (v.canon _)).symm
    exact (e i u f).symm
  rw [z,equalLen o.pre]
  conv => lhs;rw [w]
  exact (samePre _).mpr (.first c)

theorem siteUnique (a : Site M h s p) (b : Site M j r p) : h = j ∧ s = r := by
  have u : h = j := by
    rcases Nat.lt_trichotomy h j with t|t|t
    · exact False.elim (b.free h t s a.near.2.1 a.near.1)
    · exact t
    exact False.elim (a.free j t r b.near.2.1 b.near.1)
  subst j
  exact ⟨rfl,Nat.le_antisymm (b.near.2.2 _ a.near.1 a.near.2.1)
    (a.near.2.2 _ b.near.1 b.near.2.1)⟩

theorem tightPrefix (o : Unchanged Y M h p) (inc : Y h p = M h p + 1)
    (z : ∀ j, h < j → Y j p = 0) : SameUntil (tight M h p) Y (p+1) := by
  intro x l j
  rcases Nat.lt_or_eq_of_le (show x ≤ p by omega) with v|v
  · exact ((unchanged M h p).pre x v j).trans (o.pre x v j).symm
  subst x
  rcases Nat.lt_trichotomy j h with v|v|v
  · exact ((unchanged M h p).below j v).trans (o.below j v).symm
  · subst j;simp [tight,inc]
  exact ((tightActive M h p).2 j v).trans (z j v).symm

def Hit (T : Matrix) (p h : Nat) :=
  ∃ k S, Next (tight (rows T) h p) p k S ∧ ¬MatLT S T

theorem passIff (l : p < T.length) (v : Mountain (rows T) p) :
    Pass T p ↔ ∀ h s, Site (rows T) h s p → Hit T p h := by
  constructor
  · intro a h s q
    exact a _ h (q.legal v) (unchanged _ _ _) (by simp [tight]) (tightActive _ _ _).2
  intro a Y h g o inc z
  have act : Active h (fun j => Y j p) := ⟨by simp;omega,z⟩
  obtain ⟨s,d⟩ := posDad g act.1
  by_cases eq : TailEq (rows T) h s p
  · have q := raiseSite o inc g d eq
    obtain ⟨k,S,b,t⟩ := a h s q
    exact ⟨k,S,b.transfer (q.legal v) (tightPrefix o inc z),t⟩
  obtain ⟨r,m⟩ := pickExists (g.canon _) act.1
  exact ⟨1,_,.copy _ _ _ act d m,matAsym (skipMismatched l v g o inc d m eq)⟩

theorem testsSites (g : Legal T) :
    Tests T ↔ ∀ p, p < T.length → ∀ h s, Site (rows T) h s p → Hit T p h := by
  constructor
  · exact fun t p l => (passIff l (g _ l)).mp (fun Y h => t Y p h l)
  exact fun a Y p h l => (passIff l (g _ l)).mpr (a p l) Y h

#print axioms siteUnique
#print axioms skipMismatched
#print axioms testsSites
end IHMS2.Certificate
