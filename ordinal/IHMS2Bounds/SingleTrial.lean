import IHMS2Bounds.FindSite

namespace IHMS2.Certificate
open Columns Copies Spine
variable {M N Y : Rows} {L R T S : Matrix} {p n k i j b s r d t x y h u w m : Nat}
open Engine
variable {a : Data}

/-- The extra coordinate is needed for a rise immediately above the target. -/
theorem tightFits (f : Fits M w n) (l : p < w) (b : h ≤ n) :
    Fits (tight M h p) (p+1) (n+1) := by
  intro x u j v
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ u) with z|z
  · exact ((unchanged M h p).pre x z j).trans (f x (by omega) j (by omega))
  subst x;exact (tightActive _ _ _).2 j (by omega)

def trySite (M : Rows) (n w p h s : Nat) (target : Vec) : Bool :=
  let Y := tight M h p
  let rs := roots Y (n+1) h p s
  match selectRoot Y (n+1) h p s rs with
  | none => false
  | some r =>
    let k := budget w p r
    !vLT (block (n+1) (connectBlocks Y h p s r k)) target

def tryColumn (M : Rows) (n w : Nat) (target : Vec) (p : Nat) : Bool :=
  match seek M n p with
  | none => true
  | some (h,s) => trySite M n w p h s target

theorem trySiteIff (b : Below n T) (l : p < T.length)
    (g : Mountain (rows T) p) (q : Site (rows T) h s p) :
    trySite (rows T) n T.length p h s (block (n+1) T) = true ↔ Hit T p h := by
  have u := siteBound b l q
  have f := tightFits (belowRows b) l u
  have v := q.legal g
  have e := tightDad g q.near
  obtain ⟨r,chosen,m⟩ := selectCorrect f v (by omega : h < n+1) e
  have t := pathLimit (pickIn e m).1.2
  have a : Below (n+1) T := fun c y j z => b c y j (by omega)
  simp only [trySite,chosen,Bool.not_eq_true',Bool.eq_false_iff]
  rw [Ne,flatSign (connectFits f (by omega) t s _) a,connectEq t,hitIff l v e m]

theorem tryColumnIff (b : Below n T) (l : p < T.length) (g : Mountain (rows T) p) :
    tryColumn (rows T) n T.length (block (n+1) T) p = true ↔ Pass T p := by
  rw [passIff l g,tryColumn]
  cases e : seek (rows T) n p with
  | none =>
    refine iff_of_true rfl ?_
    intro h s q
    have t := (seekIff b l).mpr q
    rw [e] at t;contradiction
  | some z =>
    obtain ⟨h,s⟩ := z
    have q := (seekIff b l).mp e
    simp only [trySiteIff b l g q]
    exact ⟨fun u _ _ y => (siteUnique q y).1 ▸ u,fun f => f h s q⟩

def failure (a : Data) : Option Nat :=
  let T := Engine.read a
  let n := width a
  let target := block (n+1) T
  (List.range T.length).find? fun p => !tryColumn (rows T) n T.length target p

theorem failureNone (g : Legal (Engine.read a)) :
    failure a = none ↔ Tests (Engine.read a) := by
  simp only [failure,List.find?_eq_none,List.mem_range,Bool.not_eq_true',Bool.not_eq_false]
  constructor
  · intro t Y p h l
    exact (tryColumnIff (readBelow a) l (g _ l)).mp (t p l) Y h
  intro t p l
  exact (tryColumnIff (readBelow a) l (g _ l)).mpr (fun Y h => t Y p h l)

#print axioms tightFits
#print axioms trySiteIff
#print axioms tryColumnIff
#print axioms failureNone
end IHMS2.Certificate
