import IHMS2Bounds.SiteBudget
import IHMS2.ArrayWell

namespace IHMS2.Certificate
open Columns Copies Spine
variable {M N Y : Rows} {L R T S : Matrix} {p n k i j b s r d t x y h u w m : Nat}
open Engine
variable {a : Data}

def matchesAt (M : Rows) (n p h r : Nat) :=
  (parent M h r == parent M h p) && (slice M n h r == slice M n h p)

def nearestAt (M : Rows) (n p h : Nat) :=
  (ancestry M h p).tail.find? (matchesAt M n p h)

def seek (M : Rows) (n p : Nat) :=
  (List.range (n+1)).findSome? fun h => (nearestAt M n p h).map (Prod.mk h)

theorem matchTest (f : Fits M w n) (l : p < w) :
    r ∈ (ancestry M h p).tail ∧ matchesAt M n p h r = true ↔
    Match M h r p ∧ r < p := by
  rw [pastWalk,List.mem_reverse,pastMem,matchesAt,Bool.and_eq_true,beq_iff_eq,
    beq_iff_eq,parentEq,parentEq]
  constructor
  · rintro ⟨⟨v,t⟩,e,u⟩
    exact ⟨⟨⟨v,e⟩,(sliceEq f (Nat.lt_trans t l) l).mp u⟩,t⟩
  rintro ⟨q,t⟩
  exact ⟨⟨q.chain.1,t⟩,q.chain.2,(sliceEq f (Nat.lt_trans t l) l).mpr q.tail⟩

theorem nearestNone (f : Fits M w n) (l : p < w) :
    nearestAt M n p h = none ↔ ∀ r, r < p → ¬Match M h r p := by
  rw [nearestAt,List.find?_eq_none]
  constructor
  · intro e r t q
    obtain ⟨b,d⟩ := (matchTest f l).mpr ⟨q,t⟩
    exact e _ b d
  intro a r v e
  obtain ⟨q,t⟩ := (matchTest f l).mp ⟨v,e⟩
  exact a _ t q

theorem nearestSome (f : Fits M w n) (l : p < w) (v : nearestAt M n p h = some s) :
    Nearest M h s p := by
  unfold nearestAt at v
  obtain ⟨q,t⟩ := (matchTest f l).mp ⟨List.mem_of_find?_eq_some v,List.find?_some v⟩
  refine ⟨q,t,?_⟩
  intro r m b
  obtain ⟨i,g⟩ := (matchTest f l).mpr ⟨m,b⟩
  obtain ⟨_,xs,ys,e,k⟩ := List.find?_eq_some_iff_append.mp v
  have pw : (ancestry M h p).tail.Pairwise (· > ·) := by
    rw [ancestryEq]
    exact (List.pairwise_reverse.mpr (ordered M h p)).tail
  rw [e,List.mem_append,List.mem_cons] at i
  rw [e,List.pairwise_append,List.pairwise_cons] at pw
  rcases i with a|a|a
  · have := k r a;simp [g] at this
  · omega
  exact Nat.le_of_lt (pw.2.1.1 _ a)

theorem seekSome (f : Fits M w n) (l : p < w) (q : seek M n p = some (h,s)) :
    Site M h s p := by
  obtain ⟨xs,b,ys,e,hit,miss⟩ := List.findSome?_eq_some_iff.mp q
  obtain ⟨x,d,z⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
  have a : b ∈ List.range (n+1) := by rw [e];simp
  have bl := List.mem_range.mp a
  have pw := List.pairwise_lt_range (n:=n+1)
  rw [e,List.pairwise_append,List.pairwise_cons] at pw
  refine ⟨nearestSome f l d,?_⟩
  intro j v
  have y := List.mem_range.mpr (by omega : j < n+1)
  rw [e,List.mem_append,List.mem_cons] at y
  have mem := y.resolve_right (fun t => t.elim (Nat.ne_of_lt v)
    (fun u => Nat.lt_asymm v (pw.2.1.1 _ u)))
  apply (nearestNone f l).mp
  simpa using miss _ mem

theorem seekIff (b : Below n T) (l : p < T.length) :
    seek (rows T) n p = some (h,s) ↔ Site (rows T) h s p := by
  have a := belowRows b
  refine ⟨seekSome a l,?_⟩
  intro t
  cases q : seek (rows T) n p with
  | none =>
    have u := List.findSome?_eq_none_iff.mp q h (List.mem_range.mpr
      (Nat.lt_succ_of_le (siteBound b l t)))
    have v : nearestAt (rows T) n p h = none := by simpa using u
    exact False.elim (((nearestNone a l).mp v) s t.near.2.1 t.near.1)
  | some z =>
    obtain ⟨j,r⟩ := z
    obtain ⟨rfl,rfl⟩ := siteUnique (seekSome a l q) t
    rfl

#print axioms nearestSome
#print axioms seekSome
#print axioms seekIff
end IHMS2.Certificate
