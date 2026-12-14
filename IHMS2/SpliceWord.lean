import IHMS2.PointerOrder

namespace IHMS2.Copies
open Columns Spine
variable {Y M N : Rows} {p r s h x j w : Nat}

def splice (Y : Rows) (h p r : Nat) (M : Rows) : Rows := fun j x =>
  if x < p then Y j x else rebase (drop M r) (p-r) h (drop M r) j (x-p)

theorem splicePre (Y M : Rows) (h p r) : SameUntil (splice Y h p r M) Y p :=
  fun _ l _ => if_pos l

theorem spliceDrop (Y M : Rows) (h p r) :
    drop (splice Y h p r M) p = rebase (drop M r) (p-r) h (drop M r) := by
  funext j i
  simp [splice,drop,Nat.not_lt_of_ge (Nat.le_add_right p i)]

theorem joinAt (a : Candidate Y h p r) (orig : Unchanged Y M h p) (j : Nat) :
    splice Y h p r M j p = if j < h then Y j p else Y j r := by
  have lp := Nat.le_of_lt a.1
  have form : splice Y h p r M j p =
      rebase (drop M r) (p-r) h (drop M r) j 0 := by simp [splice]
  rw [form]
  simp only [rebase,liveZero,and_true,delta,drop,Nat.add_zero,Nat.add_sub_of_le lp,
    ← orig.pre _ a.1]
  split
  next l =>
    have hi := insideRank ((inDrop lp).mpr (a.2 j l)) (memLast Y j p) a.1
    rw [← orig.below _ l];omega
  omega

theorem joinSeam (g : Mountain Y p) (e : dad Y h p = some s) (m : InR Y h p s r)
    (orig : Unchanged Y M h p) : Seam Y (splice Y h p r M) p s h := by
  have a := m.1.candidate (g.canon h) e
  refine ⟨⟨splicePre _ _ _ _ _,fun j l => by rw [joinAt a orig,if_pos l]⟩,e,?_⟩
  intro j l
  rw [joinAt a orig,if_neg (Nat.not_lt_of_ge l)]
  rcases Nat.eq_or_lt_of_le l with v|v
  · subst j;exact m.1.height (g.canon h) e
  exact m.2 j v

theorem joinInsert (g : Mountain Y p) (e : dad Y h p = some s) (m : InR Y h p s r)
    (orig : Unchanged Y M h p) : Insert M (splice Y h p r M) r (p-r) h := by
  have l := (m.1.candidate (g.canon h) e).1
  have q := Nat.le_of_lt l
  have se := joinSeam g e m orig
  have gg := se.legal g
  have same (x) (t : x < p) (j) : M j x = splice Y h p r M j x :=
    (orig.pre _ t _).symm.trans (se.pre _ t _).symm
  have link : r ∈ path (splice Y h p r M) h p := by
    rw [se.lowPath (Nat.le_refl _)];exact m.1.2
  have pair : dad (splice Y h p r M) h r = dad (splice Y h p r M) h p := by
    rw [se.highDad (Nat.le_refl _),se.pre.dadEq l];exact m.1.1
  refine ⟨Nat.sub_pos_of_lt l,fun _ t => same _ (Nat.lt_trans t l),fun _ _ => same r l _,?_,?_,?_⟩
  · rwa [Nat.add_sub_of_le q]
  · rw [Nat.add_sub_of_le q]
    intro z a b
    rw [(show ChainPair (splice Y h p r M) h r p from ⟨link,pair⟩).rank (gg.canon h)]
    exact (noDip (gg.canon h) a b pair).1
  intro j x b
  have v := inDrop (Y:=M) (j:=j) b
  have f : splice Y h p r M j (x+(p-r)) =
      rebase (drop M r) (p-r) h (drop M r) j (x-r) := by
    rw [splice, if_neg (by omega : ¬x+(p-r)<p),show x+(p-r)-p=x-r by omega]
  rw [f,Nat.add_sub_of_le q]
  by_cases low : j < h
  · simp [rebase,v,low,se.below _ low,orig.below _ low,delta,drop,
      Nat.add_sub_of_le q,Nat.add_sub_of_le b]
  simp [rebase,low,drop,Nat.add_sub_of_le b]

theorem spliceValid (g : Mountain Y p) (e : dad Y h p = some s) (m : InR Y h p s r)
    (orig : Unchanged Y M h p) (base : Mountain M x) :
    Mountain (splice Y h p r M) (x+(p-r)) := by
  have l := (m.1.candidate (g.canon h) e).1
  have se := joinSeam g e m orig
  apply (joinInsert g e m orig).mountain _ _ base
  · exact fun _ => (orig.pre _ l _).symm.trans (se.pre _ l _).symm
  rw [Nat.add_sub_of_le (Nat.le_of_lt l)]
  exact se.legal g

theorem spliceTrace (g : Mountain Y p) (e : dad Y h p = some s) (m : InR Y h p s r)
    (orig : Unchanged Y M h p) :
    trace (splice Y h p r M) p = trace M r := by
  have a := (joinInsert g e m orig).traceBase
  rwa [Nat.add_sub_of_le (Nat.le_of_lt (m.1.candidate (g.canon h) e).1)] at a

#print axioms spliceValid
#print axioms spliceTrace
end IHMS2.Copies
