import IHMS2.InsertSeam

namespace IHMS2.Copies
open Columns Spine
variable {M N : Rows} {p s h x y j r d : Nat}

def roll (M : Rows) (h p r : Nat) : Rows := fun j x =>
  if x < r then M j x else word (drop M r) (p-r) h j (x-r)

theorem rollDrop (M : Rows) (h p r) :
    drop (roll M h p r) r = word (drop M r) (p-r) h := by
  funext j i
  simp [roll,drop,Nat.not_lt_of_ge (Nat.le_add_right r i)]

theorem rollPre (M : Rows) (h p r) : SameUntil M (roll M h p r) p := by
  intro i l j
  rw [roll]
  split
  · rfl
  next a =>
    rw [wordStart (by omega)]
    simp [drop,Nat.add_sub_of_le (Nat.le_of_not_lt a)]

theorem rollAt (m : Candidate M h p r) (j : Nat) :
    roll M h p r j p = if j < h then M j p else M j r := by
  obtain ⟨rp,a⟩ := m
  have fit := Nat.le_of_lt rp
  have b := Nat.sub_pos_of_lt rp
  have t := wordStep (Nat.ne_of_gt b) a j 0
  rw [Nat.add_zero] at t
  rw [roll,if_neg (Nat.not_lt_of_ge fit),t]
  simp only [rebase,liveZero,and_true,wordStart b,delta,drop,Nat.add_zero,Nat.add_sub_of_le fit]
  split
  next l =>
    have q := insideRank ((inDrop fit).mpr (a j l)) (memLast M j p) rp
    omega
  omega

theorem rolled (g : Mountain M p) (e : dad M h p = some s) (m : InR M h p s r) :
    Seam M (roll M h p r) p s h := by
  have can := g.canon h
  have q := m.1.candidate can e
  refine ⟨⟨(rollPre M h p r).flip,fun j l => by rw [rollAt q,if_pos l]⟩,e,?_⟩
  intro j l
  rw [rollAt q,if_neg (Nat.not_lt_of_ge l)]
  rcases Nat.eq_or_lt_of_le l with v|v
  · subst j;exact m.1.height can e
  exact m.2 j v

theorem isOutput (g : Mountain M p) (e : dad M h p = some s) (m : InR M h p s r)
    (k : Nat) :
    output M h p s r k = cols (roll M h p r) 0 (p+k*(p-r)) := by
  have fit := Nat.le_of_lt (m.1.candidate (g.canon h) e).1
  have eq : blockStream M h p s r = drop (roll M h p r) p := by
    rw [blockMatch (g.canon h) e m.1 (M:=M) ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩,
      ← rollDrop]
    funext j i
    simp [drop,← Nat.add_assoc,Nat.add_sub_of_le fit]
  rw [output,colsAdd,Nat.zero_add,eq,equalLen (rollPre M h p r)]
  simp [cols,drop]

theorem rolling (g : Mountain M p) (e : dad M h p = some s) (m : InR M h p s r) :
    Insert (roll M h p r) (roll M h p r) r (p-r) h := by
  have a := m.1.candidate (g.canon h) e
  have pos := Nat.sub_pos_of_lt a.1
  have rp := Nat.le_of_lt a.1
  have seam := rolled g e m
  have legal := seam.legal g
  have link : r ∈ path (roll M h p r) h p := by
    rw [seam.lowPath (Nat.le_refl _)];exact m.1.2
  have pair : dad (roll M h p r) h r = dad (roll M h p r) h p := by
    rw [seam.highDad (Nat.le_refl _),seam.pre.dadEq a.1];exact m.1.1
  refine ⟨pos,fun _ _ _ => rfl,fun _ _ => rfl,?_,?_,?_⟩
  · rwa [Nat.add_sub_of_le rp]
  · rw [Nat.add_sub_of_le rp]
    intro z n l
    rw [(show ChainPair (roll M h p r) h r p from ⟨link,pair⟩).rank (legal.canon h)]
    exact (noDip (legal.canon h) n l pair).1
  intro j x rx
  rw [Nat.add_sub_of_le rp,seam.pre _ a.1]
  have b : roll M h p r j (x+(p-r)) =
      word (drop M r) (p-r) h j (p-r+(x-r)) := by
    rw [roll,if_neg (by omega : ¬ x+(p-r) < r),show x+(p-r)-r=p-r+(x-r) by omega]
  rw [b,wordStep (Nat.ne_of_gt pos) a.2]
  have same : word (drop M r) (p-r) h j (x-r) = roll M h p r j x := by
    rw [← rollDrop];simp [drop,Nat.add_sub_of_le rx]
  have mem := inDrop (Y:=roll M h p r) (j:=j) rx
  rw [rollDrop] at mem
  by_cases low : j < h
  · simp [rebase,same,mem,low,seam.below _ low,delta,drop,Nat.add_sub_of_le rp]
  simp [rebase,same,low]

#print axioms isOutput
#print axioms rolling

theorem rollValid (g : Mountain M p) (e : dad M h p = some s) (m : InR M h p s r)
    (x : Nat) : Mountain (roll M h p r) x := by
  have a := rolling g e m
  have pd := a.pos
  have b := (rolled g e m).legal g
  have rp := (m.1.candidate (g.canon h) e).1
  have head : Mountain (roll M h p r) (r+(p-r)) := by rwa [Nat.add_sub_of_le (Nat.le_of_lt rp)]
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rcases (Nat.lt_or_ge p x).symm with l|l
    · exact b.shorter l
    have eq : x = x-(p-r)+(p-r) := by omega
    have old := ih (x-(p-r)) (by omega)
    exact eq.symm ▸ a.mountain (fun _ => rfl) head old

theorem copyLegal : CopyLegal := by
  intro M p h s r k g _ e pick
  have m := pickIn e pick
  rw [isOutput g e m]
  exact legalCols (fun x _ => rollValid g e m x)

theorem onlyNewTrials (tests : CopyTests)
    (f : Nat → Matrix) (a : ∀ i, Generated (f i)) :
    ¬ ∀ i j, i < j → MatLT (f j) (f i) :=
  fromCopies copyLegal tests f a

#print axioms rollValid
#print axioms copyLegal
#print axioms onlyNewTrials

end IHMS2.Copies
