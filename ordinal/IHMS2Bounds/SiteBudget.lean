import IHMS2Bounds.UniqueSite

namespace IHMS2.Certificate
open Columns Copies Spine
variable {M N Y : Rows} {L R T S : Matrix} {p n k i j b s r d t x y h u w m : Nat}

def budget (w p r : Nat) := (w-p-1)/(p-r)+1

theorem budgetSize (rp : r < p) (pw : p < w) :
    budget w p r ≤ w-p ∧ w ≤ p + budget w p r * (p-r) ∧
    p + budget w p r * (p-r) < w + (p-r) := by
  have d := Nat.sub_pos_of_lt rp
  have a := Nat.div_mul_le_self (w-p-1) (p-r)
  have b := Nat.lt_mul_div_succ (w-p-1) d
  rw [Nat.mul_comm] at b
  have := Nat.div_le_self (w-p-1) (p-r)
  unfold budget
  rw [Nat.succ_mul] at b ⊢
  omega

theorem budgetLength (rp : r < p) (pw : p < w) (Y : Rows) (h s) :
    let out := output Y h p s r (budget w p r)
    w ≤ out.length ∧ out.length < 2*w := by
  have := budgetSize rp pw
  simp only [output,List.length_append,colsSize]
  omega

theorem hitIff (l : p < T.length) (g : Mountain (tight (rows T) h p) p)
    (d : dad (tight (rows T) h p) h p = some s)
    (m : IsPicked (tight (rows T) h p) h p r) :
    Hit T p h ↔ ¬MatLT (output (tight (rows T) h p) h p s r (budget T.length p r)) T := by
  have o := unchanged (rows T) h p
  have f := pickIn d m
  have c := (f.1.candidate (g.canon h) d).original o
  have step (k) := Next.copy h s r (tightActive _ _ _) d m (k:=k)
  constructor
  · rintro ⟨k,S,st,hit⟩
    rw [st.unique (step k)] at hit
    have test := (boundedTest (h:=h) (n:=T.length-p) (cols (rows T) 0 p)
      (Nat.ne_of_gt (Nat.sub_pos_of_lt c.1)) c.2 (Nat.sub_pos_of_lt l)).1
    simp only [Covers,← programMatch (g.canon h) d f.1 o,
      targetMatch c.1 (Nat.le_of_lt l),rowsCols] at test
    exact test.mp ⟨k,hit⟩
  exact fun u => ⟨_,_,step _,u⟩

theorem noMatchAbove (a : Below n T) (l : p < T.length) (v : n < h) (f : r < p)
    (q : Match (rows T) h r p) : False := by
  have lt := insideRank (priorRows q.chain.1 v) (memLast _ _ _) f
  rw [atRow a l (Nat.le_refl n)] at lt
  omega

theorem siteBound (a : Below n T) (l : p < T.length) (q : Site (rows T) h s p) :
    h ≤ n :=
  Nat.le_of_not_gt (fun v => noMatchAbove a l v q.near.2.1 q.near.1)

#print axioms budgetLength
#print axioms hitIff
#print axioms siteBound
end IHMS2.Certificate
