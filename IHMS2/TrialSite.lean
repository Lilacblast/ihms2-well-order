import IHMS2.GateChoice

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

theorem Unchanged.lowerDad (o : Unchanged Y M h p) (l : j < h) :
    dad Y j p = dad M j p := by
  have a : Unchanged Y M (j+1) p := ⟨o.pre,fun _ b => o.below _ (by omega)⟩
  unfold dad;rw [a.line]

theorem raiseFree (o : Unchanged Y M h p) (inc : Y h p = M h p + 1)
    (g : Mountain Y p) : FreeAt M h p := by
  intro j l u up m
  have a : Unchanged Y M j p := ⟨o.pre,fun _ b => o.below _ (by omega)⟩
  have old : ChainPair Y j u p := by
    unfold ChainPair;rw [a.line,o.pre.dadEq up,o.lowerDad l];exact m.chain
  have b := g.law j u p (Nat.le_refl _) old h l (fun i v w => by
    rw [o.pre _ up,o.below _ w,m.tail _ v])
  rw [o.pre _ up,inc,m.tail _ l] at b
  omega

theorem raisePair (o : Unchanged Y M h p) (inc : Y h p = M h p + 1)
    (g : Mountain Y p) (e : dad Y h p = some s) : ChainPair M h s p := by
  have b := joinSeam g e (ordinaryRoot e) o
  have l := (dadPath e).2
  have a : Unchanged (splice Y h p s M) M (h+1) p := by
    refine ⟨fun _ lt j => (b.pre _ lt _).trans (o.pre _ lt _),?_⟩
    intro j t
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ t) with v|v
    · rw [b.below _ v,o.below _ v]
    subst j;rw [b.upper _ (Nat.le_refl _)]
    exact Nat.add_right_cancel ((zeroDelta (g.canon h) e (ordinaryRoot e).1).symm.trans inc)
  refine ⟨by rw [← o.line];exact (ordinaryRoot e).1.2,?_⟩
  rw [← a.lowerDad (Nat.lt_succ_self h),b.highDad (Nat.le_refl _),o.pre.dadEq l]

theorem raiseSite (o : Unchanged Y M h p) (inc : Y h p = M h p + 1)
    (g : Mountain Y p) (e : dad Y h p = some s) (same : TailEq M h s p) :
    Site M h s p := by
  have m : Match M h s p := ⟨raisePair o inc g e,same⟩
  refine ⟨⟨m,(dadPath e).2,?_⟩,raiseFree o inc g⟩
  intro u b _
  apply Tmp.bound (Y:=Y) (r:=u) _ (g.canon h) e
  have t := b.le
  have up : u < p := by omega
  refine ⟨?_,by rw [o.line];exact b.chain.1⟩
  rw [o.pre.dadEq up,o.pre.dadEq (dadPath e).2,b.chain.2,m.chain.2]

theorem Site.choice (a : Site M h s p) (g : Mountain M p) :
    ∃ r, Choice M h s (bar M h s p) r := by
  have t := a.legal g
  have e := tightDad g a.near
  have ac := tightActive M h p
  obtain ⟨r,m⟩ := pickExists (t.canon _) ac.1
  exact ⟨r,isChoice t e (unchanged _ _ _) ac.2 a.near m⟩

theorem witnessOutput (o : Unchanged Y M h p) (g : Mountain Y p) (e : dad Y h p = some s)
    (m : InR Y h p s r) (fit : p < w) :
    Witness M h p r w ↔ ∃ k, ¬MatLT (output Y h p s r k) (cols M 0 w) := by
  have l := (m.1.candidate (g.canon h) e).1
  simp only [Witness,Covers,programMatch (g.canon h) e m.1 o,targetMatch l (Nat.le_of_lt fit)]

theorem Match.upper (m : Match M h s p) (g : Mountain M p) :
    ∀ j, h ≤ j → M j s = M j p := by
  intro j a
  rcases Nat.lt_or_eq_of_le a with t|t
  · exact m.tail _ t
  subst j;exact m.chain.rank (g.canon h)

theorem rootColumn (o : Unchanged Y M h p) (g : Mountain Y p) (e : dad Y h p = some s)
    (m : InR Y h p s r) (j) :
    rootCopy h (fun i => Y i p) (fun i => Y i r) j =
      if j < h then M j p else M j s := by
  unfold rootCopy;split
  next a => exact o.below _ a
  next a =>
    rw [← o.pre _ (dadPath e).2]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_gt a) with l|l
    · exact m.2 j l
    subst j;exact m.1.height (g.canon _) e

theorem biggerTail (v : Mountain M p) (pair : ChainPair M h s p)
    (bad : ¬TailEq M h s p) :
    ∃ j, h < j ∧ (∀ i, h < i → i < j → M i s = M i p) ∧ M j p < M j s := by
  have ex : ∃ j, h < j ∧ M j s ≠ M j p := by
    apply Classical.byContradiction;intro no
    exact bad fun j l => Classical.byContradiction (fun d => no ⟨j,l,d⟩)
  obtain ⟨j,⟨l,d⟩,least⟩ := leastWitness ex
  have eq (i) (a : h < i) (b : i < j) : M i s = M i p :=
    Classical.byContradiction fun t => Nat.not_le_of_gt b (least i ⟨a,t⟩)
  exact ⟨j,l,eq,Nat.lt_of_le_of_ne (v.law _ _ _ (Nat.le_refl _) pair j l eq) (Ne.symm d)⟩

theorem passOfRoot (fit : p < w) (valid : ∀ i, i < w → Mountain M i)
    (g : Mountain Y p) (a : Unchanged Y (rows (cols M 0 w)) h p)
    (b : Y h p = rows (cols M 0 w) h p + 1)
    (e : dad Y h p = some s) (m : InR Y h p s r)
    (good : ∀ _ : Unchanged Y M h p, Site M h s p → ¬Loses (trace M r) (trace M p)) :
    ∃ k, ¬ MatLT (output Y h p s r k) (cols M 0 w) := by
  have o : Unchanged Y M h p :=
    ⟨fun i v j => (a.pre _ v _).trans (colsRead _ (by omega : i < w) j),
      fun j v => (a.below _ v).trans (colsRead _ fit j)⟩
  rw [colsRead _ fit] at b
  by_cases same : TailEq M h s p
  · have site := raiseSite o b g e same
    have ok := good o site
    have t := (witnessTrace g e m o fit (site.near.1.upper (valid _ fit)) valid).mpr
      (fun bad => ok bad.whole)
    exact (witnessOutput o g e m fit).mp t
  have pair := raisePair o b g e
  obtain ⟨j,hi,before,gt⟩ := biggerTail (valid p fit) pair same
  obtain ⟨tail,eq⟩ := firstOfTmp (k:=1) g e m.1 (by decide)
  refine ⟨1,fun low => matIrrefl (matTrans low ?_)⟩
  have col : ColLT (fun i => M i p) (rootCopy h (fun i => Y i p) (fun i => Y i r)) := by
    refine ⟨j,?_,by rw [rootColumn o g e m,if_neg (by omega)];exact gt⟩
    intro i l;rw [rootColumn o g e m]
    rcases Nat.lt_trichotomy i h with u|u|u
    · rw [if_pos u]
    · subst i;rw [if_neg (by omega)];exact (pair.rank ((valid p fit).canon h)).symm
    rw [if_neg (by omega)];exact (before _ u l).symm
  rw [eq,equalLen o.pre,show w = p + ((w-p-1)+1) by omega,colsAdd,Nat.zero_add,stepCols,samePre]
  exact .first col

theorem GoodAt.pass (good : GoodAt M p) (fit : p < w) (valid : ∀ i, i < w → Mountain M i) :
    Pass (cols M 0 w) p := by
  intro Y h g a b top
  have ac : Active h (fun j => Y j p) := ⟨by simp;omega,top⟩
  obtain ⟨s,e⟩ := posDad g ac.1
  obtain ⟨r,pick⟩ := pickExists (g.canon _) ac.1
  have m := pickIn e pick
  obtain ⟨k,hi⟩ := passOfRoot fit valid g a b e m
    (fun o site => good h s site r (isChoice g e o top site.near pick))
  exact ⟨k,_,.copy h s r ac e pick,hi⟩

theorem inheritGood (v : ∀ i, Mountain M i)
    (f : ∀ w, ∃ n, w ≤ n ∧ p < n ∧ Pass (cols M 0 n) p) : GoodAt M p := by
  intro h s site r chosen low
  obtain ⟨i,j,q⟩ := low
  obtain ⟨n,fit,pn,test⟩ := f (p+i+1)
  have a := tightActive M h p
  have t := site.legal (v p)
  have e := tightDad (v p) site.near
  have o := unchanged M h p
  have un : Unchanged (tight M h p) (rows (cols M 0 n)) h p :=
    ⟨fun x l j => (o.pre _ l _).trans (colsRead _ (by omega : x < n) j).symm,
      fun j l => (o.below j l).trans (colsRead _ pn j).symm⟩
  obtain ⟨k,R,step,ok⟩ := test _ h t un (by rw [colsRead _ pn];simp [tight]) a.2
  cases step with
  | pop z => exact Nat.ne_of_gt a.1 (z h)
  | copy y b u act dadY pick =>
    obtain rfl : h = y := Active.row a act
    obtain rfl : s = b := Option.some.inj (e.symm.trans dadY)
    obtain rfl : r = u := chosen.unique (isChoice t e o a.2 site.near pick)
    have m := pickIn e pick
    have wit := (witnessOutput o t e m pn).mpr ⟨k,ok⟩
    exact (witnessTrace t e m o pn (site.near.1.upper (v _))
      (fun x _ => v x)).mp wit ⟨i,j,by omega,q⟩

#print axioms raiseSite
#print axioms Site.choice
#print axioms GoodAt.pass
#print axioms inheritGood
end IHMS2.Copies
