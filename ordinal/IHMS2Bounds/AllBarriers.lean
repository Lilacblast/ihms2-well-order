import IHMS2Bounds.DecideStandard

namespace IHMS2.Certificate
open Columns Copies Spine
variable {M N Y : Rows} {L R T S : Matrix} {p n k i j b s r d t x y h u w m : Nat}

def upper (T : Matrix) (p h : Nat) := cols (tight (rows T) h p) 0 (p+1)

structure Barrier (T R : Matrix) : Prop where
  legal : Legal R
  bound : Bounded R
  lt : MatLT T R
  skip : ∀ k S, Public.FS (some R) k (some S) → MatLT S T

theorem Barrier.noStandard (b : Barrier T R) (a : Public.Standard (some S))
    (hi : ¬MatLT S T) : ¬MatLT S R := by
  intro v
  obtain ⟨k,L,q,z⟩ := universal a.domain.2.1 R b.legal b.bound v
  have d := b.skip k L q
  rcases matTri L S with l|l|l
  · exact z l
  · subst L;exact hi d
  exact hi (matTrans l d)

theorem upperLength (T p h) : (upper T p h).length = p+1 := colsSize _ _ _

theorem upperLT (l : p < T.length) (h : Nat) : MatLT T (upper T p h) := by
  have o := unchanged (rows T) h p
  have d : First (rows T) (tight (rows T) h p) p h :=
    ⟨o.pre.flip,fun _ v => (o.below _ v).symm,by simp [tight]⟩
  have a := firstAt d l (Nat.lt_succ_self p)
  rwa [rowsCols] at a

theorem upperOrder (l : p < i) (T h j) : MatLT (upper T i j) (upper T p h) := by
  have q : First (tight (rows T) j i) (tight (rows T) h p) p h := by
    have u := unchanged (rows T) j i
    have v := unchanged (rows T) h p
    exact ⟨fun _ b _ => (u.pre _ (by omega) _).trans (v.pre _ b _).symm,
      fun _ b => (u.pre _ l _).trans (v.below _ b).symm,by rw [u.pre _ l];simp [tight]⟩
  exact firstAt q (by omega) (by omega)

theorem upperBarrier (b : Bounded T) (l : p < T.length)
    (g : Mountain (tight (rows T) h p) p) (bad : ¬Hit T p h) :
    Barrier T (upper T p h) := by
  obtain ⟨n,v⟩ := b
  have leg := legalCols (w:=p+1) (fun _ u => g.shorter (Nat.le_of_lt_succ u))
  refine ⟨leg,⟨_,raisedBound v l (unchanged _ _ _) (tightActive _ _ _).2⟩,
    upperLT l h,?_⟩
  intro k S e
  have len := upperLength T p h
  generalize eq : upper T p h = R at e len
  cases e with
  | zero => simp at len
  | @expand _ q _ _ w step =>
    have f : q = p := Nat.succ.inj (w.symm.trans len)
    subst q R
    apply Classical.byContradiction;intro neg
    exact bad ⟨k,S,step.transfer (leg _ (by simp)) (colsPrefix _ _).flip,neg⟩

theorem Barrier.locate (b : Barrier T R) (g : Legal T) :
    ∃ p h s, p < T.length ∧ Site (rows T) h s p ∧ ¬Hit T p h ∧ R = upper T p h := by
  have ne : R.length ≠ 0 := by
    intro e;have z := List.length_eq_zero_iff.mp e
    have d := b.lt;rw [z] at d;cases d
  obtain ⟨p,len⟩ := Nat.exists_eq_succ_of_ne_zero ne
  have l : p < R.length := by omega
  have v := b.legal _ l
  obtain ⟨n,u⟩ := b.bound
  have off (j) (t : n ≤ j) := atRow u l t
  rcases beforeLast len b.lt with skip|⟨j,w,f⟩
  · obtain ⟨S,y⟩ := Next.exists v off 0
    have lt := b.skip 0 S (.expand len y)
    rw [eraseLast y] at lt
    contradiction
  obtain ⟨S,y⟩ := Next.exists v off 1
  have lt := b.skip 1 S (.expand len y)
  have inc := f.2.2
  cases y with
  | pop z => have := z j;omega
  | copy h s r act d pick =>
    have low : ¬(j < h ∨ rows T j p + 1 < rows R j p) :=
      fun high => matAsym lt (keepsDifference w f v act d pick high)
    have jh : j = h := by
      rcases Nat.lt_trichotomy j h with e|e|e
      · exact False.elim (low (.inl e))
      · exact e
      have : rows R j p = 0 := act.2 _ e
      omega
    subst j
    have o : Unchanged (rows R) (rows T) h p := ⟨f.1.flip,fun _ a => (f.2.1 _ a).symm⟩
    have rise : rows R h p = rows T h p + 1 := by omega
    have same : TailEq (rows T) h s p := Classical.byContradiction fun e =>
      matAsym lt (skipMismatched w (g _ w) v o rise d pick e)
    have q := raiseSite o rise v d same
    have e := tightPrefix o rise act.2
    refine ⟨p,h,s,w,q,?_,(colsOfLength len).symm.trans (equalLen e.flip)⟩
    rintro ⟨k,A,z,m⟩
    exact m (b.skip k A (.expand len (z.transfer (q.legal (g _ w)) e)))

#print axioms Barrier.noStandard
#print axioms upperBarrier
#print axioms Barrier.locate
#print axioms upperOrder
end IHMS2.Certificate
