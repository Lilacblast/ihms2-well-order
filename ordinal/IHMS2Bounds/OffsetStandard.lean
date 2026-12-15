import IHMS2Bounds.OffsetApex
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem alongPassage (pk : Passage V n v) (a : Std A) (l : p < A.length) (w : 0 < p)
    (q : Mountain M (V.length+p)) (u : Unchanged M (rows (joinV V v A)) h (V.length+p))
    (y : M h (V.length+p) = rows (joinV V v A) h (V.length+p)+1)
    (off : ∀ j, h < j → M j (V.length+p) = 0) (lt : MatLT A (peak V n v)) :
    ∃ k B, Next M (V.length+p) k B ∧ ¬MatLT B (joinV V v A) := by
  let Y := tight (rows A) h p
  have b := unchanged (rows A) h p
  have pre : SameUntil M (rows V) V.length := by
    intro i t j
    rw [u.pre _ (by omega),joinV,preRows t]
  have rise : Y h p = rows A h p + 1 := by simp [Y,tight]
  have f : Offset M Y V.length p h v := by
    refine ⟨q,w,fun j => (b.pre _ w j).trans (starts a.domain.1 j),
      ?_,?_,⟨by change 0 < Y h p;omega,?_⟩,⟨by change 0 < M h (V.length+p);omega,off⟩⟩
    · intro i il j;rw [u.pre _ (by omega),joinCell _ _ (Nat.lt_trans il l)]
      exact congrArg (· + v j) (b.pre i il j).symm
    · intro j jl
      rcases Nat.lt_or_eq_of_le jl with t|rfl
      · rw [u.below j t,joinCell _ _ l];exact congrArg (· + v _) (b.below j t).symm
      rw [y,joinCell _ _ l,rise];omega
    intro j t
    simp [Y,tight,t,Nat.ne_of_gt t,Nat.not_lt_of_ge (Nat.le_of_lt t)]
  have step := f.hitWith (pk.buffer pre) pk.depth a (by rw [equalLen pre,rowsCols];exact pk.rise a lt) l b rise
  rwa [equalLen pre,rowsCols] at step

theorem Passage.cap (pk : Passage V n v) (a : Std A) (lt : MatLT A (peak V n v)) :
    ∃ B, Std B ∧ A.length < B.length ∧ Std (joinV V v B) ∧ MatLT A B := by
  let k := A.length
  have s := pk.fs k
  refine ⟨blocks V v (k+1),.move pk.top s,?_,.move pk.top (pk.fs (k+1)),
    s.beyond a lt pk.top.domain.1 (stdBounded pk.top) (peakLimit V n v) (Nat.le_refl _)⟩
  rw [blocksSize]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (k+1) pk.pos)

theorem agreePassage (a : Std A) (b : Std B) (u : A ≠ []) (w : A.length < B.length) (V v) :
    SameUntil (rows (joinV V v A)) (rows (joinV V v B)) (V.length+1) := by
  intro i l j
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with r|rfl
  · rw [joinV,joinV,preRows r,preRows r]
  have p := List.length_pos_iff.mpr u
  simpa only [Nat.add_zero] using ((joinCell V v p j).trans
    (Eq.trans (congrArg (· + v j)
      ((starts a.domain.1 j).trans (starts b.domain.1 j).symm))
      (joinCell V v (Nat.lt_trans p w) j).symm))

theorem Passage.standard (pk : Passage V n v) (a : Std A) (lt : MatLT A (peak V n v)) :
    Std (joinV V v A) := by
  by_cases non : A = []
  · subst A;exact .move pk.top (pk.fs 0)
  obtain ⟨B,b,w,j,u⟩ := pk.cap a lt
  let X := joinV V v A
  let P R := Std R ∧ ¬MatLT R X
  have f : P (joinV V v B) := ⟨j,matAsym ((joinVSign _ _ _ _).mpr u)⟩
  obtain ⟨R,⟨g,z⟩,m⟩ := minStd (P:=P) (fun _ e => e.1) ⟨_,f⟩
  rcases (matTri _ _).resolve_left z with eq|rise
  · change Std X;rw [← eq];exact g
  obtain ⟨p,C,len,s⟩ := splitUpper rise g 0
  have q := g.domain.1 p (by omega)
  have bad (k D) (d : Next (rows R) p k D) : MatLT D X := by
    apply Classical.byContradiction;intro y
    apply m D ⟨.move g (.expand len d),y⟩
    have e := d.less q
    rwa [colsOfLength len] at e
  have c := bad 0 _ s
  rw [eraseLast s] at c
  obtain ⟨h,l,o⟩ := (beforeLast len rise).resolve_left (fun k => k c)
  have greater : V.length < p := by
    apply Nat.lt_of_not_ge;intro le
    have same := agreePassage a b non w V v
    have first : First (rows (joinV V v B)) (rows R) p h :=
      ⟨fun i d r => (same i (by omega) r).symm.trans (o.1 i d r),
       fun i d => (same p (by omega) i).symm.trans (o.2.1 i d),
       by rw [← same p (by omega)];exact o.2.2⟩
    have e := firstAt first (a:=(joinV V v B).length) (b:=R.length)
      (by rw [joinV,List.length_append,plusSize];omega) (by omega)
    rw [rowsCols,rowsCols] at e
    exact m _ f e
  have d := o.2.2
  cases s with
  | pop off => rw [off] at d;omega
  | copy y e r act dad pick =>
    have lo : ¬ (h < y ∨ rows X h p + 1 < rows R h p) :=
      fun r => matAsym (bad 1 _ (.copy y e _ act dad pick)) (keepsDifference l o q act dad pick r)
    have yh : y = h := by
      apply Nat.le_antisymm (Nat.le_of_not_gt (fun k => lo (.inl k)))
      apply Nat.le_of_not_gt;intro i
      have k : rows R h p = 0 := act.2 h i
      omega
    subst y
    have inc : rows R h p = rows X h p + 1 := by omega
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt greater)
    simp only [X,joinV,List.length_append,plusSize] at l
    obtain ⟨k,S,y,b⟩ := alongPassage pk a (p:=i) (h:=h) (by omega) (by omega) q
      ⟨o.1.flip,fun _ e => (o.2.1 _ e).symm⟩ inc act.2 lt
    exact False.elim (b (bad k S y))

theorem Passage.below (g : Passage V n v) (a : Std A) : MatLT (joinV V v A) (peak V n v) := by
  rw [joinV,peak,samePre]
  cases A with
  | nil => exact .shorter
  | cons c cs =>
    have x : c = zero := funext (starts a.domain.1)
    subst c
    apply MatLT.first
    change ColLT (Hill.bump v zero) (crest n v)
    exact ⟨n,fun j b => by simp [Hill.bump,zero,crest,b],
      by simp [Hill.bump,zero,crest,ones,g.rim.clear _ (Nat.le_refl _)]⟩

theorem alongPeak (pk : Peak V n v) (a : Std A) (l : p < A.length) (w : 0 < p)
    (q : Mountain M (V.length+p)) (u : Unchanged M (rows (joinV V v A)) h (V.length+p))
    (y : M h (V.length+p) = rows (joinV V v A) h (V.length+p)+1)
    (off : ∀ j, h < j → M j (V.length+p) = 0) (lt : MatLT A (peak V n v)) :
    ∃ k B, Next M (V.length+p) k B ∧ ¬MatLT B (joinV V v A) :=
  alongPassage pk.passage a l w q u y off lt

theorem Peak.cap (pk : Peak V n v) (a : Std A) (lt : MatLT A (peak V n v)) :
    ∃ B, Std B ∧ A.length < B.length ∧ Std (joinV V v B) ∧ MatLT A B :=
  pk.passage.cap a lt

theorem Peak.standard (pk : Peak V n v) (a : Std A) (lt : MatLT A (peak V n v)) :
    Std (joinV V v A) :=
  pk.passage.standard a lt

theorem Peak.below (g : Peak V n v) (a : Std A) : MatLT (joinV V v A) (peak V n v) :=
  g.passage.below a

#print axioms Peak.standard
#print axioms Peak.below
end IHMS2.Arc
