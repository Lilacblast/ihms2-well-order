import IHMS2.ZeroTrial

namespace IHMS2.Copies
open Columns Spine
variable {M N Y : Rows} {L R : Matrix} {p r s h j w n k : Nat}

def Legal (L : Matrix) : Prop :=
  ∀ i, i < L.length → Mountain (rows L) i

def Tests (L : Matrix) : Prop :=
  ∀ Y p h, p < L.length → Mountain Y p →
    Unchanged Y (rows L) h p →
    Y h p = rows L h p + 1 → (∀ j, h < j → Y j p = 0) →
    ∃ k R, Next Y p k R ∧ ¬ MatLT R L

theorem tightActive (M : Rows) (h p) :
    Active h (fun j => tight M h p j p) := by
  refine ⟨by simp [tight],fun j a => ?_⟩
  simp [tight,Nat.not_lt_of_ge (Nat.le_of_lt a),Nat.ne_of_gt a]

theorem Active.row {c : Col} (a : Active h c) (b : Active j c) : h = j := by
  exact Nat.le_antisymm (Nat.le_of_not_gt (fun l => Nat.ne_of_gt a.1 (b.2 _ l)))
    (Nat.le_of_not_gt (fun l => Nat.ne_of_gt b.1 (a.2 _ l)))

theorem Tests.trials (t : Tests L) : Trials (rows L) L.length := by
  intro h p pw g
  have a := tightActive (rows L) h p
  obtain ⟨k,R,q,u⟩ := t _ _ _ pw g (unchanged _ h p) (by simp [tight]) a.2
  rw [Accept,rowsCols]
  cases q with
  | pop z => exact False.elim (Nat.ne_of_gt a.1 (z h))
  | copy j s r act d m =>
    have eq := Active.row a act
    subst j
    exact ⟨s,r,k,d,m,u⟩

theorem legalTestsWell (f : Nat → Matrix)
    (mem : ∀ i, Generated (f i) ∧ Legal (f i) ∧ Tests (f i)) :
    ¬ ∀ i j, i < j → MatLT (f j) (f i) :=
  certifiedDescent f (fun i => ⟨(mem i).1.finite, (mem i).2.2.trials.certify (mem i).2.1⟩)

theorem colsRead (M : Rows) {i w} (l : i < w) (j : Nat) :
    rows (cols M 0 w) j i = M j i := by
  have e : i < (cols M 0 w).length := by simpa using l
  simp [rows,List.getElem?_eq_getElem e,cols,l]

theorem SameUntil.flip (e : SameUntil M N w) : SameUntil N M w :=
  fun i l j => (e i l j).symm

theorem SameUntil.dadEq (e : SameUntil M N w) (l : p < w) (j : Nat) :
    dad M j p = dad N j p := by
  rw [dad,dad,pathEq (R:=M) (S:=N) (fun u _ v a => e v (Nat.lt_of_le_of_lt a l) u)]

theorem SameUntil.legal (e : SameUntil M N w) (l : p < w) (g : Mountain M p) :
    Mountain N p := by
  constructor
  · intro j x a
    have old := Nat.lt_of_le_of_lt a l
    rw [← e _ old,← e.dadEq old,g.canon j x a]
    cases d : dad M j x with
    | none => rfl
    | some s => simp [e s (Nat.lt_trans (dadPath d).2 old)]
  intro j x y a pair k top eq
  have yw := Nat.lt_of_le_of_lt a l
  have xw := Nat.lt_of_le_of_lt (pathLimit pair.1) yw
  unfold ChainPair at pair
  rw [pathEq (R:=N) (S:=M) (fun u _ v b => (e v (Nat.lt_of_le_of_lt b yw) u).symm),
    ← e.dadEq xw,← e.dadEq yw] at pair
  rw [← e _ xw,← e _ yw]
  exact g.law _ _ _ a pair _ top (fun i b c => by rw [e _ xw,e _ yw];exact eq i b c)

theorem Legal.ofCols (g : Legal (cols M 0 w)) (l : p < w) : Mountain M p := by
  have e : SameUntil (rows (cols M 0 w)) M w := fun _ a => colsRead M a
  exact e.legal l (g _ (by simpa using l))

theorem legalCols (g : ∀ i, i < w → Mountain M i) : Legal (cols M 0 w) := by
  have e : SameUntil (rows (cols M 0 w)) M w := fun _ a => colsRead M a
  rw [Legal,colsSize]
  exact fun i l => e.flip.legal l (g i l)

#print axioms legalTestsWell
#print axioms legalCols

theorem Next.prefix (m : Next M p k L) : SameUntil M (rows L) p ∧ p ≤ L.length := by
  have pre (A : Matrix) : SameUntil M (rows (cols M 0 p ++ A)) p ∧
      p ≤ (cols M 0 p ++ A).length := by
    refine ⟨fun i l j => ?_,by simp⟩
    have a : i < (cols M 0 p).length := by simpa using l
    rw [← colsRead M l]
    simp only [rows,List.getElem?_append_left a]
  cases m with
  | pop => simpa using pre []
  | copy => exact pre _

theorem firstOfTmp (g : Mountain M p) (e : dad M h p = some s)
    (u : Tmp M h p s r) (pos : 0 < k) :
    ∃ tail, output M h p s r k =
      cols M 0 p ++ rootCopy h (fun j => M j p) (fun j => M j r) :: tail := by
  have a := Nat.mul_pos pos (Nat.sub_pos_of_lt (u.candidate (g.canon h) e).1)
  rw [output]
  cases t : k*(p-r) with
  | zero => omega
  | succ n =>
    rw [stepCols,blockFirst g e u]
    exact ⟨_,rfl⟩

theorem outputFirst (g : Mountain M p) (e : dad M h p = some s)
    (pick : IsPicked M h p r) (pos : 0 < k) :
    ∃ tail, output M h p s r k =
      cols M 0 p ++ rootCopy h (fun j => M j p) (fun j => M j r) :: tail :=
  firstOfTmp g e (pickIn e pick).1 pos

theorem lessOfTmp (g : Mountain M p) (e : dad M h p = some s)
    (u : Tmp M h p s r) (k : Nat) : MatLT (output M h p s r k) (cols M 0 (p+1)) := by
  rw [colsEnd]
  by_cases z : k = 0
  · subst k;simp [output,cols]
    have g' := (samePre (cols M 0 p) (M:=[]) (N:=[fun j => M j p])).mpr .shorter
    simpa [cols] using g'
  obtain ⟨tail,v⟩ := firstOfTmp g e u (Nat.pos_of_ne_zero z)
  rw [v,samePre]
  have step := zeroDelta (g.canon h) e u
  exact .first ⟨h,fun i l => by simp [rootCopy,l],by simp [rootCopy,step]⟩

theorem Next.less (g : Mountain M p) (m : Next M p k L) :
    MatLT L (cols M 0 (p+1)) := by
  rw [colsEnd]
  cases m with
  | pop =>
    simpa using (samePre (cols M 0 p) (M:=[]) (N:=[fun j => M j p])).mpr .shorter
  | copy _ _ _ _ e pick => rw [← colsEnd];exact lessOfTmp g e (pickIn e pick).1 k

def Pass (L : Matrix) (p : Nat) :=
  ∀ Y h, Mountain Y p → Unchanged Y (rows L) h p →
    Y h p = rows L h p + 1 → (∀ j, h < j → Y j p = 0) →
    ∃ k R, Next Y p k R ∧ ¬ MatLT R L

theorem Tests.prefix (test : Tests (cols M 0 (p+1))) (g : Mountain M p)
    (m : Next M p k L) (l : r < p) : Pass L r := by
  intro Y h ok introY raise off
  have same (i) (a : i ≤ r) (j) : rows L j i = rows (cols M 0 (p+1)) j i := by
    rw [colsRead M (by omega),m.prefix.1 i (by omega)]
  have step : Unchanged Y (rows (cols M 0 (p+1))) h r :=
    ⟨fun i b j => (introY.pre i b j).trans (same i (by omega) j),
      fun j b => (introY.below j b).trans (same r (by omega) j)⟩
  obtain ⟨n,R,u,b⟩ := test Y r h (by simp;omega) ok step
    (by rw [← same r (by omega)];exact raise) off
  exact ⟨n,R,u,fun c => b (matTrans c (m.less g))⟩

#print axioms Next.less
#print axioms Tests.prefix

end IHMS2.Copies
