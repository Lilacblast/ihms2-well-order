import IHMS2.ActualProgram

namespace IHMS2.Copies
open Columns Spine

variable {M Y R : Rows} {w s p r k t n i : Nat} {b : Nat → Nat}

theorem zeroPick (c : Canonical Y 0 p) (e : dad Y 0 p = some s)
    (pick : IsPicked Y 0 p r) : r = s := by
  have le := (pickIn e pick).1.bound c e
  obtain ⟨a,xs,ax,arr,rfl⟩ := pick
  have eq := Option.some.inj (ax.symm.trans e)
  subst a
  have ord := physicalOrdered Y 0 p s
  rw [arr] at ord
  have mem := (initialSpec (Y:=Y) (h:=0) (p:=p) ord).1
  have u : InR Y 0 p s (initial Y 0 p s xs) := physicalMem.mp (arr.symm ▸ mem)
  have same : SameColumn Y (initial Y 0 p s xs) s := by
    rintro (_|j)
    · exact u.1.height c e
    exact u.2 _ (by omega)
  apply Nat.le_antisymm le
  unfold selected
  rw [bias,if_pos same]
  exact Nat.le_trans (Nat.le_max_right _ _) (biased _ _ _).2.1

theorem nearestLen (sz : Lengths M w b) (pw : p < w) (g : Mountain M p)
    (v : Nearest M 0 s p) : b s = p-s := by
  have l := v.2.1
  have eq := v.1.chain.rank (g.canon 0)
  have sw := Nat.lt_trans l pw
  have pos := (sz.bound _ sw).1
  rcases Nat.lt_trichotomy (s+b s) p with a|a|a
  · have step := sz.outside _ sw (Nat.lt_trans a pw)
    have mem : s+b s ∈ past M 0 p := pastMem.mpr
      ⟨List.mem_range.mpr (by omega),a⟩
    have := rankGap g v mem (by omega)
    omega
  · omega
  have := sz.inside _ sw _ l a
  omega

theorem noZeroCover {P : Matrix} {len : Nat} (pos : 0 < t) (fit : len ≤ n)
    (higher : t < len → R 0 t < R 0 (t+t))
    (less : Dict (localCode 0 R) t (localCode 0 (drop R t)) len) :
    ¬ Covers P R t 0 n k := by
  have l : rebase R t 0 R = R := by funext j x;simp [rebase]
  have src : Earlier R t 0 := by intro j h;omega
  rcases less with ⟨a,before⟩|⟨i,j,_,u,⟨f,g⟩,lo⟩
  · apply noIndex (Nat.ne_of_gt pos) src (i:=t) (j:=0) _ (by omega)
    rw [l]
    refine ⟨?_,fun _ a => by omega,higher a⟩
    intro i h j
    simpa [localCode] using before i h j
  apply noIndex (Nat.ne_of_gt pos) src (i:=i) (j:=j) _ (by omega)
  rw [l]
  exact ⟨fun x a m => by simpa [localCode] using f x a m,
    fun x a => by simpa [localCode] using g x a,
    by simpa [localCode,Field.lt] using lo⟩

def Trials (M : Rows) (w : Nat) :=
  ∀ h p, p < w → Mountain (tight M h p) p → Accept (tight M h p) M h p w

theorem trialsAdjacent (sz : Lengths M w b) (pw : p < w) (g : Mountain M p)
    (v : Nearest M 0 s p) (test : Trials M w) : ¬ ConeLT M 0 b s p := by
  intro less
  have ok : Mountain (tight M 0 p) p := by
    apply Classical.byContradiction;intro bad
    obtain ⟨_,_,obs⟩ := lowObstacle g v bad
    exact Nat.not_lt_zero _ obs.low
  obtain ⟨z,r,k,d,pick,hit⟩ := test 0 _ pw ok
  have e := Option.some.inj (d.symm.trans (tightDad g v))
  subst z
  have eq := zeroPick (ok.canon 0) d pick
  subst r
  have sp := v.2.1
  rw [programMatch (ok.canon 0) d (ordinaryRoot d).1 (unchanged M 0 p),
    ← targetMatch sp (Nat.le_of_lt pw)] at hit
  have fit := (sz.bound _ pw).2
  apply noZeroCover (R:=drop M s) (len:=b p) (t:=p-s) (Nat.sub_pos_of_lt sp)
    (by omega : b p ≤ w-p) _ _ hit
  · intro l
    simp only [drop,← Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt sp)]
    exact sz.inside _ pw _ (by omega) (by omega)
  have same : drop (drop M s) (p-s) = drop M p := by
    funext j i;simp [drop,← Nat.add_assoc,Nat.add_sub_of_le (Nat.le_of_lt sp)]
  rw [same,← nearestLen sz pw g v];exact less

theorem Trials.ordered (test : Trials M w) (sz : Lengths M w b)
    (legal : ∀ p, p < w → Mountain M p) : SortedSame M w b := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro pw x m l
    rcases Nat.lt_or_eq_of_le (pathLimit m.chain.1) with a|a
    · obtain ⟨s,v⟩ := lastMatch m a
      rcases coneBetween l s with first|second
      · exact ih s v.2.1 (Nat.lt_trans v.2.1 pw) x (m.narrow v.1 (v.2.2 _ m a)) first
      exact trialsAdjacent sz pw (legal _ pw) v test second
    subst x;exact coneAsym l l

theorem Trials.certify {L : Matrix} (test : Trials (rows L) L.length)
    (legal : ∀ p, p < L.length → Mountain (rows L) p) : Certified L := by
  obtain ⟨b,sz⟩ := allSizes (rows L) L.length
  exact ⟨b,sz,legal,test.ordered sz legal,fun h p _ => test h p⟩

#print axioms zeroPick
#print axioms trialsAdjacent
#print axioms Trials.certify

end IHMS2.Copies
