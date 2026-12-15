import IHMS2Bounds.BarrierLength

namespace IHMS2.Certificate
open Columns Copies Spine
variable {M N Y : Rows} {L R T S : Matrix} {p n k i j b s r d t x y h u w m : Nat}

/-- n zero columns followed by a single 1 in the first row. -/
def peak (n : Nat) : Rows := fun j x => if j = 0 ∧ x = n then 1 else 0
def spike (n : Nat) := cols (peak n) 0 (n+1)

@[simp] theorem spikeLength (n : Nat) : (spike n).length = n+1 := colsSize _ _ _

theorem peakBefore (l : x < n) (j : Nat) : peak n j x = 0 := by
  simp [peak,Nat.ne_of_lt l]

theorem peakDad (a : 0 < n) : dad (peak n) 0 n = some (n-1) := by
  apply dadOfGap
  · exact pastMem.mpr ⟨List.mem_range.mpr (by omega),by omega⟩
  · rw [peakBefore (by omega : n-1 < n)];simp [peak]
  intro x m t
  have := (pastMem.mp m).2
  omega

theorem peakMountain (a : 0 < n) : Mountain (peak n) n := by
  constructor
  · intro j x l
    by_cases q : j = 0 ∧ x = n
    · obtain ⟨rfl,rfl⟩ := q
      rw [peakDad a,Option.elim_some,peakBefore (by omega : x-1 < x)];simp [peak]
    have z : peak n j x = 0 := by simp [peak,q]
    rw [dadWhenZero z,z];rfl
  intro j x y _ _ k t _
  simp [peak,show k ≠ 0 by omega]

theorem spikeLegal (a : 0 < n) : Legal (spike n) :=
  legalCols (fun _ l => (peakMountain a).shorter (Nat.le_of_lt_succ l))

theorem spikeBelow (n) : Below 1 (spike n) := by
  apply Engine.colsBelow (w:=n+1) _ (by omega)
  intro x _ j l
  simp [peak,show j ≠ 0 by omega]

theorem spikeOrder (l : i < n) : MatLT (spike n) (spike i) :=
  firstAt (M:=peak n) (N:=peak i) (i:=i) (j:=0)
    ⟨fun _ b _ => (peakBefore (by omega) _).trans (peakBefore b _).symm,
      fun _ h => by omega,by rw [peakBefore l];simp [peak]⟩
      (by omega) (by omega)

theorem copyPeak (l : 0 < i) (m : IsPicked (peak i) 0 i r)
    (j x : Nat) : blockStream (peak i) 0 i (i-1) r j x = 0 := by
  have c := (peakMountain l).canon 0
  have d := peakDad l
  have u := (pickIn d m).1
  have pos := Nat.sub_pos_of_lt (u.candidate c d).1
  have f := Nat.mod_lt x pos
  rw [blockStream,actualColumn c d u,if_neg (by omega),Nat.add_zero,drop,peakBefore (by omega)]

theorem zeroLtSpike (n w : Nat) (R : Rows) (z : ∀ j x, x < w → R j x = 0) :
    MatLT (cols R 0 w) (spike n) := by
  rcases Nat.lt_or_ge n w with a|a
  · apply firstAt (i:=n) (j:=0) _ a (Nat.lt_succ_self _)
    exact ⟨fun x b j => (z j x (by omega)).trans (peakBefore b j).symm,
      fun _ h => by omega,by rw [z _ _ a];simp [peak]⟩
  exact prefixLen (by omega) (fun x b j => (z j x b).trans (peakBefore (by omega) j).symm)

theorem spikeBarrier (l : 0 < i) (t : i < n) : Barrier (spike n) (spike i) := by
  refine ⟨spikeLegal l,⟨1,spikeBelow i⟩,spikeOrder t,?_⟩
  intro k S f
  have a : Active 0 (fun j => peak i j i) :=
    ⟨by simp [peak],fun j b => by simp [peak,Nat.ne_of_gt b]⟩
  have g := peakMountain l
  have d := peakDad l
  obtain ⟨r,m⟩ := pickExists (g.canon _) a.1
  have step := (Next.copy 0 (i-1) r a d m (k:=k)).transfer g (colsPrefix _ _)
  have eq := f.unique (.expand (spikeLength i) step)
  obtain rfl := Option.some.inj eq
  let Z : Rows := fun _ _ => 0
  have u : SameUntil (peak i) Z i := fun _ b j => peakBefore b j
  have e : blockStream (peak i) 0 i (i-1) r = Z := by
    funext j x;exact copyPeak l m j x
  have join (w) : cols Z 0 i ++ cols Z 0 w = cols Z 0 (i+w) := by
    rw [colsAdd];rfl
  rw [output,e,equalLen u,join]
  exact zeroLtSpike _ _ _ (fun _ _ _ => rfl)

theorem exactSpike (a : 0 < n) :
    Barrier (spike n) R ↔ ∃ i, 0 < i ∧ i < n ∧ R = spike i := by
  constructor
  · intro b
    have l := b.size (spikeLegal a)
    rw [spikeLength] at l
    let i := R.length - 1
    have v : 0 < i := by unfold i;omega
    have t : i < n := by unfold i;omega
    refine ⟨i,v,t,b.sameLength (spikeBarrier v t) (spikeLegal a) ?_⟩
    rw [spikeLength];unfold i;omega
  rintro ⟨i,v,t,rfl⟩
  exact spikeBarrier v t

theorem spikeCeiling (a : 1 < n) : Ceiling (spike n) (spike 1) := by
  apply maxBarrier (spikeLegal (by omega)) ⟨_,spikeBelow _⟩
    (spikeBarrier (Nat.zero_lt_one) a)
  intro S b
  rw [(spikeBarrier (Nat.zero_lt_one) a).ordered b (spikeLegal (by omega)),spikeLength]
  exact Nat.not_lt_of_ge (b.size (spikeLegal (by omega))).1

theorem spikeNotStandard (a : 1 < n) : ¬ Public.Standard (some (spike n)) := by
  rw [← (spikeCeiling a).fixed]
  exact fun e => by have l := congrArg List.length e;simp at l;omega

#print axioms spikeOrder
#print axioms spikeBarrier
#print axioms exactSpike
#print axioms spikeCeiling
#print axioms spikeNotStandard
end IHMS2.Certificate
