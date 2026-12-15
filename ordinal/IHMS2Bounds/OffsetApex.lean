import IHMS2Bounds.OffsetExterior
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

def crest (n : Nat) (v : Col) : Col := fun j => if j < n then v j else ones (n+1) j
def peak (V : Matrix) (n : Nat) (v : Col) := V ++ [crest n v]

structure Peak (V : Matrix) (n : Nat) (v : Col) : Prop where
  top : Std (peak V n v)
  pos : 0 < V.length
  depth : 0 < n
  rim : Rim (rows V) V.length n v

@[simp] theorem peakLen (V n v) : (peak V n v).length = V.length+1 := by simp [peak]

theorem atPeak (V n v j) : rows (peak V n v) j V.length = crest n v j := by
  exact postRows V [crest n v] j 0

theorem peakActive (V n v) : Active n (fun j => rows (peak V n v) j V.length) := by
  constructor
  · simp [atPeak,crest,ones]
  intro j u
  simp [atPeak,crest,ones,Nat.not_lt_of_ge u,show ¬j<n by omega]

theorem peakLimit (V n v) : Public.LimitAt (some (peak V n v)) :=
  ⟨_,peakLen _ _ _,n,(peakActive V n v).1⟩

theorem Rim.transfer (c : Rim M d n v) (pos : 0 < d) (e : SameUntil N M d) : Rim N d n v := by
  have z : ∀ j, N j 0 = 0 := by
    intro j
    rw [e _ pos];exact c.start.start j
  refine ⟨⟨z,?_⟩,c.high,c.clear,?_⟩
  · intro i t l j b;rw [e _ l];exact c.start.pos i t l j b
  intro i t l b h
  rw [e _ l] at b ⊢
  apply c.marked i t l b
  intro x g w
  rw [← e _ l,← e _ w]
  exact h x g w

theorem Peak.originDad (a : Peak V n v) : dad (rows (peak V n v)) n V.length = some 0 := by
  let M := rows (peak V n v)
  have q := a.top.domain.1 V.length (by simp)
  have z : M n V.length = 1 := by simp [M,atPeak,crest,ones]
  have c : Rim M V.length n v := a.rim.transfer a.pos (fun i l j => preRows l _ _)
  have m := q.canon n V.length (Nat.le_refl _)
  change M n _ = (dad M n _).elim _ _ at m
  cases d : dad M n V.length with
  | none => simp [d,z] at m
  | some s =>
    rcases Nat.eq_zero_or_pos s with r|r
    · rw [r]
    have l := (dadPath d).2
    have on := priorRows (dadPath d).1 (by omega : 1 ≤ n+1)
    have low := insideRank on (memLast M 0 _) l
    have y : M 0 V.length = v 0 := by simp [M,atPeak,crest,a.depth]
    have plus := c.marked s r l (by rwa [← y])
      (fun x b t => insideRank on (by simp [path];omega) b)
    have w : M n V.length = M n s + 1 := zeroDelta (q.canon n) d (ordinaryRoot d).1
    omega

theorem Peak.fs (a : Peak V n v) (k) :
    Public.FS (some (peak V n v)) k (some (blocks V v (k+1))) := by
  let M := rows (peak V n v)
  have q := a.top.domain.1 V.length (by simp)
  have c : Rim M V.length n v := a.rim.transfer a.pos (fun i l j => preRows l _ _)
  have e := a.originDad
  obtain ⟨r,f⟩ := pickExists (q.canon n) (peakActive V n v).1
  obtain rfl := Nat.eq_zero_of_le_zero ((pickIn e f).1.bound (q.canon n) e)
  have eq := c.start.copies q e (ordinaryRoot e).1 v (by
    intro j
    by_cases l : j < n
    · simp [M,atPeak,crest,l]
    simp [l,c.clear _ (Nat.le_of_not_gt l)]) k
  rw [show cols M 0 V.length = V from rowsPre V _] at eq
  rw [← eq]
  exact .expand (peakLen _ _ _) (.copy n 0 0 (peakActive V n v) e f)

structure Passage (V : Matrix) (n : Nat) (v : Col) : Prop where
  top : Std (peak V n v)
  pos : 0 < V.length
  depth : 0 < n
  buffer : ∀ {M}, SameUntil M (rows V) V.length → Buffer M V.length n v
  fs : ∀ k, Public.FS (some (peak V n v)) k (some (blocks V v (k+1)))

theorem Peak.passage (g : Peak V n v) : Passage V n v :=
  ⟨g.top,g.pos,g.depth,fun pre => (g.rim.transfer g.pos pre).buffer,g.fs⟩

theorem Passage.rim (g : Passage V n v) : Buffer (rows V) V.length n v :=
  g.buffer (fun _ _ _ => rfl)

theorem Passage.rise (g : Passage V n v) (a : Std A) (l : MatLT A (peak V n v)) :
    MatLT A (joinV V v A) := by
  have q : MatLT A (blocks V v (A.length+1)) :=
    (g.fs A.length).beyond a l g.top.domain.1 (stdBounded g.top) (peakLimit V n v) (Nat.le_refl _)
  exact (blocksBelow (matAsym q)).resolve_right (fun u => (List.length_pos_iff.mp g.pos) u.2)

theorem Passage.filled (g : Passage V n v) (A) : Filled n (joinV V v A) := by
  intro i b l j u
  rcases Nat.lt_or_ge i V.length with w|w
  · rw [joinV,preRows w];exact g.rim.start.pos _ b w _ u
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le w
  simp only [joinV,List.length_append,plusSize] at l
  rw [joinV,postRows,plusRead _ _ (by omega)]
  exact Nat.add_pos_right _ (g.rim.high _ u)

theorem Passage.single (g : Passage V n v) (A) : Single (joinV V v A) :=
  fun i b w => g.filled _ i b w _ g.depth

theorem Peak.rise (g : Peak V n v) (a : Std A) (l : MatLT A (peak V n v)) :
    MatLT A (joinV V v A) :=
  g.passage.rise a l

theorem Peak.filled (g : Peak V n v) (A) : Filled n (joinV V v A) :=
  g.passage.filled A

theorem Peak.single (g : Peak V n v) (A) : Single (joinV V v A) :=
  g.passage.single A

#print axioms Peak.fs
#print axioms Peak.rise
end IHMS2.Arc
