import IHMS2Bounds.SpireCopies
namespace IHMS2.Spire
open Columns Copies Spine Certificate Routes Forest Crown
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

def tip (d) := Numbered.mark d (ones 1)
def peak (V : Matrix) := V ++ [tip V.length]

structure Base (V : Matrix) : Prop where
  top : Std (peak V)
  pos : 0 < V.length
  slope : ∀ i, i < V.length → rows V 0 i = i
  core : Single V
  mid : ∀ i, 0 < i → i < V.length → 0 < rows V 1 i

theorem stampPeak (A : Matrix) :
    peak (Numbered.stamp 0 A) = Numbered.stamp 0 (A ++ [ones 1]) := by
  simp only [peak,Numbered.stampAppend,Numbered.size,Nat.zero_add,Numbered.stamp,tip]

theorem stampBase (a : Tree A) : Base (Numbered.stamp 0 A) := by
  obtain ⟨_,_,sl⟩ := Numbered.whole a.std a.ne
  refine ⟨by rw [stampPeak];exact Numbered.standard (treeNext a).1.std,by rw [Numbered.size];exact List.length_pos_iff.mpr a.ne,
    sl,(numberedTree a.std a.ne).single,?_⟩
  intro i u l
  rw [Numbered.size] at l
  rw [Numbered.readUp l 0]
  exact a.single i u l

@[simp] theorem peakLen (V) : (peak V).length = V.length+1 := by simp [peak]

theorem atTip (V j) : rows (peak V) j V.length = tip V.length j := by
  exact postRows V [tip V.length] j 0

theorem tipActive (V) : Active 1 (fun j => rows (peak V) j V.length) := by
  constructor
  · change 0 < rows (peak V) 1 V.length
    rw [atTip];exact Nat.zero_lt_one
  rintro (_|j) l
  · omega
  exact (atTip V (j+1)).trans (by simp [tip,Numbered.mark,ones,Nat.not_lt_of_ge (show 1 ≤ j by omega)])

theorem peakLimit (V) : Public.LimitAt (some (peak V)) :=
  ⟨_,peakLen _,1,(tipActive V).1⟩

def apex (V : Matrix) (t : Nat) := V ++ [tip t]

structure Slot (V : Matrix) (t : Nat) : Prop where
  top : Std (apex V t)
  pos : 0 < V.length
  depth : 0 < t
  core : Single V
  mid : ∀ i, 0 < i → i < V.length → rows V 0 i < t → 0 < rows V 1 i

def Visible (M : Rows) (d i : Nat) :=
  ∀ x, i < x → x < d → M 0 i < M 0 x

structure Hinge (V : Matrix) (t : Nat) : Prop where
  top : Std (apex V t)
  pos : 0 < V.length
  depth : 0 < t
  core : Single V
  mid : ∀ i, 0 < i → i < V.length → rows V 0 i < t →
    Visible (rows V) V.length i → 0 < rows V 1 i

theorem Slot.hinge (g : Slot V t) : Hinge V t :=
  ⟨g.top,g.pos,g.depth,g.core,fun i b l u _ => g.mid i b l u⟩

theorem Base.slot (v : Base V) : Slot V V.length :=
  ⟨v.top,v.pos,v.pos,v.core,fun i b l _ => v.mid i b l⟩

@[simp] theorem apexLen (V t) : (apex V t).length = V.length+1 := by simp [apex]

theorem apexTip (V t j) : rows (apex V t) j V.length = tip t j := by
  exact postRows V [tip t] j 0

theorem apexActive (V t) : Active 1 (fun j => rows (apex V t) j V.length) := by
  constructor
  · change 0 < rows (apex V t) 1 V.length
    rw [apexTip];exact Nat.zero_lt_one
  rintro (_|j) l
  · omega
  exact (apexTip V t (j+1)).trans (by simp [tip,Numbered.mark,ones,Nat.not_lt_of_ge (show 1 ≤ j by omega)])

theorem apexLimit (V t) : Public.LimitAt (some (apex V t)) :=
  ⟨_,apexLen _ _,1,(apexActive V t).1⟩

theorem Hinge.tree (g : Hinge V t) : Tree (apex V t) := by
  refine ⟨g.top,by simp [apex],?_⟩
  intro i v w
  rw [apexLen] at w
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ w) with l|l
  · rw [apex,preRows l];exact g.core i v l
  subst i;rw [apexTip];exact g.depth

theorem Slot.tree (g : Slot V t) : Tree (apex V t) :=
  g.hinge.tree

theorem Hinge.originDad (g : Hinge V t) : dad (rows (apex V t)) 1 V.length = some 0 := by
  let M := rows (apex V t)
  have q := g.top.domain.1 V.length (by simp)
  have z : M 1 V.length = 1 := apexTip V t 1
  have e : dad M 1 V.length = some 0 := by
    have a := q.canon 1 V.length (Nat.le_refl _)
    change M 1 _ = (dad M 1 _).elim _ _ at a
    cases d : dad M 1 V.length with
    | none => simp [d,z] at a
    | some s =>
      rcases Nat.eq_zero_or_pos s with r|r
      · rw [r]
      have l := (dadPath d).2
      have a0 := insideRank (priorRows (dadPath d).1 (by decide : 1 ≤ 2))
        (memLast M 0 V.length) l
      have b : M 0 V.length = t := apexTip _ _ _
      rw [b] at a0
      have v : 0 < M 1 s := by
        unfold M at a0 ⊢
        rw [apex,preRows l] at a0 ⊢
        apply g.mid s r l a0
        intro x u b
        have w := insideRank (priorRows (dadPath d).1 (by decide : 1 ≤ 2))
          (s:=x) (by simp [path];omega) u
        unfold M at w
        rwa [apex,preRows l,preRows b] at w
      change M 1 _ = (dad M 1 _).elim 0 (fun r => M 1 r + 1) at a
      simp [d,z] at a
      omega
  exact e

theorem Hinge.fs (g : Hinge V t) (k) :
    Public.FS (some (apex V t)) k (some (tower V t (k+1))) := by
  let M := rows (apex V t)
  have q := g.top.domain.1 V.length (by simp)
  have e := g.originDad
  obtain ⟨r,f⟩ := pickExists (q.canon 1) (apexActive V t).1
  obtain rfl := Nat.eq_zero_of_le_zero ((pickIn e f).1.bound (q.canon 1) e)
  have u := towerOutput q e (ordinaryRoot e).1 k
  have c : rows (apex V t) 0 V.length = t := apexTip _ _ _
  rw [Nat.sub_zero,c,starts g.top.domain.1,Nat.sub_zero,show cols (rows (apex V t)) 0 V.length = V
    from rowsPre V _,show cols (rows (apex V t)) 0 0 = [] from rfl,List.nil_append] at u
  rw [← u]
  exact .expand (apexLen _ _) (.copy 1 0 0 (apexActive V t) e f)

theorem Slot.fs (g : Slot V t) (k) :
    Public.FS (some (apex V t)) k (some (tower V t (k+1))) :=
  g.hinge.fs k

theorem Hinge.rise (g : Hinge V t) (a : Std A) (l : MatLT A (apex V t)) :
    MatLT A (graft V t A) := by
  have q : MatLT A (tower V t (A.length+1)) :=
    (g.fs A.length).beyond a l g.top.domain.1 (stdBounded g.top) (apexLimit V t) (Nat.le_refl _)
  exact (towerBelow (matAsym q)).resolve_right (fun v => (List.length_pos_iff.mp g.pos) v.2)

theorem Slot.rise (g : Slot V t) (a : Std A) (l : MatLT A (apex V t)) :
    MatLT A (graft V t A) :=
  g.hinge.rise a l

theorem Base.tree (g : Base V) : Tree (peak V) := g.slot.tree

theorem Base.fs (g : Base V) (k) :
    Public.FS (some (peak V)) k (some (tower V V.length (k+1))) := g.slot.fs k

theorem Base.rise (g : Base V) (a : Std A) (l : MatLT A (peak V)) :
    MatLT A (graft V V.length A) := g.slot.rise a l

#print axioms Slot.fs
#print axioms stampBase
#print axioms Base.fs
#print axioms Base.rise
end IHMS2.Spire
