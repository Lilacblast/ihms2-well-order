import IHMS2Bounds.TipLevels
namespace IHMS2.Ledge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

def double : Col := fun j => ones 2 j + ones 2 j
def pair (V : Matrix) := V ++ [ones 2,double]
def stair : Rows := fun j i => tip (i+1) j
def flight (V : Matrix) (k : Nat) := V ++ cols stair 0 k

structure Launch (V : Matrix) : Prop where
  top : Std (pair V)
  pos : 0 < V.length
  fill : Filled 2 V

structure Reset (V : Matrix) : Prop where
  top : Std (pair V)
  pos : 0 < V.length
  core : Single V

theorem Launch.reset (g : Launch V) : Reset V :=
  ⟨g.top,g.pos,fun i u l => g.fill i u l 0 (by decide)⟩

@[simp] theorem pairLen (V) : (pair V).length = V.length+1+1 := by simp [pair]

theorem pairLast (V j) : rows (pair V) j (V.length+1) = double j := postRows _ _ _ _

theorem pairBefore (V j) : rows (pair V) j V.length = ones 2 j := by
  exact postRows V [ones 2,double] j 0

theorem pairActive (V) : Active 1 (fun j => rows (pair V) j (V.length+1)) := by
  constructor
  · simp [pairLast,double,ones]
  intro j b
  simp [pairLast,double,ones,Nat.not_lt_of_ge b]

theorem Reset.topTree (g : Reset V) : Tree (pair V) := by
  refine ⟨g.top,by simp [pair],?_⟩
  intro i b l
  rw [pairLen] at l
  rcases Nat.lt_trichotomy i V.length with t|rfl|t
  · rw [pair,preRows t];exact g.core i b t
  · rw [pairBefore];exact Nat.zero_lt_one
  obtain rfl : i = V.length+1 := by omega
  rw [pairLast];exact Nat.zero_lt_succ _

theorem Launch.topTree (g : Launch V) : Tree (pair V) :=
  g.reset.topTree

theorem Reset.root (g : Reset V) (l : r < V.length+1)
    (m : r ∈ path (rows (pair V)) 1 (V.length+1)) (w : rows (pair V) 1 r = 1) :
    r = V.length := by
  apply Nat.le_antisymm (Nat.le_of_lt_succ l)
  apply Nat.le_of_not_gt
  intro b
  have a := insideRank m (s:=V.length) (by simp [path];omega) b
  rw [pairBefore] at a
  rcases Nat.eq_zero_or_pos r with rfl|u
  · rw [starts g.top.domain.1] at w;omega
  exact Nat.not_le_of_lt a (g.topTree.single _ u (by rw [pairLen];omega))

theorem Launch.root (g : Launch V) (l : r < V.length+1)
    (m : r ∈ path (rows (pair V)) 1 (V.length+1)) (w : rows (pair V) 1 r = 1) :
    r = V.length :=
  g.reset.root l m w

theorem Reset.dad (g : Reset V) :
    Copies.dad (rows (pair V)) 1 (V.length+1) = some V.length := by
  have a := (g.top.domain.1 (V.length+1) (by simp)).canon 1 (V.length+1) (Nat.le_refl _)
  have u : rows (pair V) 1 (V.length+1) = 2 := pairLast _ _
  cases e : Copies.dad (rows (pair V)) 1 (V.length+1) with
  | none => simp [e,u] at a
  | some r =>
    simp [u,e] at a
    rw [g.root (dadPath e).2 (priorRows (dadPath e).1 (by decide)) a]

theorem Launch.dad (g : Launch V) :
    Copies.dad (rows (pair V)) 1 (V.length+1) = some V.length :=
  g.reset.dad

theorem Reset.pick (g : Reset V) :
    IsPicked (rows (pair V)) 1 (V.length+1) V.length := by
  have m := g.top.domain.1 (V.length+1) (by simp)
  obtain ⟨r,f⟩ := pickExists (m.canon 1) (pairActive V).1
  have t := (pickIn g.dad f).1
  have w := zeroDelta (m.canon _) g.dad t
  have u : rows (pair V) 1 (V.length+1) = 2 := pairLast _ _
  rwa [g.root (t.candidate (m.canon _) g.dad).1 t.2 (by omega)] at f

theorem Launch.pick (g : Launch V) :
    IsPicked (rows (pair V)) 1 (V.length+1) V.length :=
  g.reset.pick

theorem Reset.stream (g : Reset V) (j i) :
    blockStream (rows (pair V)) 1 (V.length+1) V.length V.length j i =
      stair j (1+i) := by
  have m := g.top.domain.1 (V.length+1) (by simp)
  rw [streamRead m g.dad (ordinaryRoot g.dad).1]
  simp only [Nat.add_sub_cancel_left,Nat.mod_one,Nat.div_one,Nat.add_zero,pairBefore,pairLast,
    double,stair,tip,Numbered.mark,inc]
  cases j with
  | zero => simp [ones];omega
  | succ j => simp [ones];split <;> split <;> omega

theorem Launch.stream (g : Launch V) (j i) :
    blockStream (rows (pair V)) 1 (V.length+1) V.length V.length j i =
      stair j (1+i) :=
  g.reset.stream j i

#print axioms Launch.pick
#print axioms Launch.stream
end IHMS2.Ledge
