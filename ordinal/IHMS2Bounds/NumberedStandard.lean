import IHMS2Bounds.NumberedZeroTrial
import IHMS2Bounds.DecideStandard
namespace IHMS2.Numbered
open Columns Copies Spine Certificate
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m a : Nat}
theorem readUp (l : i < L.length) (j) : rows (stamp 0 L) (j+1) i = rows L j i := by
  rw [asCols,colsRead _ l];rfl

theorem liftTests (z : Tests L) : Tests (stamp 0 L) := by
  intro Y p h len g o inc off
  rw [size] at len
  have low : rows (stamp 0 L) 0 p = p := by simpa using chain len 0
  cases h with
  | zero =>
    have l := legalCols (M:=Y) (w:=p+1) (fun _ b => g.shorter (Nat.le_of_lt_succ b))
    have u := positionBound l (show p < _ by simp) 0
    rw [colsRead _ (Nat.lt_succ_self p),inc,low] at u;omega
  | succ h =>
    let V : Rows := fun j => Y (j+1)
    have eq : SameUntil Y (line 0 V) (p+1) := by
      rintro i l (_|j)
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with b|b
        · rw [o.pre _ b,chain (Nat.lt_trans b len)];rfl
        subst i;rw [o.below _ (by omega),low];simp [line]
      rfl
    have t := eq.legal (Nat.lt_succ_self _) g
    have v := (mountain _ _).mp t
    have u : Unchanged V (rows L) h p :=
      ⟨fun i b j => (o.pre i b (j+1)).trans (readUp (Nat.lt_trans b len) j),
        fun j b => (o.below (j+1) (by omega)).trans (readUp len _)⟩
    rw [readUp len] at inc
    obtain ⟨k,B,f,c⟩ := z V p h len v u inc (fun j b => off (j+1) (by omega))
    obtain ⟨j,D,d,q⟩ := dominates v f
    refine ⟨j,D,d.transfer t eq.flip,?_⟩
    intro bad
    rcases matTri B L with e|e|e
    · exact c e
    · subst B;exact q bad
    exact q (matTrans bad (increasing e 0))

theorem standard (g : Public.Standard (some L)) : Public.Standard (some (stamp 0 L)) := by
  obtain ⟨l,⟨n,b⟩,t⟩ := standardTests.mp g
  exact standardTests.mpr ⟨(legal L).mpr l,⟨_,numberedBound 0 b⟩,liftTests t⟩

/-- On nonempty arguments the new P0 tree is a single path. -/
theorem whole (g : Public.Standard (some L)) (ne : L ≠ []) :
    Public.Standard (some (stamp 0 L)) ∧ stamp 0 L ≠ [] ∧
    ∀ i, i < (stamp 0 L).length → rows (stamp 0 L) 0 i = i := by
  refine ⟨standard g,List.length_pos_iff.mp (by rw [size];exact List.length_pos_iff.mpr ne),?_⟩
  intro i t
  rw [size] at t
  simpa using chain t 0

#print axioms liftTests
#print axioms standard
#print axioms whole

open Engine
#guard validate [[0],[1],[0],[0],[1]]
#guard failure [[0],[1],[0],[0],[1]] == some 3
#guard accept [[0],[1,1],[2],[3],[4,1]]
#guard accept [[0],[1],[1],[0],[1]]
#guard accept [[0],[1,1],[2,1],[3],[4,1]]
#guard step (some [[0],[1],[1],[0],[1]]) 1 == some [[0],[1],[1],[0],[0]]
#guard step (some [[0],[1,1],[2,1],[3],[4,1]]) 1 ==
  some [[0,0],[1,1],[2,1],[3,0],[4,0],[5,1],[6,1],[7,0]]
end IHMS2.Numbered
