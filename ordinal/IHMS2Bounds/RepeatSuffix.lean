import IHMS2Bounds.OmegaRows
namespace IHMS2.Ridge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem takeStd (a : Std A) (l : B <+: A) : Std B := by
  obtain ⟨n,u⟩ := stdBounded a
  exact walkStd a (trim ⟨a.domain.1,u⟩ l)

theorem bareTip (g : Hinge V t) : Std (V ++ [liftRow t zero]) := by
  have w : Std (tower V t 2) := .move g.top (g.fs 1)
  apply takeStd w
  have y := g.pos
  have z := starts g.top.domain.1
  simp only [apex,preRows y] at z
  simp only [tower,graft,liftWord,List.map_nil,List.append_nil]
  cases V with
  | nil => simp at y
  | cons c cs =>
    have cc : c = zero := funext z
    subst c
    exact ⟨cs.map (liftRow t),by simp⟩

def LastAt (A : Matrix) (d n : Nat) :=
  d < A.length ∧ rows A 0 d = n ∧ ∀ i, d < i → i < A.length → n < rows A 0 i

theorem repeatSuffix (a : Std (A ++ [liftRow (n+1) zero])) (u : LastAt A d n) :
    Std (A ++ cols (rows A) d (A.length-d)) := by
  let L := A ++ [liftRow (n+1) zero]
  let M := rows L
  have mt : Mountain M A.length := a.domain.1 _ (by simp)
  have l : L.length = A.length+1 := by simp [L]
  have last (j) : M j A.length = liftRow (n+1) zero j := by
    exact postRows A [liftRow (n+1) zero] j 0
  have eq : M 0 A.length = n+1 := (last 0).trans (Nat.zero_add _)
  have h : Active 0 (fun j => M j A.length) := by
    refine ⟨by change 0 < M 0 A.length;omega,?_⟩
    intro j w
    simp [last,liftRow,zero,inc,Nat.ne_of_gt w]
  obtain ⟨r,f⟩ := pickExists (mt.canon 0) h.1
  have e : dad M 0 A.length = some d := by
    have b := mt.canon 0 A.length (Nat.le_refl _)
    cases w : dad M 0 A.length with
    | none => simp [eq,w] at b
    | some s =>
      have sl := (dadPath w).2
      have c : M 0 s = n := by simpa [w,eq] using b.symm
      have z : M 0 d = n := (preRows u.1 _ _).trans u.2.1
      rcases Nat.lt_trichotomy s d with v|rfl|v
      · have x := insideRank (dadPath w).1 (s:=d) (by simp [path];have := u.1;omega) v
        omega
      · rfl
      have x := u.2.2 _ v sl
      rw [show M 0 s = rows A 0 s from preRows sl _ _] at c
      omega
  obtain rfl : r = d := zeroPick (mt.canon _) e f
  have y : Std (output M 0 A.length r r 1) := .move a (.expand l (.copy _ _ _ h e f))
  have pre : cols M 0 A.length = A := rowsPre _ _
  rw [output,pre,Nat.one_mul] at y
  have c : cols (blockStream M 0 A.length r r) 0 (A.length-r) =
      cols (rows A) r (A.length-r) := by
    apply List.map_congr_left
    intro i m
    have il := List.mem_range.mp m
    funext j
    simp only [Nat.zero_add,blockStream,Nat.mod_eq_of_lt il,
      actualColumn (mt.canon _) e (ordinaryRoot e).1,drop,Nat.not_lt_zero,
      false_and,if_false,Nat.add_zero]
    exact preRows (by omega) _ _
  rwa [c] at y

#print axioms bareTip
#print axioms repeatSuffix
end IHMS2.Ridge
