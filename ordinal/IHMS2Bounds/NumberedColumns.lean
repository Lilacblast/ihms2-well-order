import IHMS2Bounds.GreedySize
namespace IHMS2.Numbered
open Columns Copies Spine Certificate
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m a : Nat}
/-- Give column i the new bottom coordinate a+i. -/
def line (a : Nat) (M : Rows) : Rows
  | 0 => fun i => a+i
  | j+1 => M j

def mark (a : Nat) (c : Col) : Col
  | 0 => a
  | j+1 => c j

def stamp : Nat → Matrix → Matrix
  | _,[] => []
  | a,c::cs => mark a c :: stamp (a+1) cs

@[simp] theorem size (a : Nat) (L) : (stamp a L).length = L.length := by
  induction L generalizing a with
  | nil => rfl
  | cons _ _ ih => simp [stamp,ih]

theorem increasing (l : MatLT A B) (a) : MatLT (stamp a A) (stamp a B) := by
  induction l generalizing a with
  | shorter => exact .shorter
  | first t =>
    obtain ⟨j,u,v⟩ := t
    refine .first ⟨j+1,?_,v⟩
    rintro (_|i) b
    · rfl
    exact u i (by omega)
  | rest _ ih => exact .rest (ih _)

@[simp] theorem sign (a A B) : MatLT (stamp a A) (stamp a B) ↔ MatLT A B := by
  refine ⟨fun v => ?_,fun t => increasing t _⟩
  rcases matTri A B with h|h|h
  · exact h
  · subst B;exact False.elim (matIrrefl v)
  exact False.elim (matAsym v (increasing h _))

theorem stampAppend (a A B) :
    stamp a (A ++ B) = stamp a A ++ stamp (a + A.length) B := by
  induction A generalizing a with
  | nil => rfl
  | cons c cs ih => simp [stamp,ih,Nat.add_assoc,Nat.add_comm 1]

theorem stampCols (M : Rows) (a i w) :
    stamp (a+i) (cols M i w) = cols (line a M) i w := by
  induction w generalizing i with
  | zero => rfl
  | succ w ih =>
    rw [stepCols,stepCols (line a M),stamp,Nat.add_assoc,ih]
    congr 1;funext j;cases j <;> rfl

theorem asCols (A) : stamp 0 A = cols (line 0 (rows A)) 0 A.length := by
  simpa only [Nat.add_zero,rowsCols] using stampCols (rows A) 0 0 A.length

theorem dropLine (M : Rows) (a i) : drop (line a M) i = line (a+i) (drop M i) := by
  funext j x
  cases j with
  | zero => simp only [drop,line,Nat.add_assoc]
  | succ => rfl

theorem numberedBound (a : Nat) (g : Below n L) : Below (n+1) (stamp a L) := by
  induction L generalizing a with
  | nil => simp [Below,stamp]
  | cons c cs ih =>
    intro z e j l
    rw [stamp,List.mem_cons] at e
    rcases e with rfl|e
    · cases j with
      | zero => omega
      | succ j => exact g c List.mem_cons_self j (by omega)
    exact ih _ (fun x h => g x (List.mem_cons_of_mem _ h)) _ e _ l

theorem chain (h : i < L.length) (a) : rows (stamp a L) 0 i = a+i := by
  have z : stamp a L = cols (line a (rows L)) 0 L.length := by
    simpa only [Nat.add_zero,rowsCols] using stampCols (rows L) a 0 L.length
  rw [z,colsRead _ h];rfl

#print axioms sign
#print axioms asCols
#print axioms numberedBound
#print axioms chain
end IHMS2.Numbered
