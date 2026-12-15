import IHMS2Z2.BM4HistoryBridge
import IHMS2Bounds.ForestFactor

/-! Split a standard matrix at its second root. The split is primitive recursive
    on the decoded data, independent of a choice of forest factorization. -/
namespace IHMS2.History

open Columns Copies Engine Forest Routes Crown Primrec

variable {A B C : Columns.Matrix} {xs ys : List Columns.Matrix} {m k : Nat}

def insideTree (c : Col) : Bool := decide (0 < c 0)
def topTree (A : Columns.Matrix) := A.take 1 ++ A.tail.takeWhile insideTree
def tailTrees (A : Columns.Matrix) := A.tail.dropWhile insideTree

private theorem cutHere {D C : Columns.Matrix} (a : ∀ u ∈ D, insideTree u = true)
    (z : rows C 0 0 = 0) :
    (D ++ C).takeWhile insideTree = D ∧ (D ++ C).dropWhile insideTree = C := by
  induction D with
  | nil =>
    cases C with
    | nil => exact ⟨rfl,rfl⟩
    | cons w C =>
      have e : w 0 = 0 := by simpa [rows] using z
      simp [insideTree,e]
  | cons c D ih =>
    obtain ⟨p,q⟩ := ih (fun u h => a u (List.mem_cons_of_mem _ h))
    simp [a c List.mem_cons_self,p,q]

theorem cutTrees (t : Trees (A :: xs)) :
    topTree (A :: xs).flatten = A ∧ tailTrees (A :: xs).flatten = xs.flatten := by
  cases A with
  | nil => exact False.elim (t.head.ne rfl)
  | cons c D =>
    have a : ∀ u ∈ D, insideTree u = true := by
      intro u hu
      obtain ⟨i,l,rfl⟩ := List.mem_iff_getElem.mp hu
      have h := t.head.single (i+1) (by omega) (by simpa using l)
      simpa [insideTree,rows,List.getElem?_eq_getElem,l] using h
    obtain ⟨p,q⟩ := cutHere a t.tail.starts
    simp [topTree,tailTrees,p,q]

theorem cutValid (s : Std A) (b : Below m A) :
    Std (topTree A) ∧ Below m (topTree A) ∧ Std (tailTrees A) ∧ Below m (tailTrees A) := by
  obtain ⟨xs,t,o,rfl⟩ := factor s
  cases xs with
  | nil => exact ⟨.zero,b,.zero,b⟩
  | cons c cs =>
    rw [(cutTrees t).1,(cutTrees t).2]
    rw [List.flatten_cons] at b
    exact ⟨t.head.std,fun x hx => b x (List.mem_append_left _ hx),
      assemble t.tail (List.pairwise_cons.mp o).2,fun x hx => b x (List.mem_append_right _ hx)⟩

theorem cutDrop (s : Std A) (h : MatLT B A) : (tailTrees A).length < A.length := by
  obtain ⟨xs,t,_,rfl⟩ := factor s
  cases xs with
  | nil => cases h
  | cons c cs =>
    rw [(cutTrees t).2, List.flatten_cons, List.length_append]
    have := List.length_pos_iff.mpr t.head.ne
    omega

theorem cutSorted (s : Std A) : ¬MatLT (topTree A) (topTree (tailTrees A)) := by
  obtain ⟨xs,t,o,rfl⟩ := factor s
  cases xs with
  | nil => exact matIrrefl
  | cons c cs =>
    rw [(cutTrees t).1,(cutTrees t).2]
    cases cs with
    | nil => intro h; cases h
    | cons d ds =>
      rw [(cutTrees t.tail).1]
      exact (List.pairwise_cons.mp o).1 _ List.mem_cons_self

private theorem nilTop (s : A ≠ []) : MatLT [] A := by
  cases A with
  | nil => contradiction
  | cons => exact .shorter

theorem cutLex (a : Std A) (b : Std B) (l : MatLT A B) :
    MatLT (topTree A) (topTree B) ∨
      topTree A = topTree B ∧ MatLT (tailTrees A) (tailTrees B) := by
  obtain ⟨xs,t,_,rfl⟩ := factor a
  obtain ⟨ys,u,_,rfl⟩ := factor b
  cases (flattenSign t u).mp l with
  | nil =>
    rw [(cutTrees u).1]
    left
    exact nilTop u.head.ne
  | rel lt =>
    rw [(cutTrees t).1,(cutTrees u).1]
    exact .inl lt
  | cons lt =>
    rw [(cutTrees t).1,(cutTrees u).1,(cutTrees t).2,(cutTrees u).2]
    exact .inr ⟨rfl,lexFlatten lt t.tail u.tail⟩

theorem cutReflect (a : Std A) (b : Std B) (l : MatLT (topTree A) (topTree B)) :
    MatLT A B := by
  rcases matTri A B with g|e|g
  · exact g
  · subst B; exact False.elim (matIrrefl l)
  rcases cutLex b a g with k|⟨k,_⟩
  · exact False.elim (matAsym l k)
  rw [k] at l
  exact False.elim (matIrrefl l)

#print axioms cutValid
#print axioms cutLex
#print axioms cutReflect

open Z2BM4.CertifiedPresentation

private def interior (v : Vec) := insideTree (unpad v)

private theorem interiorPR : Primrec interior :=
  (nat_lt.comp (const 0) (option_getD.comp (list_getElem?.comp Primrec.id (const 0)) (const 0))).decide

private theorem commuteCut (d : Data) :
    (Engine.read d).takeWhile insideTree = Engine.read (d.takeWhile interior) ∧
    (Engine.read d).dropWhile insideTree = Engine.read (d.dropWhile interior) := by
  induction d with
  | nil => exact ⟨rfl,rfl⟩
  | cons v d ih =>
    have i : insideTree (unpad v) = interior v := rfl
    rcases ih with ⟨a,b⟩
    unfold Engine.read at *
    cases h : interior v <;> simp [i,h,a,b]

theorem dataPack {f : Nat → Data} (hf : Primrec f) (m : Nat) :
    Primrec (fun i => pack m (Engine.read (f i))) := by
  apply ((gridOfData hf).columns (const m) (const 0) (list_length.comp hf)).of_eq
  intro i
  exact congrArg (pack m) (colsOfLength (L := Engine.read (f i)) (by simp [Engine.read]))

theorem topPack (m : Nat) : Primrec (fun i => pack m (topTree (matrix m i))) := by
  have d : Primrec (data m) := dataPR.comp (const m) Primrec.id
  refine (dataPack (list_append.comp (list_take.comp (const 1) d)
    ((list_takeWhile interiorPR).comp (list_tail.comp d))) m).of_eq ?_
  intro i
  apply congrArg (pack m)
  have a := (commuteCut (data m i).tail).1
  unfold Engine.read at a
  simp only [matrix, topTree, Engine.read, List.map_append,← List.map_take,← List.map_tail,a]

theorem restPack (m : Nat) : Primrec (fun i => pack m (tailTrees (matrix m i))) := by
  have d : Primrec (data m) := dataPR.comp (const m) Primrec.id
  refine (dataPack ((list_dropWhile interiorPR).comp (list_tail.comp d)) m).of_eq ?_
  intro i
  apply congrArg (pack m)
  unfold matrix tailTrees Engine.read
  rw [← List.map_tail]
  exact (commuteCut (data m i).tail).2.symm

theorem cutBound (m i : Nat) :
    Std (topTree (matrix m i)) ∧ Below m (topTree (matrix m i)) ∧
    Std (tailTrees (matrix m i)) ∧ Below m (tailTrees (matrix m i)) :=
  cutValid (certified m i).1 (certified m i).2.1

def Lead (m i j : Nat) := MatLT (topTree (matrix m i)) (topTree (matrix m j))
def Rest (m i j : Nat) := tailTrees (matrix m i) = matrix m j
def Size (m i n : Nat) := (matrix m i).length = n

theorem leadPresents (m : Nat) : ∃ h : Binary, Presents h (Lead m) := by
  have w := blockPR (topPack m)
  have h : Primrec₂ (fun i j => vLT (block m (topTree (matrix m i)))
      (block m (topTree (matrix m j)))) := lex (w.comp fst) (w.comp snd)
  obtain ⟨r,hp,k⟩ := presentsBool h
  exact ⟨r,hp,fun i j => (k i j).trans (flatSign (cutBound m i).2.1 (cutBound m j).2.1)⟩

theorem restPresents (m : Nat) : ∃ t : Binary, Presents t (Rest m) := by
  have eq : Primrec₂ (fun i j => decide (pack m (tailTrees (matrix m i)) = data m j)) :=
    (Primrec.eq.comp ((restPack m).comp fst) (dataPR.comp (const m) snd)).decide
  obtain ⟨r,hp,k⟩ := presentsBool eq
  refine ⟨r,hp,fun i j => (k i j).trans ?_⟩
  change decide (pack m (tailTrees (matrix m i)) = data m j) = true ↔ _
  rw [decide_eq_true_eq,(certified m j).2.2]
  refine ⟨fun g => ?_,fun g => congrArg (pack m) g⟩
  have a := congrArg Engine.read g
  rw [packId (cutBound m i).2.2.2,packId (certified m j).2.1] at a
  exact a

theorem sizePresents (m : Nat) : ∃ l : Binary, Presents l (Size m) := by
  have eq : Primrec₂ (fun i n => decide ((data m i).length = n)) :=
    (Primrec.eq.comp (list_length.comp (dataPR.comp (const m) fst)) snd).decide
  obtain ⟨r,hp,k⟩ := presentsBool eq
  refine ⟨r,hp,fun i j => (k i j).trans ?_⟩
  simp [Size,matrix,Engine.read]

#print axioms leadPresents
#print axioms restPresents
#print axioms sizePresents
end IHMS2.History
