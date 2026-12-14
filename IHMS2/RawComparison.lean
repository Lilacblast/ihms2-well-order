import IHMS2.VectorOrder

namespace IHMS2.Engine
open Columns Copies Spine
variable {M N : Rows} {L R : Matrix} {p n k i j b s r d t x y h u w m : Nat}

variable {v w g a : Vec} {c e : Col}

def Ends (n : Nat) (c : Col) := ∀ j, n ≤ j → c j = 0

@[simp] theorem padLength (n c) : (pad n c).length = n := by simp [pad]

theorem padAt (c : Col) (l : i < n) : unpad (pad n c) i = c i := by
  simp [unpad,pad,List.getElem?_range l]

theorem padEnds (c : Col) (n) : Ends n (unpad (pad n c)) := by
  intro i l;unfold unpad
  rw [List.getElem?_eq_none (by simpa using l)];rfl

theorem padId (a : Ends n c) : unpad (pad n c) = c := by
  funext i
  rcases Nat.lt_or_ge i n with l|l
  · exact padAt c l
  rw [padEnds c n i l,a i l]

theorem padEq (a : Ends n c) (b : Ends n e) : pad n c = pad n e ↔ c = e :=
  ⟨fun t => by rw [← padId a,t,padId b],fun t => congrArg (pad n) t⟩

theorem padNext (c : Col) (n : Nat) :
    pad (n+1) c = c 0 :: pad n (fun j => c (j+1)) := by
  simp [pad,List.range_succ_eq_map,Function.comp_def]

theorem padSign (a : Ends n c) (b : Ends n e) : vLT (pad n c) (pad n e) = true ↔ ColLT c e := by
  induction n generalizing c e with
  | zero =>
    have eq : c = e := by funext j;rw [a j (Nat.zero_le j),b j (Nat.zero_le j)]
    subst e;exact iff_of_false (by simp [pad,vLT,List.lex]) colIrrefl
  | succ n ih =>
    rw [colHead,padNext,padNext,vPair,ih (fun _ l => a _ (Nat.succ_le_succ l))
      (fun _ l => b _ (Nat.succ_le_succ l))]

theorem packId (t : Below n L) : read (pack n L) = L := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    change unpad (pad n c) :: read (pack n L) = _
    rw [padId (t c List.mem_cons_self),ih (fun z hz => t z (List.mem_cons_of_mem _ hz))]

theorem vJoin (l : v.length = w.length) :
    vLT (v++g) (w++a) = true ↔ vLT v w = true ∨ (v = w ∧ vLT g a = true) := by
  induction v generalizing w with
  | nil =>
    have eq : w = [] := List.length_eq_zero_iff.mp l.symm
    subst w;simp [vLT,List.lex]
  | cons x v ih =>
    cases w with
    | nil => simp at l
    | cons y w =>
      simp only [List.cons_append,vPair,ih (Nat.succ.inj l),List.cons.injEq]
      by_cases b : x = y <;> simp [b,or_assoc,and_assoc]

def block (n : Nat) (L : Matrix) := (L.map (fun c => 0 :: pad n c)).flatten

theorem blockNonempty (n c L) : block n (c::L) ≠ [] := by simp [block]

theorem flatSign (a : Below n L) (b : Below n R) :
    vLT (block n L) (block n R) = true ↔ MatLT L R := by
  induction L generalizing R with
  | nil =>
    cases R
    · exact iff_of_false (by simp [vLT,block,List.lex]) matIrrefl
    exact iff_of_true rfl .shorter
  | cons c L ih =>
    cases R with
    | nil => exact iff_of_false (by simp [vLT,block,List.lex]) (by intro x;cases x)
    | cons e R =>
      have ac : Ends n c := a c List.mem_cons_self
      have be : Ends n e := b e List.mem_cons_self
      have eq := ih (R:=R) (fun t m => a t (List.mem_cons_of_mem _ m))
        (fun t m => b t (List.mem_cons_of_mem _ m))
      change vLT (0 :: (pad n c ++ block n L)) (0 :: (pad n e ++ block n R)) = true ↔ _
      rw [vPair,vJoin (by simp : (pad n c).length = (pad n e).length),
        padSign ac be,padEq ac be,eq,matPair]
      simp

theorem rawSign (a : Below n L) (b : Below n R) (dummy : Vec) :
    vLT (dummy ++ block n L) (dummy ++ block n R) = true ↔ MatLT L R := by
  have irr : vLT dummy dummy ≠ true := by
    induction dummy with
    | nil => decide
    | cons x xs ih => simp [vPair,ih]
  rw [vJoin rfl,flatSign a b]
  simp [irr]

#print axioms packId
#print axioms padSign
#print axioms rawSign
end IHMS2.Engine
