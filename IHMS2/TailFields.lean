import IHMS2.PreviousSibling

namespace IHMS2.Engine
open Columns Copies Spine
variable {M N : Rows} {L R : Matrix} {p n k i j b s r d t x y h u w m : Nat}

def Fits (M : Rows) (w n : Nat) := ∀ x, x < w → ∀ j, n ≤ j → M j x = 0

theorem belowRows (a : Below n L) : Fits (rows L) L.length n := by
  intro x v j l
  simp [rows,List.getElem?_eq_getElem v,a _ (List.getElem_mem v) j l]

theorem colsBelow (a : Fits M w n) (fit : x+t ≤ w) : Below n (cols M x t) := by
  intro z m j l
  obtain ⟨i,b,rfl⟩ := List.mem_map.mp m
  have := List.mem_range.mp b
  exact a _ (by omega) _ l

def upper (M : Rows) (h x : Nat) : Col := fun i => M (h+1+i) x

def slice (M : Rows) (n h x : Nat) := pad (n-(h+1)) (upper M h x)

theorem upperEnds (a : Fits M w n) (l : x < w) : Ends (n-(h+1)) (upper M h x) :=
  fun _ t => a x l _ (by omega)

theorem sliceEq (a : Fits M w n) (l : x < w) (t : y < w) :
    slice M n h x = slice M n h y ↔ TailEq M h x y := by
  rw [slice,slice,padEq (upperEnds a l) (upperEnds a t)]
  constructor
  · intro eq j f
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : h+1 ≤ j)
    exact congrFun eq i
  intro eq;funext i;exact eq _ (by omega)

theorem orderIff : ¬ColLT (upper M h x) (upper M h y) ↔ OrderedTail M h x y := by
  constructor
  · intro no j b eq
    apply Nat.le_of_not_gt;intro t
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : h+1 ≤ j)
    exact no ⟨k,fun i l => eq _ (by omega) (by omega),t⟩
  rintro f ⟨k,v,t⟩
  apply Nat.not_lt_of_ge (f (h+1+k) (by omega) ?_) t
  intro j low high
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : h+1 ≤ j)
  exact v i (by omega)

theorem sliceSign (a : Fits M w n) (l : x < w) (t : y < w) :
    vLT (slice M n h x) (slice M n h y) ≠ true ↔ OrderedTail M h x y := by
  rw [slice,slice,Ne,padSign (upperEnds a l) (upperEnds a t),orderIff]

def agrees (M : Rows) (n j x : Nat) : Bool :=
  match sibling M j x with
  | none => true
  | some y => !vLT (slice M n j y) (slice M n j x)

theorem agreesIff (a : Fits M w n) (l : x < w) :
    agrees M n j x = true ↔ ∀ u, sibling M j x = some u → OrderedTail M j u x := by
  unfold agrees
  cases e : sibling M j x with
  | none => simp
  | some y =>
    have yp := (siblingSpec e).2
    simpa using sliceSign (h:=j) a (Nat.lt_trans yp l) l

def checks (M : Rows) (w n : Nat) :=
  ((List.range w).all fun x => (List.range n).all fun j =>
    M j x == (parent M j x).elim 0 (fun t => M j t + 1)) &&
    ((List.range (n-1)).all fun j => (List.range w).all fun x => agrees M n j x)

theorem checksIff (a : Fits M w n) :
    checks M w n = true ↔ ∀ p, p < w → Mountain M p := by
  simp only [checks,Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq,parentEq]
  constructor
  · rintro ⟨depth,test⟩ p pw
    constructor
    · intro j x xp
      rcases Nat.lt_or_ge j n with l|l
      · exact depth x (by omega) j l
      have z := a x (by omega) j l
      rw [dadWhenZero z,z];rfl
    intro j u x xp pair
    rcases Nat.lt_or_ge j (n-1) with low|high
    · apply allSiblings (p:=p) _ xp pair
      intro y v
      exact (agreesIff a (by omega : y < w)).mp (test j low y (by omega))
    intro k y _
    rw [a x (by omega) k (by omega)]
    exact Nat.zero_le _
  intro b
  refine ⟨fun x l j _ => (b _ l).canon j x (Nat.le_refl _),?_⟩
  intro j _ x l
  apply (agreesIff a l).mpr
  intro u e
  exact (b _ l).law j u x (Nat.le_refl _) (siblingSpec e).1

#print axioms sliceEq
#print axioms sliceSign
#print axioms checksIff
end IHMS2.Engine
