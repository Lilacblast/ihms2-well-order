import IHMS2Z2.BM4HistoryForest

/-! A numerical rank for comparisons that do not increase width. The radix
    depends on the word, so no global bound on the entries is required. -/
namespace IHMS2.History

open Columns Copies Engine Forest Routes Crown Primrec

variable {A B C : Columns.Matrix} {xs ys : List Columns.Matrix} {m k : Nat}

open Certificate Z2BM4.CertifiedPresentation

def digits (b i : Nat) (w : Vec) := w.foldl (fun n d => n*b+d) i

private theorem lessDigit {b c i j x y : Nat} (bc : b ≤ c) (ij : i < j) (xb : x < b) :
    i*b+x < j*c+y := by
  calc
    i*b+x < i*b+b := Nat.add_lt_add_left xb _
    _ = (i+1)*b := (Nat.succ_mul i b).symm
    _ ≤ j*c := Nat.mul_le_mul ij bc
    _ ≤ _ := Nat.le_add_right _ _

private theorem largerStart {b c : Nat} (bc : b ≤ c) {v w : Vec}
    (h : v.length = w.length) (hv : ∀ x ∈ v, x < b) {i j : Nat} (ij : i < j) :
    digits b i v < digits c j w := by
  induction v generalizing w i j with
  | nil =>
    have := List.length_eq_zero_iff.mp h.symm
    subst w
    exact ij
  | cons x v ih =>
    cases w with
    | nil => simp at h
    | cons y w =>
      exact ih (Nat.succ.inj h) (fun n hn => hv n (List.mem_cons_of_mem _ hn))
        (lessDigit (y := y) bc ij (hv _ List.mem_cons_self))

private theorem shorterWord {b c : Nat} (bc : b ≤ c) (two : 2 ≤ c)
    {v w : Vec} (h : v.length < w.length) (hv : ∀ x ∈ v, x < b)
    {j : Nat} (pos : 0 < j) : digits b 1 v < digits c j w := by
  induction w generalizing j with
  | nil => simp at h
  | cons y w ih =>
    have a : 1 < j*c+y := by
      have e : 1*2 ≤ j*c := Nat.mul_le_mul pos two
      omega
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|e
    · exact largerStart bc e hv a
    exact ih e (Nat.lt_trans (by decide) a)

private theorem equalWidth {b : Nat} {v w : Vec} (h : v.length = w.length)
    (hv : ∀ x ∈ v, x < b) (lt : vLT v w = true) (i : Nat) :
    digits b i v < digits b i w := by
  induction v generalizing w i with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp h.symm
    contradiction
  | cons x v ih =>
    cases w with
    | nil => simp at h
    | cons y w =>
      have tail := fun n hn => hv n (List.mem_cons_of_mem x hn)
      rw [vPair] at lt
      rcases lt with xy|⟨rfl,e⟩
      · exact largerStart (Nat.le_refl _) (Nat.succ.inj h) tail (Nat.add_lt_add_left xy (i*b))
      exact ih (Nat.succ.inj h) tail e (i*b+x)

theorem blockLength (m : Nat) (A : Columns.Matrix) : (block m A).length = (m+1)*A.length := by
  induction A with
  | nil => simp [block]
  | cons a A ih =>
    change (0 :: (pad m a ++ block m A)).length = _
    simp only [List.length_cons,List.length_append,padLength,ih,Nat.mul_succ]
    omega

theorem smallDigits (m i : Nat) : ∀ x ∈ word m i, x < (word m i).length + 2 := by
  rw [wordBlock,blockLength]
  intro x hx
  obtain ⟨w,hw,k⟩ := List.mem_flatten.mp hx
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
  rcases List.mem_cons.mp k with rfl|t
  · omega
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp t
  obtain ⟨p,hp,rfl⟩ := List.mem_iff_getElem.mp hc
  have a := positionBound (certified m i).1.domain.1 hp j
  simp only [rows,List.getElem?_eq_getElem hp, Option.getD_some] at a
  have b : (matrix m i).length ≤ (m+1)*(matrix m i).length :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

def widthScore (m i : Nat) := digits ((word m i).length+2) 1 (word m i)

theorem widthPresents (m : Nat) :
    ∃ r : Binary, Presents r (fun i n => widthScore m i = n) := by
  have w : Primrec (word m) := wordPR.comp (const m) Primrec.id
  have b : Primrec (fun i => (word m i).length+2) := nat_add.comp (list_length.comp w) (const 2)
  have d : Primrec (widthScore m) :=
    list_foldl (h := fun i v => v.1 * ((word m i).length+2) + v.2)
      w (const 1) (nat_add.comp (nat_mul.comp (fst.comp snd) (b.comp fst)) (snd.comp snd))
  have eq : Primrec₂ (fun i n => decide (widthScore m i = n)) :=
    (Primrec.eq.comp (d.comp fst) snd).decide
  obtain ⟨r,hp,k⟩ := presentsBool eq
  exact ⟨r,hp,fun i j => (k i j).trans (by simp)⟩

theorem widthMono (m i j : Nat) (l : MatLT (matrix m i) (matrix m j))
    (e : (matrix m i).length ≤ (matrix m j).length) : widthScore m i < widthScore m j := by
  have le : (word m i).length ≤ (word m j).length := by
    rw [wordBlock,wordBlock,blockLength,blockLength]
    exact Nat.mul_le_mul_left _ e
  unfold widthScore
  rcases Nat.eq_or_lt_of_le le with a|a
  · rw [← a]
    exact equalWidth a (smallDigits m i) ((testIff m i j).mpr l) 1
  exact shorterWord (Nat.add_le_add_right le _) (by omega) a (smallDigits m i) (by decide)

#print axioms widthPresents
#print axioms widthMono
end IHMS2.History
