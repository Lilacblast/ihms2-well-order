import IHMS2.ArrayWell
import IHMS2Bounds.OrderLimit
namespace IHMS2.Engine
open Columns Copies
variable {M N : Rows} {L R T : Matrix} {p n k i j b s r d t x y h u w m : Nat}
variable {a b' : Data} {X Y Z : Option Data}
def isLimit : Option Data → Bool
  | none => true
  | some a => (a.getLast?.getD []).any (fun x => 0 < x)

theorem hasPositive (v : Vec) :
    v.any (fun x => 0 < x) = true ↔ ∃ j, 0 < unpad v j := by
  simp only [List.any_eq_true,decide_eq_true_eq,List.mem_iff_getElem?,unpad]
  constructor
  · rintro ⟨x,⟨j,e⟩,t⟩;exact ⟨j,by rw [e];exact t⟩
  rintro ⟨j,t⟩
  cases e : v[j]? with
  | none => rw [e] at t;cases t
  | some x => rw [e] at t;exact ⟨x,⟨j,e⟩,t⟩

theorem isLimitIff (X) : isLimit X = true ↔ Public.LimitAt (decode X) := by
  cases X with
  | none => exact iff_of_true rfl trivial
  | some a =>
    cases a with
    | nil => simp [isLimit,decode,Public.LimitAt,read]
    | cons v vs =>
      have r (j) : rows (read (v::vs)) j vs.length =
          unpad ((v::vs).getLast?.getD []) j := by
        rw [List.getLast?_eq_getElem?]
        simp only [rows,read,List.getElem?_map,List.length_cons,Nat.succ_sub_one]
        cases (v::vs)[vs.length]? <;> rfl
      rw [isLimit,hasPositive]
      constructor
      · rintro ⟨j,t⟩;exact ⟨vs.length,readLen _,j,by rw [r];exact t⟩
      intro vlim
      obtain ⟨j,t⟩ := Public.LimitAt.active (L:=read (v::vs)) (p:=vs.length) (readLen _) vlim
      rw [r] at t;exact ⟨j,t⟩

theorem fsIndex (x : Term) (i j : Nat) :
    prec (fs x i) (fs x j) ↔ isLimit x.val = true ∧ i < j := by
  rw [precValue,isLimitIff]
  exact (fsExact x i).strictIff (value x).property (fsExact x j)

theorem fsUpper (x y : Term) (v : isLimit x.val = true) :
    (∀ k, ¬ prec y (fs x k)) ↔ ¬ prec y x := by
  simp only [precValue]
  rw [show Public.smaller (value y) (value x) =
    Public.Earlier (value y).val (value x).val from rfl,
    ← Public.FS.supremum (value x).property ((isLimitIff _).mp v) (value y).property]
  constructor
  · intro l k C f;rw [f.unique (fsExact x k)];exact l k
  exact fun l k => l k _ (fsExact x k)

theorem orderLimit (x : Term) : isLimit x.val = true ↔
    (∃ y, prec y x) ∧ ∀ y, prec y x → ∃ z, prec y z ∧ prec z x := by
  constructor
  · intro v
    have ev := (isLimitIff _).mp v
    have le (k) : prec (fs x k) x :=
      (precValue _ _).mpr ((fsExact x k).descends (value x).property ev.nonzero)
    refine ⟨⟨_,le 0⟩,fun y p => ?_⟩
    apply Classical.byContradiction;intro n
    exact (fsUpper x y v).mp (fun k q => n ⟨_,q,le k⟩) p
  rintro ⟨⟨y,l⟩,noLast⟩
  have nz : (value x).val ≠ some [] := by
    have t : Public.Earlier (value y).val (value x).val := (precValue _ _).mp l
    intro e;rw [e] at t
    cases d : (value y).val with
    | none => rw [d] at t;cases t
    | some L => rw [d] at t;change MatLT L [] at t;cases t
  rw [isLimitIff]
  apply Classical.byContradiction;intro n
  have prev := (fsExact x 0).previous (value x).property nz n
  obtain ⟨z,q,t⟩ := noLast _ ((precValue _ _).mpr prev.2.1)
  exact prev.2.2 _ (value z).property ((precValue _ _).mp t) ((precValue _ _).mp q)

theorem fsCross (x y : Term) (v : isLimit x.val = true) (l : prec y x)
    (e : y.val = some a) (kw : a.length ≤ k) (kh : width a ≤ k) : prec y (fs x k) := by
  have f : (value y).val = some (read a) := congrArg decode e
  have b := (value y).property
  have u : Public.Earlier (value y).val (value x).val := (precValue _ _).mp l
  rw [f] at b u
  apply (precValue _ _).mpr
  unfold Public.smaller
  rw [f]
  exact (fsExact x k).uniform (value x).property b ((isLimitIff _).mp v) u
    (by rwa [readLen]) (fun c m j t => readBelow a c m j (Nat.le_trans kh t))

#print axioms isLimitIff
#print axioms fsIndex
#print axioms fsUpper
#print axioms orderLimit
#print axioms fsCross
end IHMS2.Engine
