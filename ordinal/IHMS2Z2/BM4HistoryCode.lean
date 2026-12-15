import IHMS2Z2.BM4HistoryExpansion
import IHMS2Bounds.DiagonalRows

/-! A total arithmetic presentation by finite expansion histories. -/
namespace IHMS2.History

open Columns Copies Engine Forest Routes Crown Primrec

variable {A B : Columns.Matrix} {m k : Nat}

theorem step (a : Valid m A) (k : Nat) :
    ∃ B, Public.FS (some A) k (some B) ∧
      advance m (pack m A) k = pack m B ∧ Valid m B := by
  cases e : A.length with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp e
    exact ⟨[], .zero k, rfl, a⟩
  | succ p =>
    obtain ⟨next,_⟩ := expandCorrect (a.fits e) (a.mountain p (by omega)) k
    have fs := Public.FS.expand e next
    refine ⟨_,fs,?_,Move.valid ⟨by simp [← List.length_eq_zero_iff, e], k,fs⟩ a⟩
    have size : (pack m A).length = p+1 := by simp [pack,e]
    simp [advance,size,packId a.bound]

theorem run_valid (a : Valid m A) (s : Std A) (l : List Nat) :
    ∃ B, follow m (pack m A) l = pack m B ∧ Std B ∧ Valid m B := by
  induction l generalizing A with
  | nil => exact ⟨A,rfl,s,a⟩
  | cons i l ih =>
    obtain ⟨Y,fs,eq,v⟩ := step a i
    simp only [follow,List.foldl_cons,eq]
    exact ih v (.move s fs)

theorem realize (a : Valid m A) (w : Walk A k B) :
    ∃ l : List Nat, follow m (pack m A) l = pack m B := by
  induction w with
  | stay => exact ⟨[],rfl⟩
  | @go A C B k mv _ ih =>
    obtain ⟨l,hl⟩ := ih (mv.valid a)
    obtain ⟨_,i,fs⟩ := mv
    obtain ⟨Y,fy,ey,_⟩ := step a i
    obtain rfl := Option.some.inj (fy.unique fs)
    exact ⟨i :: l, by simp only [follow,List.foldl_cons,ey]; exact hl⟩

abbrev Input := Nat × List Nat

def unpack (c : Nat) : Input := (Encodable.decode c : Option Input).getD (0,[])

def data (m c : Nat) : Data :=
  follow m (pack m (diag m (unpack c).1)) (unpack c).2

def matrix (m c : Nat) : Columns.Matrix := Engine.read (data m c)

theorem certified (m c : Nat) :
    Std (matrix m c) ∧ Below m (matrix m c) ∧ data m c = pack m (matrix m c) := by
  obtain ⟨B,b,s,v⟩ := run_valid (diagValid m (unpack c).1)
    (diagStd m (unpack c).1) (unpack c).2
  change data m c = pack m B at b
  unfold matrix
  rw [b,packId v.bound]
  exact ⟨s,v.bound,rfl⟩

theorem onto (s : Std A) (b : Below m A) : ∃ c, matrix m c = A := by
  obtain ⟨_,w⟩ := diagWalk s b
  obtain ⟨l,hl⟩ := realize (diagValid _ _) w
  refine ⟨Encodable.encode (A.length,l), ?_⟩
  simp only [matrix,data,unpack,Encodable.encodek,Option.getD_some,hl,packId b]

theorem dataPR : Primrec₂ data := by
  have u : Primrec (fun z : Nat × Nat => unpack z.2) :=
    option_getD.comp (Primrec.decode.comp snd) (const (0, []))
  have table : Grid (fun z : Nat × Nat => ladder z.1) :=
    ⟨Primrec.ite (nat_lt.comp (fst.comp snd) (fst.comp fst)) (snd.comp snd) (const 0)⟩
  exact followPR fst (table.columns fst (const 0) (fst.comp u)) (snd.comp u)

def word (m c : Nat) : Vec := ((data m c).map (fun v => 0 :: v)).flatten

theorem wordPR : Primrec₂ word :=
  list_flatten.comp (list_map (g := fun _ v => 0 :: v)
    (dataPR.comp fst snd) (list_cons.comp (const 0) snd))

theorem wordBlock (m c : Nat) : word m c = block m (matrix m c) := by
  unfold word
  rw [(certified m c).2.2]
  simp [pack,block,Function.comp_def]

def test (m u v : Nat) := vLT (word m u) (word m v)

theorem testPR : Primrec (fun z : Nat × Nat × Nat => test z.1 z.2.1 z.2.2) :=
  lex (wordPR.comp fst (fst.comp snd)) (wordPR.comp fst (snd.comp snd))

theorem testIff (m u v : Nat) :
    test m u v = true ↔ MatLT (matrix m u) (matrix m v) := by
  unfold test
  rw [wordBlock,wordBlock]
  exact flatSign (certified m u).2.1 (certified m v).2.1

#print axioms certified
#print axioms onto
#print axioms testPR
#print axioms testIff
end IHMS2.History
