import IHMS2.ProgramPrefix

namespace IHMS2.Public
open Columns Copies
variable {L R : Matrix} {p n k i j m : Nat} {X Y Z : Option Matrix}

/-- none is Limit. The finite empty matrix is the zero term. -/
inductive FS : Option Matrix → Nat → Option Matrix → Prop where
  | limit (k : Nat) : FS none k (some [zero,ones (k+1)])
  | zero (k : Nat) : FS (some []) k (some [])
  | expand {L : Matrix} {p k : Nat} {R : Matrix} : L.length = p+1 → Next (rows L) p k R → FS (some L) k (some R)

/-- No legality, sorting, certificate or row bound is imposed on a move. -/
inductive Standard : Option Matrix → Prop where
  | limit : Standard none
  | zero : Standard (some [])
  | move {X : Option Matrix} {k : Nat} {Y : Option Matrix} : Standard X → FS X k Y → Standard Y

def Earlier : Option Matrix → Option Matrix → Prop
  | some l, some r => MatLT l r
  | none, some _ => False
  | some _, none => True
  | none, none => False

theorem generatedEmpty : Generated [] := by
  have e : Generated [zero,ones (0+1)] := .apex 0
  have s : Next (rows [zero,ones (0+1)]) 1 0 [zero] := by
    obtain ⟨R,t⟩ := selectNext e (p:=1) rfl 0
    cases t with
    | pop z => exact .pop z
    | copy h s r act d pick =>
      have a := Next.copy h s r act d pick (k:=0)
      simp only [output,Nat.zero_mul,cols,List.range_zero,List.map_nil,List.append_nil] at a
      exact a
  have u := (closedNext e rfl s).1
  exact (closedNext u (p:=0) (k:=0) rfl (.pop (fun _ => rfl))).1

def GeneratedOrTop : Option Matrix → Prop
  | none => True
  | some L => Generated L

theorem Standard.generated (a : Standard X) : GeneratedOrTop X := by
  induction a with
  | limit => trivial
  | zero => exact generatedEmpty
  | move _ t ih =>
    cases t with
    | limit n => exact Generated.apex _
    | zero => exact generatedEmpty
    | expand l t => exact (closedNext ih l t).1

theorem standardIff : Standard (some L) ↔ Generated L := by
  refine ⟨fun t => t.generated,?_⟩
  intro a
  induction a with
  | apex n => exact .move .limit (.limit n)
  | @move M p k R e g t ih =>
    exact .move ih (.expand (colsSize _ _ _) (t.transfer g (colsPrefix _ _)))

theorem Standard.exists (a : Standard X) (k : Nat) : ∃ Y, FS X k Y := by
  cases X with
  | none => exact ⟨_,.limit k⟩
  | some L =>
    cases L with
    | nil => exact ⟨_,.zero k⟩
    | cons x xs =>
      obtain ⟨R,r⟩ := selectNext (standardIff.mp a) (p:=xs.length) rfl k
      exact ⟨_,.expand rfl r⟩

theorem FS.unique (a : FS X k Y) (b : FS X k Z) : Y = Z := by
  cases a with
  | limit => cases b;rfl
  | zero => cases b with
    | zero => rfl
    | expand l => simp at l
  | @expand L p k R l t =>
    cases b with
    | zero => simp at l
    | @expand _ q _ T r f =>
      obtain rfl : p = q := Nat.succ.inj (l.symm.trans r)
      rw [t.unique f]

theorem FS.descends (a : FS X k Y) (mem : Standard X) (nz : X ≠ some []) :
    Earlier Y X := by
  cases a with
  | limit => trivial
  | zero => contradiction
  | expand l t => exact (closedNext (standardIff.mp mem) l t).2

theorem Standard.domain (a : Standard (some L)) : Legal L ∧ Tests L ∧ Certified L := by
  have g := standardIff.mp a
  exact ⟨g.legal copyLegal,g.tests copyTests,generatedCertified g⟩

#print axioms standardIff
#print axioms Standard.exists
#print axioms FS.unique
#print axioms FS.descends
#print axioms Standard.domain
end IHMS2.Public
