import IHMS2Bounds.BM4Rows
import IHMS2Bounds.DecideStandard

/- A canonical finite address for every nonzero matrix of the bounded layer.
   All tests are existing finite matrix operations. -/
namespace IHMS2.Address
open Columns Copies Spine Certificate Forest Bashicu BM4Bridge Engine
variable {m n : Nat} {A B : Matrix} {w : List Nat}

def group (m : Nat) : List Nat → Data
  | [] => []
  | a :: u => (a :: u.take m) :: group m (u.drop m)
termination_by l => l.length
decreasing_by simp; omega

theorem properGroup (m w) : proper (group m w) := by
  cases w with
  | nil => simp [proper,group]
  | cons a u =>
    rw [group]
    intro x h
    rcases List.mem_cons.mp h with rfl|b
    · simp
    exact properGroup m (u.drop m) x b
termination_by w.length
decreasing_by simp; omega

def address (m : Nat) (A : Matrix) := (pack (m+1) A).flatten

theorem recover (m A) : group m (address m A) = pack (m+1) A := by
  induction A with
  | nil => simp [address,pack,group]
  | cons x xs ih =>
    have len : (pad (m+1) x).length = m+1 := by simp [pad]
    have rule (d : Vec) (s : List Nat) (e : d.length = m+1) :
        group m (d ++ s) = d :: group m s := by
      cases d with
      | nil => simp at e
      | cons a u =>
        have l := Nat.succ.inj e
        simp only [List.cons_append,group]
        conv => lhs; arg 1; arg 2; rw [← l, List.take_left]
        rw [show (u ++ s).drop m = s from l ▸ List.drop_left]
    change group m ((pad (m+1) x :: pack (m+1) xs).flatten) = _
    rw [List.flatten_cons,rule _ _ len]
    exact congrArg (List.cons _) ih

theorem readAddress (a : Below m A) : Engine.read (group m (address m A)) = A := by
  rw [recover]
  exact packId (fun v b j l => a v b j (by omega))

def under (m : Nat) (d : Data) := matLT d (pack (m+1) (start m))

theorem underIff {d : Data} (p : proper d) (g : Std (Engine.read d)) :
    under m d = true ↔ Below m (Engine.read d) := by
  rw [under,matSign p (properPack (by omega) _),packId (Public.topSharp m).2.1]
  exact (Crown.rowSegment g m).symm

def positive (m : Nat) (A : Matrix) := Box Std m A ∧ ¬ Below 0 A

def live (m : Nat) (w : List Nat) : Bool :=
  let d := group m w
  decide (m < w.length) && (address m (Engine.read d) == w) &&
    accept d && under m d && !under 0 d

theorem positiveLength (h : positive m A) : m < (address m A).length := by
  cases A with
  | nil => exact False.elim (h.2 (fun _ b => by simp at b))
  | cons a l =>
    simp only [address,pack,List.map_cons,List.flatten_cons,List.length_append,pad,
      List.length_map,List.length_range]
    omega

theorem liveIff : live m w = true ↔
    positive m (Engine.read (group m w)) ∧ address m (Engine.read (group m w)) = w := by
  simp only [live,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨⟨_,e⟩,a⟩,u⟩,z⟩
    have g := acceptIff.mp a
    exact ⟨⟨⟨g,(underIff (properGroup _ _) g).mp u⟩,fun b =>
      Bool.eq_false_iff.mp z ((underIff (properGroup _ _) g).mpr b)⟩,e⟩
  · rintro ⟨h,e⟩
    have l := positiveLength h
    rw [e] at l
    have g := h.1.1
    exact ⟨⟨⟨⟨l,e⟩,acceptIff.mpr g⟩,(underIff (properGroup _ _) g).mpr h.1.2⟩,
      Bool.eq_false_iff.mpr fun a => h.2 ((underIff (properGroup _ _) g).mp a)⟩

theorem liveAddress (h : positive m A) : live m (address m A) = true := by
  rw [liveIff,readAddress h.1.2]
  exact ⟨h,rfl⟩

#print axioms liveIff
#print axioms liveAddress
end IHMS2.Address
