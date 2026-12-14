import IHMS2.EngineExpand

namespace IHMS2.Engine
open Columns Copies Spine
variable {M N : Rows} {L R : Matrix} {p n k i j b s r d t x y h u w m : Nat}
variable {a b' : Data} {X Y Z : Option Data}

def width : Data → Nat
  | [] => 0
  | v::vs => max v.length (width vs)

def Rect (n : Nat) (a : Data) := ∀ v ∈ a, v.length = n

theorem widthBound {v : Vec} (m : v ∈ a) : v.length ≤ width a := by
  induction a with
  | nil => contradiction
  | cons x xs ih =>
    rw [width]
    rcases List.mem_cons.mp m with e|t
    · subst x;omega
    have := ih t
    omega

@[simp] theorem readLen (a : Data) : (read a).length = a.length := List.length_map unpad

theorem readBelow (a : Data) : Below (width a) (read a) := by
  intro c m j l
  obtain ⟨v,t,rfl⟩ := List.mem_map.mp m
  rw [unpad,List.getElem?_eq_none (Nat.le_trans (widthBound t) l)]
  rfl

theorem stored (a : Data) : Fits (rows (read a)) a.length (width a) := by
  simpa only [readLen] using belowRows (readBelow a)

theorem uniform (n L) : Rect n (pack n L) := by
  intro v m
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp m
  rw [padLength]

theorem properPack (l : 0 < n) (L) : proper (pack n L) := by
  intro v m eq
  have := uniform n L v m
  rw [eq,List.length_nil] at this;omega

theorem positiveWidth (t : proper a) (l : a.length = p+1) : 0 < width a := by
  cases a with
  | nil => simp at l
  | cons x xs =>
    have := mt List.length_eq_zero_iff.mp (t x List.mem_cons_self)
    rw [width];omega

def validate (a : Data) := checks (rows (read a)) a.length (width a)

theorem validateIff (a : Data) : validate a = true ↔ Legal (read a) := by
  rw [validate,checksIff (stored a),Legal,readLen]

def expandArray (a : Data) (k : Nat) : Data :=
  pack (width a) (expand (rows (read a)) (width a) (a.length-1) k)

theorem expandArrayCorrect (t : proper a) (l : a.length = p+1)
    (g : Mountain (rows (read a)) p) (k) :
    proper (expandArray a k) ∧ Rect (width a) (expandArray a k) ∧
    Next (rows (read a)) p k (read (expandArray a k)) := by
  refine ⟨properPack (positiveWidth t l) _,uniform _ _,?_⟩
  have f := stored a
  rw [l] at f
  obtain ⟨s,b⟩ := expandCorrect f g k
  rw [expandArray,l,Nat.add_sub_cancel,packId b]
  exact s

def decode : Option Data → Option Matrix := Option.map read

def Proper (X : Option Data) := ∀ a, X = some a → proper a

def step : Option Data → Nat → Option Data
  | none,k => some (pack (k+1) [zero,ones (k+1)])
  | some [],_ => some []
  | some (x::xs),k => some (expandArray (x::xs) k)

def valid : Option Data → Bool
  | none => true
  | some a => validate a

theorem stepCorrect (t : Proper X) (g : valid X = true) (k) :
    Proper (step X k) ∧ Public.FS (decode X) k (decode (step X k)) := by
  cases X with
  | none =>
    constructor
    · rintro a e;cases e
      exact properPack (Nat.succ_pos _) _
    change Public.FS none k (some (read (pack (k+1) _)))
    rw [packId (apexShape _).2]
    exact .limit _
  | some a =>
    cases a with
    | nil => exact ⟨t,.zero k⟩
    | cons x xs =>
      have u := (validateIff _).mp g
      obtain ⟨pr,_,ok⟩ := expandArrayCorrect (t _ rfl) (p:=xs.length) rfl
        (u _ (by rw [readLen,List.length_cons];omega)) k
      exact ⟨fun a e => by cases e;exact pr,.expand (readLen (x::xs)) ok⟩

theorem stdValid (a : Public.Standard (decode X)) : valid X = true := by
  cases X with
  | none => rfl
  | some x => exact (validateIff x).mpr (Public.Standard.domain a).1

theorem stepStandard (t : Proper X) (a : Public.Standard (decode X)) (k) :
    Proper (step X k) ∧ Public.Standard (decode (step X k)) := by
  obtain ⟨pr,ok⟩ := stepCorrect t (stdValid a) k
  exact ⟨pr,.move a ok⟩

#print axioms validateIff
#print axioms expandArrayCorrect
#print axioms stepCorrect
#print axioms stepStandard
end IHMS2.Engine
