import IHMS2Bounds.LeastCeiling

namespace IHMS2.Certificate
open Columns Copies Spine
variable {M N Y : Rows} {L R T S : Matrix} {p n k i j b s r d t x y h u w m : Nat}
open Engine
variable {a : Data}

/-- A finite, valid input is rounded up in the original matrix order.
Here none reports a failed mountain check. Limit is not a finite input. -/
def ceilingArray (a : Data) : Option Data :=
  let T := Engine.read a
  let n := width a
  if !validate a then none else
    match failure a with
    | none => some a
    | some p => do
      let (h,_) ← seek (rows T) n p
      return pack (n+1) (upper T p h)

theorem packWidth (n : Nat) (L : Matrix) : width (pack n L) ≤ n := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    change max (pad n c).length (width (pack n cs)) ≤ n
    rw [padLength];omega

theorem ceilingOutput (g : Legal (Engine.read a)) :
    ∃ u, ceilingArray a = some u ∧ Ceiling (Engine.read a) (Engine.read u) ∧
      u.length ≤ a.length ∧ width u ≤ width a+1 := by
  simp only [ceilingArray,(validateIff a).mpr g,Bool.not_true,Bool.false_eq_true,if_false]
  cases e : failure a with
  | none =>
    have m := (acceptIff (a:=a)).mp (by simp [accept,e,(validateIff a).mpr g])
    exact ⟨a,rfl,⟨m,matIrrefl,fun _ _ t => t⟩,Nat.le_refl _,Nat.le_succ _⟩
  | some p =>
    obtain ⟨l,_,prev⟩ := failureSpec g e
    obtain ⟨h,s,f,q,bad⟩ := failedSite g e
    have v := firstCeiling g ⟨_,readBelow a⟩ l prev q bad
    have fit := tightFits (belowRows (readBelow a)) l (siteBound (readBelow a) l q)
    have z : Below (width a+1) (upper (Engine.read a) p h) := colsBelow fit (by omega)
    simp only [f]
    refine ⟨pack _ (upper (Engine.read a) p h),rfl,(by rw [packId z];exact v),?_,packWidth _ _⟩
    · rw [pack,List.length_map,upperLength]
      rw [readLen] at l;omega

theorem ceilingArrayIff {u : Data} (e : ceilingArray a = some u) :
    Legal (Engine.read a) ∧ Ceiling (Engine.read a) (Engine.read u) := by
  by_cases g : Legal (Engine.read a)
  · obtain ⟨v,t,m,_⟩ := ceilingOutput g
    have eq := Option.some.inj (e.symm.trans t)
    exact ⟨g,eq.symm ▸ m⟩
  have d := Bool.eq_false_iff.mpr (mt (validateIff a).mp g)
  simp [ceilingArray,d] at e

theorem ceilingNone : ceilingArray a = none ↔ ¬Legal (Engine.read a) := by
  constructor
  · intro e g
    obtain ⟨u,t,_⟩ := ceilingOutput g
    rw [e] at t;contradiction
  intro g
  simp [ceilingArray,Bool.eq_false_iff.mpr (mt (validateIff a).mp g)]

theorem ceilingIdempotent {u : Data} (e : ceilingArray a = some u) :
    ceilingArray u = some u := by
  have m := (ceilingArrayIff e).2.std
  have v := m.domain
  simp [ceilingArray,(validateIff u).mpr v.1,(failureNone v.1).mpr v.2.1]

#print axioms ceilingOutput
#print axioms ceilingArrayIff
#print axioms ceilingNone
#print axioms ceilingIdempotent
end IHMS2.Certificate
