import IHMS2Z2.BM4HistorySelect

/-! Primitive recursion for the actual expansion, including all fallback branches. -/
namespace IHMS2.History

open Columns Copies Spine Engine Primrec

variable {α β : Type} [Primcodable α] [Primcodable β]

variable {M : α → Rows} {n h p s r k j x : α → Nat}

theorem Grid.repeated (hm : Grid M) (hn : Primrec n) (hh : Primrec h) (hp : Primrec p)
    (hs : Primrec s) (hr : Primrec r) (hk : Primrec k) :
    Primrec fun z => pack (n z) (repeatBlocks (M z) (h z) (p z) (s z) (r z) (k z)) := by
  refine (list_flatMap (g := fun z i =>
      pack (n z) (getB (M z) (h z) (p z) (s z) (r z) (i+1))) (list_range.comp hk)
    ((hm.pre fst).oneBlock (hn.comp fst) (hh.comp fst) (hp.comp fst) (hs.comp fst)
      (hr.comp fst) (Primrec.succ.comp snd))).of_eq ?_
  intro z
  simp [pack, repeatBlocks, List.map_flatMap]

theorem Grid.connected (hm : Grid M) (hn : Primrec n) (hh : Primrec h) (hp : Primrec p)
    (hs : Primrec s) (hr : Primrec r) (hk : Primrec k) :
    Primrec fun z => pack (n z) (connectBlocks (M z) (h z) (p z) (s z) (r z) (k z)) :=
  packedAppend (packedAppend (hm.columns hn (const 0) hr)
    (hm.oneBlock hn hh hp hs hr (const 0))) (hm.repeated hn hh hp hs hr hk)

private theorem packedCases {b : α → Option Nat} {A : α → Matrix} {B : α → Nat → Matrix}
    (hb : Primrec b) (ha : Primrec fun z => pack (n z) (A z))
    (hc : Primrec₂ fun z i => pack (n z) (B z i)) :
    Primrec fun z => pack (n z) (match b z with
      | none => A z
      | some i => B z i) :=
  (opt hb ha hc).of_eq fun z => by cases b z <;> rfl

theorem Grid.expanded (hm : Grid M) (hn : Primrec n) (hp : Primrec p) (hk : Primrec k) :
    Primrec fun z => pack (n z) (Engine.expand (M z) (n z) (p z) (k z)) := by
  unfold Engine.expand
  apply packedCases (hm.pivots hn hp) (hm.columns hn (const 0) hp)
  change Primrec (fun z : α × Nat => _)
  apply packedCases ((hm.pre fst).parents snd (hp.comp fst))
    ((hm.columns hn (const 0) (Primrec.succ.comp hp)).comp fst)
  change Primrec (fun z : (α × Nat) × Nat => _)
  have data := hm.pre (β := (α × Nat) × Nat) (fst.comp fst)
  have n' := hn.comp (α := (α × Nat) × Nat) (fst.comp fst)
  have p' := hp.comp (α := (α × Nat) × Nat) (fst.comp fst)
  have h' : Primrec (fun z : (α × Nat) × Nat => z.1.2) := snd.comp fst
  apply packedCases (data.select n' h' p' snd (data.eligible n' h' p' snd))
    (data.columns n' (const 0) (Primrec.succ.comp p'))
  exact (data.pre fst).connected (n'.comp fst) (h'.comp fst) (p'.comp fst)
    (snd.comp fst) snd (hk.comp (fst.comp (fst.comp fst)))

/-- The zero matrix word stays at zero on any further input. -/
def advance (d : Nat) (a : Data) (i : Nat) : Data :=
  if a.length = 0 then []
  else pack d (Engine.expand (rows (Engine.read a)) d (a.length - 1) i)

theorem advancePR {a : α → Data} (hn : Primrec n) (ha : Primrec a) (hk : Primrec k) :
    Primrec fun z => advance (n z) (a z) (k z) :=
  Primrec.ite (Primrec.eq.comp (list_length.comp ha) (const 0)) (const [])
    ((gridOfData ha).expanded hn (nat_sub.comp (list_length.comp ha) (const 1)) hk)

def follow (d : Nat) (a : Data) (l : List Nat) := l.foldl (advance d) a

theorem followPR {a : α → Data} {l : α → List Nat} (hn : Primrec n) (ha : Primrec a)
    (hl : Primrec l) : Primrec fun z => follow (n z) (a z) (l z) :=
  list_foldl (h := fun z t => advance (n z) t.1 t.2)
    hl ha (advancePR (hn.comp fst) (fst.comp snd) (snd.comp snd))

#print axioms Grid.expanded
#print axioms followPR
end IHMS2.History
