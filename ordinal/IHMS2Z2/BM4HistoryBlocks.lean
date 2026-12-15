import IHMS2Z2.BM4HistoryGrid

/-! Candidate roots, actual copy cells, and the full trial comparison word. -/
namespace IHMS2.History

open Columns Copies Spine Engine Primrec

variable {α β : Type} [Primcodable α] [Primcodable β]

variable {M : α → Rows} {n h p s r k j x : α → Nat}

theorem Grid.padded (hm : Grid M) (hn : Primrec n) (hx : Primrec x) :
    Primrec fun z => pad (n z) (fun i => M z i (x z)) :=
  list_map (g := fun z i => M z i (x z)) (list_range.comp hn)
    ((hm.pre fst).cell snd (hx.comp fst))

theorem Grid.slices (hm : Grid M) (hn : Primrec n) (hh : Primrec h) (hx : Primrec x) :
    Primrec fun z => slice (M z) (n z) (h z) (x z) :=
  list_map (g := fun z => upper (M z) (h z) (x z))
    (list_range.comp (nat_sub.comp hn (Primrec.succ.comp hh)))
    ((hm.pre fst).cell (nat_add.comp (Primrec.succ.comp (hh.comp fst)) snd) (hx.comp fst))

theorem Grid.eligible (hm : Grid M) (hn : Primrec n) (hh : Primrec h) (hp : Primrec p)
    (hs : Primrec s) : Primrec fun z => roots (M z) (n z) (h z) (p z) (s z) :=
  keep (p := fun z a => slice (M z) (n z) (h z) a == slice (M z) (n z) (h z) (s z))
    (hm.tmps hh hp hs)
    (same ((hm.pre fst).slices (hn.comp fst) (hh.comp fst) snd)
      ((hm.slices hn hh hs).comp fst))

theorem Grid.hit (hm : Grid M) (hh : Primrec h) (hp : Primrec p) (hs : Primrec s)
    (hr : Primrec r) (hj : Primrec j) (hx : Primrec x) :
    Primrec fun z => affected (M z) (h z) (p z) (s z) (r z) (j z) (x z) :=
  any (p := fun z a => decide (r z ≤ a) && ancestor (M z) a (x z) (j z))
    (hm.tmps hh hp hs)
    ((dom_bool₂ Bool.and).comp (nat_le.decide.comp (hr.comp fst) snd)
      ((hm.pre fst).ancestors snd (hx.comp fst) (hj.comp fst)))

theorem Grid.delta (hm : Grid M) (hh : Primrec h) (hp : Primrec p)
    (hr : Primrec r) (hj : Primrec j) :
    Primrec fun z => programDelta (M z) (h z) (p z) (r z) (j z) := by
  have d := nat_sub.comp (hm.cell hj hp) (hm.cell hj hr)
  exact Primrec.ite (nat_lt.comp hj hh) d
    (Primrec.ite (Primrec.eq.comp hj hh) (nat_sub.comp d (const 1)) (const 0))

theorem Grid.copy (hm : Grid M) (hh : Primrec h) (hp : Primrec p) (hs : Primrec s)
    (hr : Primrec r) (hk : Primrec k) :
    Grid fun z => bx (M z) (h z) (p z) (s z) (r z) (k z) := by
  have m : Grid (fun z : α × Nat × Nat => M z.1) := hm.pre fst
  have i : Primrec (fun z : α × Nat × Nat => r z.1 + z.2.2) :=
    nat_add.comp (hr.comp fst) (snd.comp snd)
  exact ⟨nat_add.comp (m.cell (fst.comp snd) i) (nat_mul.comp
    (nat_mul.comp (hk.comp fst) (m.delta (hh.comp fst) (hp.comp fst)
      (hr.comp fst) (fst.comp snd))) ((dom_bool Bool.toNat).comp
        (m.hit (hh.comp fst) (hp.comp fst) (hs.comp fst)
          (hr.comp fst) (fst.comp snd) i)))⟩

theorem Grid.columns (hm : Grid M) (hn : Primrec n) (hr : Primrec r) (hk : Primrec k) :
    Primrec fun z => pack (n z) (cols (M z) (r z) (k z)) := by
  simp only [pack, cols, List.map_map, Function.comp_def]
  exact list_map (g := fun z i => pad (n z) (fun j => M z j (r z+i))) (list_range.comp hk)
    ((hm.pre fst).padded (hn.comp fst) (nat_add.comp (hr.comp fst) snd))

theorem Grid.oneBlock (hm : Grid M) (hn : Primrec n) (hh : Primrec h) (hp : Primrec p)
    (hs : Primrec s) (hr : Primrec r) (hk : Primrec k) :
    Primrec fun z => pack (n z) (getB (M z) (h z) (p z) (s z) (r z) (k z)) :=
  (hm.copy hh hp hs hr hk).columns hn (const 0) (nat_sub.comp hp hr)

theorem packedAppend {A B : α → Matrix}
    (ha : Primrec fun z => pack (n z) (A z)) (hb : Primrec fun z => pack (n z) (B z)) :
    Primrec fun z => pack (n z) (A z ++ B z) :=
  (list_append.comp ha hb).of_eq fun _ => by simp [pack]

theorem packedWord {A : α → Matrix} (ha : Primrec fun z => pack (n z) (A z)) :
    Primrec fun z => block (n z) (A z) :=
  (list_flatten.comp (list_map (g := fun _ v => 0 :: v) ha
    (list_cons.comp (const 0) snd))).of_eq fun _ => by simp [block, pack, Function.comp_def]

theorem Grid.trial (hm : Grid M) (hn : Primrec n) (hh : Primrec h) (hp : Primrec p)
    (hs : Primrec s) (hr : Primrec r) :
    Primrec fun z => trialFlat (M z) (n z) (h z) (p z) (s z) (r z) := by
  have zs : Primrec (fun z => List.replicate (n z+1) (0 : Nat)) :=
    (list_map (g := fun _ _ => (0 : Nat)) (list_range.comp (Primrec.succ.comp hn))
      (Primrec₂.const 0)).of_eq fun _ => by simp
  have lastCell := (hm.copy hh hp hs hr (const 1)).padded hn (nat_sub.comp hp hr)
  unfold trialFlat trialAt
  apply list_append.comp zs
  apply packedWord
  apply packedAppend
  · exact packedAppend (packedAppend (hm.columns hn (const 0) hr)
      (hm.oneBlock hn hh hp hs hr (const 0))) (hm.oneBlock hn hh hp hs hr (const 1))
  · exact list_cons.comp lastCell (const [])

#print axioms Grid.trial
end IHMS2.History
