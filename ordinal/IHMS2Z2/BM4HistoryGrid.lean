import IHMS2Z2.BM4HistoryLists

/-! Cell access and parent paths, uniformly in the number of rows. -/
namespace IHMS2.History

open Columns Copies Spine Engine Primrec

variable {α β : Type} [Primcodable α] [Primcodable β]


/-- Computability of every cell without coding a function space. -/
structure Grid (M : α → Rows) : Prop where
  get : Primrec (fun z : α × Nat × Nat => M z.1 z.2.1 z.2.2)

variable {M : α → Rows} {j x n r s h p : α → Nat}

theorem Grid.pre (hm : Grid M) {f : β → α} (hf : Primrec f) :
    Grid (fun b => M (f b)) :=
  ⟨hm.get.comp ((hf.comp fst).pair snd)⟩

theorem Grid.cell (hm : Grid M) (hj : Primrec j) (hx : Primrec x) :
    Primrec fun z => M z (j z) (x z) :=
  hm.get.comp (Primrec.id.pair (hj.pair hx))

theorem gridOfData {u : α → Data} (hu : Primrec u) :
    Grid (fun z => rows (Engine.read (u z))) := by
  constructor
  have v : Primrec (fun z : α × Nat × Nat => (u z.1)[z.2.2]?.getD []) :=
    option_getD.comp (list_getElem?.comp (hu.comp fst) (snd.comp snd)) (const [])
  refine (option_getD.comp (list_getElem?.comp v (fst.comp snd)) (const 0)).of_eq ?_
  intro z
  simp only [Engine.read, rows, List.getElem?_map]
  cases (u z.1)[z.2.2]? <;> rfl

theorem Grid.above (hm : Grid M) (hj : Primrec j) (hn : Primrec n)
    {l : α → List Nat} (hl : Primrec l) :
    PrimrecPred fun z => Above (M z (j z)) (n z) (l z) := by
  have rel : PrimrecRel (fun (u : Nat) (z : α) => n z < M z (j z) u) :=
    nat_lt.comp (hn.comp snd) ((hm.pre snd).cell (hj.comp snd) fst)
  exact rel.forall_mem_list.comp hl Primrec.id

theorem Grid.recs (hm : Grid M) (hj : Primrec j) {l : α → List Nat} (hl : Primrec l) :
    Primrec fun z => records (M z (j z)) (l z) := by
  refine (list_rec (h := fun z (t : Nat × List Nat × List Nat) =>
    if Above (M z (j z)) (M z (j z) t.1) t.2.1 then t.1 :: t.2.2 else t.2.2)
    hl (const []) ?_).of_eq ?_
  · exact Primrec.ite ((hm.pre fst).above (hj.comp fst)
      ((hm.pre fst).cell (hj.comp fst) (fst.comp snd)) (fst.comp (snd.comp snd)))
      (list_cons.comp (fst.comp snd) (snd.comp (snd.comp snd))) (snd.comp (snd.comp snd))
  · intro z
    induction l z with
    | nil => rfl
    | cons a as ih =>
      unfold List.recOn at *
      simp only [records, ih]

theorem Grid.paths (hm : Grid M) (hj : Primrec j) (hx : Primrec x) :
    Primrec fun z => path (M z) (j z) (x z) := by
  refine (nat_rec' (h := fun z (t : Nat × List Nat) => records (M z t.1) t.2)
    hj (list_range.comp (Primrec.succ.comp hx))
    ((hm.pre fst).recs (fst.comp snd) (snd.comp snd))).of_eq ?_
  intro z
  induction j z with
  | zero => rfl
  | succ a ih => simp only [path, ih]

theorem Grid.parents (hm : Grid M) (hj : Primrec j) (hx : Primrec x) :
    Primrec fun z => parent (M z) (j z) (x z) :=
  (penultimate (hm.paths (Primrec.succ.comp hj) hx)).of_eq fun _ => (parentEq ..).symm

theorem Grid.ancestors (hm : Grid M) (hr : Primrec r) (hx : Primrec x) (hj : Primrec j) :
    Primrec fun z => ancestor (M z) (r z) (x z) (j z) := by
  refine (any (p := fun z a => a == r z) (hm.paths (Primrec.succ.comp hj) hx)
    (same snd (hr.comp fst))).of_eq ?_
  intro z
  apply Bool.eq_iff_iff.mpr
  simp [ancestorIff]

theorem Grid.pivots (hm : Grid M) (hn : Primrec n) (hp : Primrec p) :
    Primrec fun z => pivot (M z) (n z) (p z) :=
  find (p := fun z a => decide (0 < M z a (p z))) (list_reverse.comp (list_range.comp hn))
    (nat_lt.decide.comp (const 0) ((hm.pre fst).cell snd (hp.comp fst)))

theorem Grid.potentials (hm : Grid M) (hh : Primrec h) (hp : Primrec p) (hs : Primrec s)
    (hr : Primrec r) : Primrec fun z => potential (M z) (h z) (p z) (s z) (r z) :=
  (dom_bool₂ Bool.and).comp (same (hm.parents hh hr) (hm.parents hh hs))
    ((dom_bool₂ Bool.or).comp (same hh (const 0))
      (hm.ancestors hr hp (nat_sub.comp hh (const 1))))

theorem Grid.tmps (hm : Grid M) (hh : Primrec h) (hp : Primrec p) (hs : Primrec s) :
    Primrec fun z => tmp (M z) (h z) (p z) (s z) :=
  list_reverse.comp (keep (p := fun z => potential (M z) (h z) (p z) (s z))
    (list_range.comp (Primrec.succ.comp hp))
    ((hm.pre fst).potentials (hh.comp fst) (hp.comp fst) (hs.comp fst) snd))

#print axioms Grid.paths
#print axioms Grid.tmps
end IHMS2.History
