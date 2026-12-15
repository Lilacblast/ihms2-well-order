import IHMS2Z2.BM4HistoryBlocks

/-! The evaluator selects the same root even for data with no mountain certificate. -/
namespace IHMS2.History

open Columns Copies Spine Engine Primrec

variable {α β : Type} [Primcodable α] [Primcodable β]

variable {M : α → Rows} {n h p s r k j x : α → Nat}

variable {rs : α → List Nat}

theorem cutoff {test : α → Nat → Bool} (ht : Primrec₂ test)
    (hrs : Primrec rs) : Primrec fun z => Engine.cut (test z) (rs z) :=
  opt (f := fun _ => Nat.succ) (find hrs ht) (const 0) (Primrec.succ.comp snd)

theorem eligibleMinimum (hrs : Primrec rs) (hx : Primrec x) :
    Primrec fun z => minimumRoot (rs z) (x z) :=
  minimum (keep (p := fun z i => decide (x z ≤ i))
    hrs (nat_le.decide.comp (hx.comp fst) snd))

private theorem adjust_fold (A : Rows) (d v : Nat) (l : List Nat) :
    l.foldl (fun i t => if pad d (fun j => A j i) == pad d (fun j => A j t)
      then max i t else i) v = adjust A d v l := by
  induction l generalizing v with
  | nil => rfl
  | cons y ys ih => rw [List.foldl_cons, adjust, ih]

theorem Grid.adjusted (hm : Grid M) (hn : Primrec n) (hx : Primrec x) (hrs : Primrec rs) :
    Primrec fun z => adjust (M z) (n z) (x z) (rs z) := by
  refine (list_foldl (h := fun z (t : Nat × Nat) =>
      if pad (n z) (fun j => M z j t.1) == pad (n z) (fun j => M z j t.2)
      then max t.1 t.2 else t.1) hrs hx ?_).of_eq (fun z => adjust_fold ..)
  exact Primrec.ite (Primrec.eq.comp
    (same ((hm.pre fst).padded (hn.comp fst) (fst.comp snd))
      ((hm.pre fst).padded (hn.comp fst) (snd.comp snd))) (const true))
    (nat_max.comp (fst.comp snd) (snd.comp snd)) (fst.comp snd)

private def fallback (l : List Nat) (u : Nat) :=
  (minimumRoot l u).or (if u > 0 then some u.pred else l.head?)

private theorem chooseFallback (hrs : Primrec rs) (hx : Primrec x) :
    Primrec fun z => fallback (rs z) (x z) := by
  have p : Primrec (fun z => (x z).pred) :=
    (nat_sub.comp hx (const 1)).of_eq fun _ => by simp [Nat.pred_eq_sub_one]
  have d : Primrec (fun z => if x z > 0 then some (x z).pred else (rs z).head?) :=
    Primrec.ite (nat_lt.comp (const 0) hx) (option_some.comp p) (list_head?.comp hrs)
  refine (opt (f := fun _ => some) (eligibleMinimum hrs hx) d (option_some.comp snd)).of_eq ?_
  intro z
  unfold fallback
  cases minimumRoot (rs z) (x z) <;> rfl

theorem Grid.select (hm : Grid M) (hn : Primrec n) (hh : Primrec h) (hp : Primrec p)
    (hs : Primrec s) (hrs : Primrec rs) :
    Primrec fun z => selectRoot (M z) (n z) (h z) (p z) (s z) (rs z) := by
  let trial := fun z => trialFlat (M z) (n z) (h z) (p z) (s z)
  have pt : Primrec₂ trial :=
    (hm.pre fst).trial (hn.comp fst) (hh.comp fst) (hp.comp fst) (hs.comp fst) snd
  let test := fun (z : α × Nat) i => vLT (trial z.1 i) (trial z.1 z.2)
  have pc : Primrec₂ test :=
    lex (pt.comp (fst.comp fst) snd) (pt.comp (fst.comp fst) (snd.comp fst))
  have pv := chooseFallback (hrs.comp fst) (cutoff pc (hrs.comp fst))
  have pa : Primrec₂ (fun (z : α × Nat) i => some (adjust (M z.1) (n z.1) i (rs z.1))) :=
    option_some.comp ((hm.pre (fst.comp fst)).adjusted (hn.comp (fst.comp fst)) snd
      (hrs.comp (fst.comp fst)))
  exact option_bind (maximum hrs) (option_bind pv pa)

#print axioms Grid.select
end IHMS2.History
