import IHMS2Bounds.TipBound
namespace IHMS2.Ledge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem rootField (g : Mountain M p) (e : dad M h p = some s)
    (f : Tmp M h p s r) (l : j < h) (i) :
    M j p ≤ getBx M h p s r (i+1) j 0 := by
  rw [actualColumn (g.canon _) e f,if_pos ⟨l,liveZero _ _⟩]
  simp only [delta,drop,Nat.add_zero,Nat.add_sub_of_le (Nat.le_of_lt (f.candidate (g.canon _) e).1)]
  have t := Nat.le_mul_of_pos_left (M j p - M j r) (show 0 < i+1 by omega)
  omega

theorem higherCopies (g : Mountain M p) (e : dad M h p = some s)
    (f : Tmp M h p s r) (m : r ∈ path M 1 p) (l : x < p-r) (b : 0 < x) (i) :
    getBx M h p s r (i+1) 0 0 < getBx M h p s r (i+1) 0 x := by
  have a := insideRank m (s:=r+x) (by simp [path];omega) (by omega)
  rw [actualColumn (g.canon _) e f,actualColumn (g.canon _) e f]
  simp only [liveZero,liveBetween m l,drop,Nat.add_zero]
  omega

theorem tallVisible (g : Mountain M p) (act : Active h (fun j => M j p))
    (e : dad M h p = some s) (pick : IsPicked M h p r)
    (mid : ∀ i, i < p → M 0 i = t → Visible M p i → 0 < M 1 i)
    (q : High t (fun j => M j p)) (ne : (fun j => M j p) ≠ tip t) (i) :
    High t (fun j => getBx M h p s r (i+1) j 0) := by
  have f := (pickIn e pick).1
  have w := (f.candidate (g.canon _) e).1
  have l : t ≤ M 0 p := q.1
  have y : M 0 p = t → 0 < M 1 p := q.2
  have z := zeroDelta (g.canon _) e f
  simp only [High]
  cases h with
  | zero =>
    have a : M 1 p = 0 := act.2 1 (by decide)
    have b : t ≤ M 0 r := by
      apply Nat.le_of_not_gt;intro d
      have := y (by omega)
      omega
    refine ⟨?_,?_⟩
    · rw [actualColumn (g.canon _) e f]
      simpa [drop] using b
    intro c
    rw [actualColumn (g.canon _) e f] at c ⊢
    simp [drop] at c ⊢
    apply mid _ w c
    intro x b l
    have mem : r ∈ path M 1 p := by
      rw [zeroPick (g.canon _) e pick];exact (dadPath e).1
    exact insideRank mem (s:=x) (by simp [path];omega) b
  | succ h =>
    have a := rootField g e f (Nat.succ_pos _) i
    refine ⟨Nat.le_trans l a,?_⟩
    intro b
    have c : M 0 p = t := Nat.le_antisymm (Nat.le_trans a (Nat.le_of_eq b)) l
    have u := y c
    cases h with
    | zero =>
      have v : 0 < M 1 r := by
        apply Nat.pos_of_ne_zero
        intro k
        apply ne
        funext j
        cases j with
        | zero => exact c
        | succ j =>
          cases j with
          | zero => exact z.trans (by rw [k];rfl)
          | succ j =>
            change M (j+1+1) p = tip t (j+1+1)
            exact (act.2 (j+1+1) (by omega)).trans (by simp [tip,Numbered.mark,ones])
      rw [actualColumn (g.canon _) e f]
      simpa [drop] using v
    | succ h => exact Nat.lt_of_lt_of_le u (rootField g e f (by omega) i)

theorem tallRoot (g : Mountain M p) (act : Active h (fun j => M j p))
    (e : dad M h p = some s) (pick : IsPicked M h p r)
    (mid : ∀ i, i < p → M 0 i = t → 0 < M 1 i)
    (q : High t (fun j => M j p)) (ne : (fun j => M j p) ≠ tip t) (i) :
    High t (fun j => getBx M h p s r (i+1) j 0) :=
  tallVisible g act e pick (fun i l a _ => mid i l a) q ne i

theorem visibleStream (g : Mountain M p) (act : Active h (fun j => M j p))
    (e : dad M h p = some s) (pick : IsPicked M h p r)
    (mid : ∀ i, i < p → M 0 i = t → Visible M p i → 0 < M 1 i)
    (q : High t (fun j => M j p)) (ne : (fun j => M j p) ≠ tip t) (i) :
    High t (fun j => blockStream M h p s r j i) := by
  have f := (pickIn e pick).1
  have w := (f.candidate (g.canon _) e).1
  have b : r ∈ path M 1 p := by
    rcases Nat.eq_zero_or_pos h with rfl|v
    · rw [zeroPick (g.canon _) e pick];exact (dadPath e).1
    exact priorRows f.2 v
  have u := tallVisible g act e pick mid q ne (i/(p-r))
  simp only [blockStream]
  rcases Nat.eq_zero_or_pos (i%(p-r)) with v|v
  · simp only [v];exact u
  exact High.more (Nat.lt_of_le_of_lt u.1
    (higherCopies g e f b (Nat.mod_lt _ (Nat.sub_pos_of_lt w)) v _))

theorem tipStream (g : Mountain M p) (act : Active h (fun j => M j p))
    (e : dad M h p = some s) (pick : IsPicked M h p r)
    (mid : ∀ i, i < p → M 0 i = t → 0 < M 1 i)
    (q : High t (fun j => M j p)) (ne : (fun j => M j p) ≠ tip t) (i) :
    High t (fun j => blockStream M h p s r j i) :=
  visibleStream g act e pick (fun i l a _ => mid i l a) q ne i

#print axioms tipStream
end IHMS2.Ledge
