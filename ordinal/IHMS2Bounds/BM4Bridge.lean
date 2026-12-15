import IHMS2Bounds.BM4Domain

namespace IHMS2.BM4Bridge
open Columns Copies Spine Field Letter Certificate Forest Bashicu Engine YesMetaZFC.BMS
variable {a b : BMSArray} {n x y z h j p s k i : Nat} {M : Rows}

/- These three abbreviations unfold to the declarations at lines 25–33 of
   Z2BM4/Source/Foundation/BMS/WellFoundedness.lean, without importing the
   proof of well-foundedness there. -/
abbrev Item := {a : ValidArray // YesMetaZFC.BMS.Generated a}
abbrev Move (a b : Item) := YesMetaZFC.BMS.Step a.val b.val
abbrev Earlier := Relation.TransGen Move
abbrev code (a : Item) := decodeBM a.val.raw

theorem std (a : Item) : Std (code a) := (fromBM4 a.property).sound.1

theorem ltOfMove {a b : Item} (e : Move a b) : MatLT (code a) (code b) := by
  obtain ⟨⟨k,eq⟩,ne⟩ := e
  unfold code
  rw [eq]
  exact (expansion (fromBM4 b.property) k).2.resolve_left (fun z => ne (eq.trans z))

theorem ltOfEarlier {a b : Item} (e : Earlier a b) : MatLT (code a) (code b) := by
  induction e with
  | single h => exact ltOfMove h
  | tail _ h ih => exact matTrans ih (ltOfMove h)

theorem crossMove (b : Item) {T : Matrix} (lt : MatLT T (code b)) (t : Checks T) :
    ∃ c : Item, Move c b ∧ ¬ MatLT (code c) T := by
  have pos : (code b).length ≠ 0 := by
    intro z; rw [List.length_eq_zero_iff.mp z] at lt; cases lt
  obtain ⟨p,w⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have ok := (std b).domain.1 p (by omega)
  have useMove (k : Nat) (hit : ¬MatLT (decodeBM (b.val.expand k).raw) T)
      (down : MatLT (decodeBM (b.val.expand k).raw) (code b)) :
      ∃ c : Item, Move c b ∧ ¬ MatLT (code c) T := by
    refine ⟨⟨_,.expand b.property k⟩,⟨⟨k,rfl⟩,?_⟩,hit⟩
    intro e
    change b.val.expand k = b.val at e
    rw [e] at down
    exact matIrrefl down
  have cp {h s k} (act : Active h (fun j => rows (code b) j p))
      (e : dad (rows (code b)) h p = some s)
      (hit : ¬ MatLT (output (rows (code b)) h p s s k) T) :
      ∃ c : Item, Move c b ∧ ¬MatLT (code c) T := by
    have d := copyMove (A:=b.val) w ok act e k
    apply useMove k
    · rw [d]; exact hit
    rw [d]
    have l := cutLess ok e (short k (p-s))
    rw [colsOfLength w] at l
    exact l
  obtain ⟨n,g⟩ := validStd (std b)
  have off (j) (u : n ≤ j) := atRow g.bound (by omega : p < (code b).length) u
  obtain ⟨R,next⟩ := Next.exists ok off 0
  rcases beforeLast w lt with pre|⟨j,l,d⟩
  · cases next with
    | pop z =>
      have low := (Next.pop (k:=0) z).less ok
      rw [colsOfLength w] at low
      apply useMove 0 <;> rw [popMove (A:=b.val) w z 0]
      · exact pre
      · exact low
    | copy h s r act e _ => exact cp (k:=0) act e (by simpa [output,cols] using pre)
  have inc := d.2.2
  cases next with
  | pop z => have := z j; omega
  | copy h s r act e _ =>
    by_cases high : j < h ∨ rows T j p + 1 < rows (code b) j p
    · exact cp act e (matAsym (keepsOfTmp l d ok act e (ordinaryRoot e).1 high))
    have jh : j = h := by
      apply Nat.le_antisymm _ (Nat.le_of_not_gt (fun q => high (.inl q)))
      exact Nat.le_of_not_gt (fun q => by have : rows (code b) j p = 0 := act.2 _ q;omega)
    subst j
    obtain ⟨u,k,du,x⟩ := t p l _ h ok ⟨d.1.flip,fun i v => (d.2.1 i v).symm⟩ (by omega) act.2
    obtain rfl := Option.some.inj (e.symm.trans du)
    exact cp act e x

theorem codeInj {a b : Item} (e : code a = code b) : a = b := Subtype.ext (inject e)

theorem earlierOfLt {a b : Item} (lt : MatLT (code a) (code b)) : Earlier a b := by
  let P (M : Matrix) := ∃ c : Item, code c = M ∧ (c = b ∨ Earlier c b) ∧ ¬MatLT M (code a)
  have ex : P (code b) := ⟨b,rfl,.inl rfl,matAsym lt⟩
  have sub : ∀ M, P M → Std M := by
    rintro _ ⟨c,rfl,_⟩
    exact std c
  obtain ⟨_,⟨c,rfl,w,u⟩,mn⟩ := minStd sub ⟨_,ex⟩
  rcases matTri (code c) (code a) with bad|eq|larger
  · exact False.elim (u bad)
  · have v := codeInj eq
    subst c
    exact w.resolve_left (fun e => matIrrefl (e ▸ lt))
  obtain ⟨d,step,hit⟩ := crossMove c larger (fromBM4 a.property).sound.2
  have below : Earlier d b := by
    rcases w with rfl|t
    · exact .single step
    · exact Relation.TransGen.trans (.single step) t
  exact False.elim (mn _ ⟨d,rfl,.inr below,hit⟩ (ltOfMove step))

theorem bm4_iff (a b : Item) : Earlier a b ↔ MatLT (code a) (code b) :=
  ⟨ltOfEarlier,earlierOfLt⟩

theorem domain (T : Matrix) : Term short T ↔ ∃ a : Item, code a = T := by
  constructor
  · intro t
    obtain ⟨A,g,e⟩ := onto t
    exact ⟨⟨A,g⟩,e⟩
  · rintro ⟨a,rfl⟩
    exact fromBM4 a.property

theorem bm4_embedding :
    ∃ f : Item → Matrix, (∀ x, Std (f x)) ∧
      (∀ x y, f x = f y → x = y) ∧
      (∀ x y, Earlier x y ↔ MatLT (f x) (f y)) ∧
      (∀ x n, trimHeight x.val.raw ≤ n ↔ Below n (f x)) ∧
      (∀ T, Term short T ↔ ∃ x, f x = T) :=
  ⟨code,std,fun _ _ => codeInj,bm4_iff,fun x => heightBound x.val.raw,domain⟩

#print axioms ltOfEarlier
#print axioms earlierOfLt
#print axioms bm4_embedding
end IHMS2.BM4Bridge
