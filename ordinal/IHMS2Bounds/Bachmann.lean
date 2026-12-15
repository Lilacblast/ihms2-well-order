import IHMS2Bounds.NestedInterval
namespace IHMS2.Routes
open Columns Copies Certificate
variable {M N : Rows} {A B C D E L R S T U V X Y Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
theorem shortAfterMiss (b : Public.Standard (some T)) (g : Valid n C)
    (l : MatLT T C) (f : Public.FS (some C) j (some D)) (e : MatLT D T) :
    D.length < T.length := by
  apply Nat.lt_of_not_ge;intro h
  exact (fullFailure g l f h e).noStandard b matIrrefl l

theorem towerMiss (g : Valid n C) (l : MatLT [zero,ones (i+1)] C)
    (f : Public.FS (some C) j (some D)) :
    MatLT D [zero,ones (i+1)] ↔ j = 0 ∧ C.length = 2 := by
  constructor
  · intro e
    have b : Public.Standard (some [zero,ones (i+1)]) := .move .limit (.limit i)
    have len : D.length < 2 := shortAfterMiss b g l f e
    cases f with
    | zero => cases l
    | @expand _ p _ _ t z =>
      cases z with
      | pop u =>
        obtain ⟨k,S,v,a⟩ := universal b.domain.2.1 C g.mountain ⟨_,g.bound⟩ l
        rw [Option.some.inj (v.unique (.expand t (.pop u)))] at a
        contradiction
      | copy h s r act d pick =>
        have rp := ((pickIn d pick).1.candidate ((g.mountain p (by omega)).canon h) d).1
        simp only [output,List.length_append,colsSize] at len
        have := Nat.le_mul_of_pos_right j (Nat.sub_pos_of_lt rp)
        omega
  rintro ⟨rfl,z⟩
  rw [Option.some.inj (f.unique (popLast (p:=1) g z))]
  have u : C.take 1 = [zero] := by
    have t := positionBound g.mountain (show 0 < C.length by omega)
    cases C with
    | nil => simp at z
    | cons c cs =>
      have r : c = zero := funext fun j => Nat.eq_zero_of_le_zero (t j)
      rw [r];rfl
  rw [u];exact .rest .shorter

theorem finiteMissImpossible (a : Public.Standard (some A))
    (b : Public.FS (some A) i (some B)) (c : Public.Standard (some C))
    (v : MatLT C A) (l : MatLT B C) (f : Public.FS (some C) j (some D)) :
    B <+: D := by
  have nc : C ≠ [] := by intro e;subst C;cases l
  exact Move.keeps ⟨nc,_,f⟩ ((exactWindow a b c v).mp (matAsym l))
    (by intro e;subst C;exact matIrrefl l)

variable {X Y Z W : Option Matrix}

/-- Exact exception at index zero of a two-column intermediate below the top. -/
theorem bachmannIff (a : Public.Standard X) (b : Public.FS X i Y)
    (c : Public.Standard Z) (v : Public.Earlier Z X) (l : Public.Earlier Y Z)
    (f : Public.FS Z j W) : Public.Earlier W Y ↔
    X = none ∧ j = 0 ∧ ∃ C, Z = some C ∧ C.length = 2 := by
  cases b with
  | limit =>
    cases f with
    | limit => cases v
    | zero => change MatLT _ [] at l;cases l
    | @expand C p _ D len z =>
      obtain ⟨n,u⟩ := stdBounded c
      simp only [Option.some.injEq,exists_eq_left',true_and]
      exact towerMiss ⟨c.domain.1,u⟩ l (.expand len z)
  | zero =>
    cases Z with
    | none => cases v
    | some C => change MatLT _ [] at v;cases v
  | expand len q =>
    simp only [reduceCtorEq,false_and,iff_false]
    cases f with
    | limit => cases v
    | zero => change MatLT _ [] at l;cases l
    | expand t z => exact preNoninc (finiteMissImpossible a (.expand len q) c v l (.expand t z))

theorem bachmann (a : Public.Standard X) (b : Public.FS X i Y)
    (c : Public.Standard Z) (v : Public.Earlier Z X) (l : Public.Earlier Y Z)
    (f : Public.FS Z j W) (pos : 0 < j) : ¬Public.Earlier W Y := by
  intro hit
  have := ((bachmannIff a b c v l f).mp hit).2.1
  omega

#print axioms towerMiss
#print axioms finiteMissImpossible
#print axioms bachmannIff
#print axioms bachmann
end IHMS2.Routes
