import IHMS2Bounds.BashicuCeiling
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

open Crown Routes

theorem Gap.start (v : Gap A p h s T) (w : A.length = p+1) :
    ∃ j, p < T.length ∧ First (rows T) (rows A) p j := by
  have l := v.2.2 0
  simp only [output,Nat.zero_mul,cols,List.range_zero,List.map_nil,List.append_nil] at l
  exact (beforeLast w v.2.1).resolve_left (fun n => n l)

theorem Roof.single (v : Roof T A) (t : Single T) : Tree A := by
  obtain ⟨p,h,s,w,_,_,g⟩ := v.locate
  obtain ⟨j,k,f⟩ := g.start w
  refine ⟨v.top.sound.1,List.ne_nil_of_length_pos (by omega),?_⟩
  intro i m l
  rcases Nat.lt_or_eq_of_le (show i ≤ p by omega) with b|b
  · rw [← f.1 i b];exact t _ m (by omega)
  subst i
  cases j with
  | zero => exact Nat.zero_lt_of_lt f.2.2
  | succ j => rw [← f.2.1 _ (Nat.succ_pos _)];exact t _ m k

theorem Roof.raised (v : Roof T A) (b : Below n T) : ¬ Term short (wrap n T) := by
  intro t
  obtain ⟨p,h,s,w,act,e,g⟩ := v.locate
  obtain ⟨j,k,f⟩ := g.start w
  have a := v.top.sound.1
  obtain ⟨B,y⟩ := prepare (wrapStd a (v.bounded b)) w (v.bounded b) act
  have z : Active h (fun j => rows B j (p+1)) := by
    refine ⟨?_,y.clear⟩
    change 0 < rows B h (p+1)
    rw [y.fit.cell (Nat.le_refl _) (Nat.le_refl _)]
    omega
  have d : dad (rows B) h (p+1) = some (s+1) := by
    rw [y.fit.dads (Nat.le_refl _) (Nat.le_refl _),e];rfl
  obtain ⟨i,r⟩ := ordinaryCofinal t.sound.2 y.std y.len z d (y.above act k f)
  rw [y.fit.outputEq (a.domain.1 p (by omega)) y.mountain e (ordinaryRoot e)] at r
  exact r (wrapUp (g.2.2 i) _)

theorem wrapReflect (b : Below n T) (t : Term short (wrap n T)) : Term short T := by
  apply Classical.byContradiction
  intro q
  obtain ⟨_,v⟩ := (outsideIff (reflect t.sound.1 b)).mp q
  exact v.raised b t

theorem Roof.fill (v : Roof T A) (t : Single T) :
    ∃ φ : Matrix → Matrix, (∀ D, earlier D A → Roof (φ D) A) ∧
      ∀ D E, Std D → MatLT D E → MatLT (φ D) (φ E) := by
  obtain ⟨p,h,s,w,act,e,g⟩ := v.locate
  obtain ⟨φ,u,r⟩ := interval (v.single t) g
  exact ⟨φ,fun _ d => roofOfGap v.top w act e (u _ d),r⟩

#print axioms Roof.single
#print axioms wrapReflect
#print axioms Roof.fill
end IHMS2.Bashicu
