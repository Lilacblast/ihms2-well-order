import IHMS2Bounds.BashicuInterval
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

open Crown Routes

structure Roof (T A : Matrix) : Prop where
  src : Std T
  top : Term short A
  lt : MatLT T A
  prior : ∀ B, Term short B → MatLT B A → MatLT B T

theorem Roof.unique (a : Roof T A) (b : Roof T B) : A = B := by
  rcases matTri A B with l|eq|l
  · exact False.elim (matAsym a.lt (b.prior _ a.top l))
  · exact eq
  exact False.elim (matAsym b.lt (a.prior _ b.top l))

theorem Roof.outside (a : Roof T A) : ¬Term short T :=
  fun t => matIrrefl (a.prior _ t a.lt)

theorem outsideIff (a : Std T) : ¬Term short T ↔ ∃ A, Roof T A := by
  refine ⟨fun z => ?_, fun ⟨_,v⟩ => v.outside⟩
  obtain ⟨n,b⟩ := stdBounded a
  let P (A : Matrix) := Term short A ∧ ¬MatLT A T
  obtain ⟨A,⟨u,v⟩,m⟩ := least (P:=P) (f:=short) (fun _ h => h.1)
    ⟨_,.top n,matAsym (topAbove a.domain.1 b)⟩
  refine ⟨A,a,u,((matTri A T).resolve_left v).resolve_left (fun e => z (e ▸ u)),?_⟩
  intro B g l
  exact Classical.byContradiction (fun h => m B ⟨g,h⟩ l)

theorem diagOrdinary (n k : Nat) : Term short (diag n k) := by
  cases k with
  | zero => exact .zero
  | succ k =>
    have g := topMountain (n+1)
    have a : Active n (fun j => topRows (n+1) j 1) := by
      exact ⟨by simp,fun j h => by simp [show ¬ j < n+1 by omega]⟩
    have e := topDad (Nat.lt_succ_self n)
    obtain ⟨r,v⟩ := pickExists (g.canon n) a.1
    have b := (pickIn e v).1.bound (g.canon n) e
    obtain rfl : r = 0 := by omega
    have d : Public.FS (some [zero,ones (n+1)]) k (some (output (topRows (n+1)) n 1 0 0 k)) :=
      .expand (p:=1) rfl (.copy n 0 0 a e v)
    rw [Option.some.inj ((diagExpand n k).unique d)]
    exact Term.next (.top n) (p:=1) rfl a e k

theorem Roof.bounded (a : Roof T A) (b : Below n T) : Below n A := by
  exact belowOfLe a.top.sound.1 (diagStd n T.length) (diagValid _ _).bound
    (fun t => diagMajor ⟨a.src.domain.1,b⟩ (a.prior _ (diagOrdinary n _) t))

theorem Roof.locate (a : Roof T A) :
    ∃ p h s, A.length = p+1 ∧ Active h (fun j => rows A j p) ∧
      dad (rows A) h p = some s ∧ Gap A p h s T := by
  have m := a.top.sound.1
  obtain ⟨p,C,w,d⟩ := splitUpper a.lt m 0
  have g := m.domain.1 p (by omega)
  cases d with
  | pop z =>
    have l := (Next.pop (k:=0) z).less g
    rw [colsOfLength w] at l
    have t := a.prior _ (.pop a.top w z) l
    obtain ⟨j,_,y⟩ := (beforeLast w a.lt).resolve_left (fun n => n t)
    have := y.2.2
    rw [z] at this;omega
  | copy h s r act e _ =>
    refine ⟨p,h,s,w,act,e,a.src,a.lt,fun k => a.prior _ (Term.next a.top w act e k) ?_⟩
    have l := cutLess g e (short k (p-s))
    rwa [colsOfLength w] at l

theorem roofOfGap (a : Term short A) (w : A.length = p+1)
    (act : Active h (fun j => rows A j p)) (e : dad (rows A) h p = some s)
    (g : Gap A p h s T) : Roof T A := by
  refine ⟨g.1,a,g.2.1,fun B b l => ?_⟩
  obtain ⟨k,t⟩ := ordinaryCofinal b.sound.2 a.sound.1 w act e l
  rcases matTri B (output (rows A) h p s s k) with v|v|v
  · exact matTrans v (g.2.2 k)
  · rw [v];exact g.2.2 _
  exact False.elim (t v)

#print axioms outsideIff
#print axioms diagOrdinary
#print axioms Roof.bounded
#print axioms Roof.locate
#print axioms roofOfGap
end IHMS2.Bashicu
