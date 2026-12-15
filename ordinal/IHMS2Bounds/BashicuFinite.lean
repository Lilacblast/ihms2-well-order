import IHMS2Bounds.BashicuDelay
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

theorem Check.pass (q : Check T p) : Pass T p := by
  intro Y h g u inc off
  obtain ⟨s,k,e,v⟩ := q Y h g u inc off
  have a : Active h (fun j => Y j p) := ⟨by simp;omega,off⟩
  obtain ⟨r,m⟩ := pickExists (g.canon h) a.1
  rcases Nat.lt_or_eq_of_le ((pickIn e m).1.bound (g.canon h) e) with l|l
  · refine ⟨1,_,.copy _ _ _ a e m,fun y => ?_⟩
    rcases matTri (trial Y h p s) (output Y h p s r 1) with t|t|t
    · exact v (matTrans (lowerEdge g e a k) (matTrans t y))
    · rw [← t] at y
      exact v (matTrans (lowerEdge g e a k) y)
    exact delay g e m l t
  subst r
  exact ⟨k,_,.copy _ _ _ a e m,v⟩

theorem matchAt (o : SameUntil M N w) (xw : x < w) (a : Match M h u x) :
    Match N h u x := by
  have l := a.le
  exact ⟨⟨by rw [← o.pathAt xw];exact a.chain.1,
    by rw [← o.dadEq xw,← o.dadEq (by omega : u < w)];exact a.chain.2⟩,
    fun j v => by rw [← o _ xw,← o u (by omega)];exact a.tail _ v⟩

theorem siteAt (o : SameUntil M N w) (xw : x < w) (a : Site M h u x) :
    Site N h u x :=
  ⟨⟨matchAt o xw a.near.1,a.near.2.1,
    fun _ c b => a.near.2.2 _ (matchAt o.flip xw c) b⟩,
   fun _ l _ b m => a.free _ l _ b (matchAt o.flip xw m)⟩

def FiniteAt (M : Rows) (p w : Nat) :=
  ∀ h s, Site M h s p → ¬ Loss (trace M s) (trace M p) (w-p)

theorem transport (o : SameUntil M N w) (l : p < w) (a : FiniteAt M p w) :
    FiniteAt N p w := by
  intro j s b bad
  have u := b.near.2.1
  exact a j s (siteAt o.flip l b)
    (bad.switch (fun _ t => traceEq o.flip (by omega)) (fun _ t => traceEq o.flip (by omega)))

theorem finiteIff (g : Legal T) (l : p < T.length) :
    Check T p ↔ FiniteAt (rows T) p T.length := by
  rw [checkIff l g]
  have eq (h s) (q : Site (rows T) h s p) :
      Meets T p h s ↔ ¬Loss (trace (rows T) s) (trace (rows T) p) (T.length-p) := by
    have v := g _ l
    have d := tightDad v q.near
    have a := q.legal v
    have u := unchanged (rows T) h p
    have b := witnessTrace a d (ordinaryRoot d) u l (q.near.1.upper v) g
    rw [witnessOutput u a d (ordinaryRoot d) l,rowsCols] at b
    rw [← b]
    exact ⟨fun t => ⟨_,t⟩,fun ⟨_,t⟩ => hits q.near.2.1 l t⟩
  exact ⟨fun f h s m => (eq _ _ m).mp (f h s m),fun f h s m => (eq _ _ m).mpr (f h s m)⟩

theorem atCols (v : Mountain M w) (l : p ≤ w) :
    Check (cols M 0 (w+1)) p ↔ FiniteAt M p (w+1) := by
  have g := legalCols (M:=M) (w:=w+1) (fun _ e => v.shorter (Nat.le_of_lt_succ e))
  rw [finiteIff g (by simp;omega),colsSize]
  exact ⟨transport (colsPrefix _ _).flip (by omega),transport (colsPrefix _ _) (by omega)⟩

theorem finalColumn (M : Rows) (p) : FiniteAt M p (p+1) := by
  intro h s _
  apply Twin.no
  intro i l j
  rw [show i = 0 by omega]
  simp [Copies.trace]

#print axioms Check.pass
#print axioms atCols
#print axioms finalColumn
end IHMS2.Bashicu
