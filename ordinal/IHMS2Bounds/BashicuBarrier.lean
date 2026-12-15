import IHMS2Bounds.BashicuShift
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}

def Check (T : Matrix) (p : Nat) :=
  ∀ Y h, Mountain Y p → Unchanged Y (rows T) h p →
    Y h p = rows T h p + 1 → (∀ j, h < j → Y j p = 0) →
    ∃ s k, dad Y h p = some s ∧ ¬MatLT (output Y h p s s k) T

def Checks (T : Matrix) := ∀ p, p < T.length → Check T p

theorem Ordinary.check (a : Ordinary M p) (fit : p < w) (v : ∀ i, Mountain M i) :
    Check (cols M 0 w) p := by
  intro Y h g same inc _
  obtain ⟨s,e⟩ := posDad g (by omega : 0 < Y h p)
  obtain ⟨k,high⟩ := passOfRoot fit (fun i _ => v i) g same inc e (ordinaryRoot e)
    (fun _ site => a h s site)
  exact ⟨s,k,e,high⟩

theorem inheritOrdinary (v : ∀ i, Mountain M i)
    (f : ∀ w, ∃ n, w ≤ n ∧ p < n ∧ Check (cols M 0 n) p) : Ordinary M p := by
  intro h s site low
  obtain ⟨i,j,q⟩ := low
  obtain ⟨n,fit,pn,test⟩ := f (p+i+1)
  have a := tightActive M h p
  have t := site.legal (v p)
  have e := tightDad (v p) site.near
  have o := unchanged M h p
  have un : Unchanged (tight M h p) (rows (cols M 0 n)) h p :=
    ⟨fun x l j => (o.pre _ l _).trans (colsRead _ (by omega : x < n) j).symm,
      fun j l => (o.below j l).trans (colsRead _ pn j).symm⟩
  obtain ⟨r,k,d,ok⟩ := test _ h t un (by rw [colsRead _ pn];simp [tight]) a.2
  obtain rfl := Option.some.inj (e.symm.trans d)
  have m := ordinaryRoot e
  have wit := (witnessOutput o t e m pn).mpr ⟨k,ok⟩
  exact (witnessTrace t e m o pn (site.near.1.upper (v _))
    (fun x _ => v x)).mp wit ⟨i,j,by omega,q⟩

theorem Checks.transfer (c : Checks L) (a : p < L.length) (pre : SameUntil (rows L) (rows R) (p+1))
    (b : MatLT R L) : Check R p := by
  intro Y h g o i z
  have t : Unchanged Y (rows L) h p :=
    ⟨fun x l j => (o.pre x l j).trans (pre x (by omega) j).symm,
      fun j l => (o.below j l).trans (pre p (by omega) j).symm⟩
  obtain ⟨s,k,e,f⟩ := c _ a _ _ g t (by rw [pre p (by omega)];exact i) z
  exact ⟨s,k,e,fun l => f (matTrans l b)⟩

theorem propagation (g : Mountain M p) (e : dad M h p = some s)
    (c : Checks (cols M 0 (p+1))) (i) : Ordinary (roll M h p s) i := by
  have rep := layout g e
  apply extendLayout rep _ i
  intro x xp
  have l := (dadPath e).2
  apply inheritOrdinary rep.valid
  intro w
  have fit : w ≤ w * (p-s) := by
    simpa using Nat.mul_le_mul_left w (Nat.sub_pos_of_lt l)
  refine ⟨p+w*(p-s),by omega,by omega,c.transfer (by simp;omega) ?_ ?_⟩
  · intro u t j
    rw [colsRead _ (by omega),colsRead _ (by omega)]
    exact ((rolled g e (ordinaryRoot e)).pre u (by omega) j).symm
  rw [← isOutput g e (ordinaryRoot e)]
  exact lessOfTmp g e (ordinaryRoot e).1 _

theorem copy (g : Mountain M p) (e : dad M h p = some s) (c : Checks (cols M 0 (p+1))) (k) :
    Legal (output M h p s s k) ∧ Checks (output M h p s s k) ∧ Tests (output M h p s s k) := by
  rw [isOutput g e (ordinaryRoot e)]
  have v := (layout g e).valid
  refine ⟨legalCols (fun i _ => v i),?_,?_⟩
  · intro i l
    rw [colsSize] at l
    exact (propagation g e c i).check l v
  intro Y i j l
  rw [colsSize] at l
  exact (propagation g e c i).good.pass l (fun x _ => v x) Y j

#print axioms inheritOrdinary
#print axioms propagation
#print axioms copy
end IHMS2.Bashicu
