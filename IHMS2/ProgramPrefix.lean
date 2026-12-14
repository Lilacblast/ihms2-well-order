import IHMS2.GeneratedWell

namespace IHMS2.Copies
open Columns Spine Field Letter
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {A B C D : Codes}

variable {L R : Matrix}

theorem SameUntil.unpick (eq : SameUntil M N (p+1)) (g : Mountain M p)
    (a : Active h (fun j => M j p)) (e : dad M h p = some s)
    (f : IsPicked M h p r) (t : IsPicked N h p u) : r = u := by
  have gn := eq.legal (Nat.lt_succ_self _) g
  have en := (eq.dadEq (Nat.lt_succ_self _) h).symm.trans e
  have seam := rolled g e (pickIn e f)
  have o : Unchanged M (roll M h p r) h p :=
    ⟨seam.pre.flip,fun j l => (seam.below j l).symm⟩
  have on : Unchanged N (roll M h p r) h p :=
    ⟨fun x v j => (eq x (by omega) j).symm.trans (o.pre _ v _),
      fun j l => (eq p (by omega) j).symm.trans (o.below _ l)⟩
  have site := (replicate g a e f).site
  have rp := ((pickIn e f).1.candidate (g.canon _) e).1
  rw [Nat.add_sub_of_le (Nat.le_of_lt rp)] at site
  exact (isChoice g e o a.2 site.near f).unique
    (isChoice gn en on (fun j l => (eq p (by omega) j).symm.trans (a.2 j l)) site.near t)

theorem Next.transfer (a : Next M p k L) (g : Mountain M p) (eq : SameUntil M N (p+1)) :
    Next N p k L := by
  have b : SameUntil M N p := fun i l j => eq i (by omega) j
  have t := eq p (Nat.lt_succ_self _)
  cases a with
  | pop z =>
    rw [equalLen b]
    exact .pop fun j => (t j).symm.trans (z j)
  | copy h s r act e f =>
    have gn := eq.legal (Nat.lt_succ_self _) g
    have en := (eq.dadEq (Nat.lt_succ_self _) h).symm.trans e
    have an : Active h (fun j => N j p) := by
      rw [← funext t];exact act
    obtain ⟨u,pick⟩ := pickExists (gn.canon h) an.1
    obtain rfl := eq.unpick g act e f pick
    have o : Unchanged M N h p := ⟨b,fun j _ => t j⟩
    have idn : Unchanged N N h p := ⟨fun _ _ _ => rfl,fun _ _ => rfl⟩
    rw [programMatch (g.canon h) e (pickIn e f).1 o,
        ← programMatch (gn.canon h) en (pickIn en pick).1 idn]
    exact .copy h s r an en pick

theorem colsPrefix (M : Rows) (w : Nat) : SameUntil M (rows (cols M 0 w)) w :=
  fun _ l j => (colsRead M l j).symm

theorem colsOfLength (t : L.length = w) : cols (rows L) 0 w = L := by
  rw [← t,rowsCols]

theorem fullPast (a : Generated L) (t : L.length = p+1) : Mountain (rows L) p :=
  a.legal copyLegal p (by omega)

theorem finiteTail (a : Generated L) (t : L.length = p+1) :
    ∃ n, ∀ j, n ≤ j → rows L j p = 0 := by
  obtain ⟨n,_,v⟩ := shapeOf a.finite
  have fit : p < L.length := by omega
  exact ⟨n,fun j l => by
    simp [rows,List.getElem?_eq_getElem fit,v L[p] (List.getElem_mem fit) j l]⟩

theorem selectNext (a : Generated L) (t : L.length = p+1) (k) :
    ∃ R, Next (rows L) p k R := by
  obtain ⟨n,b⟩ := finiteTail a t
  exact Next.exists (fullPast a t) b k

theorem closedNext (a : Generated L) (t : L.length = p+1) (s : Next (rows L) p k R) :
    Generated R ∧ MatLT R L := by
  have c : Generated (cols (rows L) 0 (p+1)) := by rwa [colsOfLength t]
  have g := fullPast a t
  exact ⟨.move c g s,by simpa only [colsOfLength t] using s.less g⟩

#print axioms SameUntil.unpick
#print axioms Next.transfer
#print axioms selectNext
#print axioms closedNext
end IHMS2.Copies
