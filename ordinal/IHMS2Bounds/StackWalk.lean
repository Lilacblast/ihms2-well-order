import IHMS2Bounds.StackBridge
namespace IHMS2.Arc
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

def rising (A : Matrix) (p : Nat) : Col := fun j => rows A j p + 1

theorem stackClip (V) (a : Valid n A) (l : A.length = p+1) :
    stack n V A = shelf n V A p (clip n (rising A p)) := by
  rw [stackEnd n V l]
  congr 1
  funext j
  by_cases t : j < n
  · simp [Hill.bump,ones,t,clip,rising]
  simp [Hill.bump,ones,t,clip,atRow a.2 (by omega : p < A.length) (Nat.le_of_not_gt t)]

theorem stackUpper (v : Single V) (b : 0 < V.length) (a : Valid (n+1) A)
    (l : A.length = p+1) (act : Active n (fun j => rows A j p))
    (e : dad (rows A) n p = some s) (pick : IsPicked (rows A) n p r)
    (std : Std (stack (n+1) V A)) (k) :
    Public.FS (some (stack (n+1) V A)) k
      (some (stack (n+1) V (output (rows A) n p s r k))) := by
  rw [stackEnd (n+1) V l] at std ⊢
  apply shelfStep v b a l act e pick std (fun _ _ => rfl)
  intro j w
  simp [Hill.bump,act.2 j w,ones,show ¬j < n+1 by omega]

theorem stackLower (v : Single V) (b : 0 < V.length) (a : Valid n A)
    (l : A.length = p+1) (act : Active h (fun j => rows A j p))
    (e : dad (rows A) h p = some s) (pick : IsPicked (rows A) h p r)
    (std : Std (shelf n V A p (clip m (rising A p)))) (le : h < m) (k) :
    Std (stack n V (output (rows A) h p s r k)) := by
  have hh : h < n := Nat.lt_of_not_ge fun x =>
    Nat.ne_of_gt act.1 (atRow a.2 (by omega) x)
  have st : Std (shelf n V A p (clip (h+1) (rising A p))) := by
    apply clearRise std le
    intro j t _
    simp [rising,act.2 _ t]
  apply Public.Standard.move st
  refine shelfStep v b a l act e pick st ?_ ?_ k
  · intro j w
    simp [clip,rising,ones,show j<h+1 by omega,show j<n by omega]
  intro j w
  simp [clip,show ¬j<h+1 by omega]

theorem stackMove (v : Single V) (b : 0 < V.length) (a : Valid n A)
    (std : Std (stack n V A)) (m : Move A B) : Std (stack n V B) := by
  obtain ⟨ne,k,m⟩ := m
  cases m with
  | zero => contradiction
  | @expand _ p _ _ l q =>
    rw [stackClip V a l] at std
    cases q with
    | pop =>
      apply takeStd std
      exact List.prefix_append _ _
    | copy h s r act e f =>
      have u : h < n := Nat.lt_of_not_ge fun w =>
        Nat.ne_of_gt act.1 (atRow a.2 (by omega) w)
      exact stackLower v b a l act e f std u k

theorem stackDown (v : Single V) (b : 0 < V.length) (a : Valid n A)
    (std : Std (stack n V A)) (y : Std B) (le : ¬MatLT A B) : Std (stack n V B) := by
  obtain ⟨k,w⟩ := (allAbove y a).mpr le
  clear le y
  induction w with
  | stay => exact std
  | go m _ ih => exact ih (m.valid a) (stackMove v b a std m)

#print axioms stackUpper
#print axioms stackDown
end IHMS2.Arc
