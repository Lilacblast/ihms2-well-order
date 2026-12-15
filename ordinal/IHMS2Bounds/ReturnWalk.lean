import IHMS2Bounds.ReturnBridge
namespace IHMS2.Ridge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem mountEnd (V) (l : A.length = p+1) :
    mount V A = ready V A p (Hill.bump (ones 2) (fun j => rows A j p)) := by
  have t := colsOfLength l
  rw [colsEnd] at t
  conv => lhs;rw [← t]
  simp [ready,mount,joinV,plusWord]

theorem upperMount (v : Single V) (b : 0 < V.length) (a : Valid 2 A)
    (l : A.length = p+1) (act : Active 1 (fun j => rows A j p))
    (e : dad (rows A) 1 p = some s) (pick : IsPicked (rows A) 1 p r)
    (std : Std (mount V A)) (k) :
    Public.FS (some (mount V A)) k
      (some (mount V (output (rows A) 1 p s r k))) := by
  rw [mountEnd V l] at std ⊢
  apply readyStep v b a l act e pick std (fun _ _ => rfl)
  intro j w
  simp [Hill.bump,act.2 j w,ones,show ¬j < 2 by omega]

def cleared (V A : Matrix) (p : Nat) :=
  ready V A p (liftRow (rows A 0 p+1) zero)

theorem lowerMount (v : Single V) (b : 0 < V.length) (a : Valid 2 A)
    (l : A.length = p+1) (act : Active 0 (fun j => rows A j p))
    (e : dad (rows A) 0 p = some s) (pick : IsPicked (rows A) 0 p r)
    (std : Std (cleared V A p)) (k) :
    Std (mount V (output (rows A) 0 p s r k)) := by
  refine .move std (readyStep v b a l act e pick std ?_ ?_ k)
  · intro j w
    obtain rfl : j = 0 := by omega
    exact Nat.zero_add _
  intro j w
  simp [liftRow,inc,zero,Nat.ne_of_gt w]

theorem mountedApex (V) (l : A.length = p+1) (act : Active 0 (fun j => rows A j p)) :
    mount V A = apex (mount V (cols (rows A) 0 p)) (rows A 0 p+1) := by
  rw [mountEnd V l,ready,apex]
  congr 2
  funext j
  cases j with
  | zero => rfl
  | succ j =>
    rw [Hill.bump,show rows A (j+1) p = 0 from act.2 _ (Nat.succ_pos _),Nat.zero_add]
    simp [tip,Numbered.mark,ones];split <;> split <;> omega

theorem mountedHinge (v : Single V) (a : Valid 2 A) (l : A.length = p+1)
    (act : Active 0 (fun j => rows A j p)) (std : Std (mount V A)) :
    Hinge (mount V (cols (rows A) 0 p)) (rows A 0 p+1) := by
  rw [mountedApex V l act] at std
  have h : 0 < p := Nat.lt_of_lt_of_le act.1 (positionBound a.1 (by omega) 0)
  have u := colsOfLength l
  rw [colsEnd] at u
  have pre : cols (rows A) 0 p <+: A := ⟨_,u⟩
  exact mountHinge v (a.pre pre).1
    (List.ne_nil_of_length_pos (by rw [colsSize];omega)) std (Nat.succ_pos _)

theorem mountMove (v : Single V) (b : 0 < V.length) (a : Valid 2 A)
    (std : Std (mount V A)) (m : Move A B) : Std (mount V B) := by
  obtain ⟨ne,k,m⟩ := m
  cases m with
  | zero => contradiction
  | @expand _ p _ _ l q =>
    cases q with
    | pop =>
      apply takeStd std
      rw [mountEnd V l]
      exact List.prefix_append _ _
    | copy h s r act e f =>
      have u : h < 2 := Nat.lt_of_not_ge fun w =>
        Nat.ne_of_gt act.1 (atRow a.2 (by omega) w)
      rcases Nat.eq_zero_or_pos h with rfl|w
      · exact lowerMount v b a l act e f (bareTip (mountedHinge v a l act std)) k
      obtain rfl : h = 1 := by omega
      exact .move std (upperMount v b a l act e f std k)

theorem mountDown (v : Single V) (b : 0 < V.length) (a : Valid 2 A)
    (std : Std (mount V A)) (y : Std B) (le : ¬MatLT A B) : Std (mount V B) := by
  obtain ⟨k,w⟩ := (allAbove y a).mpr le
  clear le y
  induction w with
  | stay => exact std
  | go m _ ih => exact ih (m.valid a) (mountMove v b a std m)

#print axioms upperMount
#print axioms mountDown
end IHMS2.Ridge
