import IHMS2Bounds.BM4Moves

namespace IHMS2.BM4Bridge
open Columns Copies Spine Field Letter Certificate Forest Bashicu Engine YesMetaZFC.BMS
variable {a b : BMSArray} {n x y z h j p s k i : Nat} {M : Rows}

variable {A B : ValidArray} {T : Matrix}

theorem supportLe {v : List Nat} (off : ∀ j, n ≤ j → unpad v j = 0) :
    supportHeight v ≤ n := by
  induction v generalizing n with
  | nil => exact Nat.le_trans (supportHeight_le_length []) (Nat.zero_le _)
  | cons x xs ih =>
    rw [supportHeight_cons_l]
    cases n with
    | zero =>
      have z : x = 0 := off 0 (Nat.le_refl _)
      have t : supportHeight xs = 0 := Nat.eq_zero_of_le_zero
        (ih (n:=0) (fun j _ => off (j+1) (Nat.zero_le _)))
      simp [z,t]
    | succ n =>
      have e := ih (n:=n) fun j b => off (j+1) (Nat.succ_le_succ b)
      split <;> (try split) <;> omega

theorem heightBound (a : BMSArray) (n : Nat) : trimHeight a ≤ n ↔ Below n (decodeBM a) := by
  constructor
  · rintro b c m j l
    obtain ⟨v,vv,rfl⟩ := List.mem_map.mp m
    unfold unpad
    cases k : v[j]? with
    | none => rfl
    | some w =>
      change w = 0
      apply Classical.byContradiction
      intro nz
      have := row_lt_supportHeight_of_getElem?_eq_some v j w k nz
      have := supportHeight_le_trimHeight_of_mem vv
      omega
  · intro d
    have aux (xs : BMSArray) (u : ∀ v ∈ xs, supportHeight v ≤ n)
        (m : Nat) (l : m ≤ n) :
        xs.foldl (fun r v => max r (supportHeight v)) m ≤ n := by
      induction xs generalizing m with
      | nil => exact l
      | cons v vs ih =>
        exact ih (fun w e => u w (List.mem_cons_of_mem v e)) _
          (by change max m (supportHeight v) ≤ n; have := u v (by simp); omega)
    exact aux a (fun v vv => supportLe (d _ (List.mem_map.mpr ⟨v,vv,rfl⟩))) 0 (Nat.zero_le _)

theorem repack (u : UniformHeight n a) : pack n (decodeBM a) = a := by
  unfold pack decodeBM Engine.read
  rw [List.map_map]
  refine Eq.trans ?_ (List.map_id a)
  apply List.map_congr_left
  intro v e
  have z := u v e
  change pad n (unpad v) = v
  apply List.ext_getElem (by simp [z])
  intro i l r
  simp [pad,unpad,List.getElem?_eq_getElem r]

theorem inject (e : decodeBM A.raw = decodeBM B.raw) : A = B := by
  have h : trimHeight A.raw = trimHeight B.raw := by
    apply Nat.le_antisymm
    · rw [heightBound,e,← heightBound]; exact Nat.le_refl _
    · rw [heightBound,← e,← heightBound]; exact Nat.le_refl _
  apply ValidArray.ext
  calc
    A.raw = pack (trimHeight A.raw) (decodeBM A.raw) := (repack (heightOf A)).symm
    _ = pack (trimHeight B.raw) (decodeBM B.raw) := by rw [h,e]
    _ = B.raw := repack (heightOf B)

theorem popMove (len : (decodeBM A.raw).length = p+1)
    (z : ∀ j, fields A.raw j p = 0) (k) :
    decodeBM (A.expand k).raw = cols (fields A.raw) 0 p := by
  rw [ValidArray.raw_expand]
  exact popEq (heightOf A) (by simpa [decodeBM] using len) z k

theorem copyMove (len : (decodeBM A.raw).length = p+1)
    (g : Mountain (fields A.raw) p)
    (act : Active h (fun j => fields A.raw j p)) (par : dad (fields A.raw) h p = some s) (k) :
    decodeBM (A.expand k).raw = output (fields A.raw) h p s s k := by
  have la : A.raw.length = p+1 := by simpa [decodeBM] using len
  obtain ⟨v,hn⟩ := peakOf (heightOf A) la act par
  rw [ValidArray.raw_expand]
  exact copyEq (heightOf A) la g par v hn k

theorem onto (t : Term short T) :
    ∃ A : ValidArray, YesMetaZFC.BMS.Generated A ∧ decodeBM A.raw = T := by
  induction t with
  | zero => exact ⟨_,.expand (.expand (.seed 0) 0) 0,rfl⟩
  | top n => exact ⟨_,.seed (n+1),seedEq _⟩
  | pop _ l z ih =>
    obtain ⟨A,g,rfl⟩ := ih
    exact ⟨_,.expand g 0,popMove l z 0⟩
  | next _ l act par k ih =>
    obtain ⟨A,g,rfl⟩ := ih
    exact ⟨_,.expand g k,copyMove l ((fromBM4 g).sound.1.domain.1 _ (by omega)) act par k⟩

#print axioms heightBound
#print axioms inject
#print axioms onto
end IHMS2.BM4Bridge
