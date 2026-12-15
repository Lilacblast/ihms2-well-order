import IHMS2Bounds.CrownPaths
namespace IHMS2.Crown
open Columns Copies Spine Certificate Routes Forest
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}

theorem Fits.parent (f : Fits M Y p h n) (e : dad M h p = some s) :
    dad Y h (p+1) = some (s+1) := by
  rw [f.dads (Nat.le_refl _) (Nat.le_refl _),e];rfl

theorem Fits.noRoot (f : Fits M Y p h n) (sp : s < p)
    (v : InR Y h (p+1) (s+1) x) : x ≠ 0 := by
  intro e;subst x
  have t := v.1.1
  rw [dadWhenZero (f.root _),f.dads (Nat.le_of_lt sp) (Nat.le_refl _)] at t
  contradiction

theorem Fits.roots (f : Fits M Y p h n) (sp : s < p) (rp : r < p) :
    InR Y h (p+1) (s+1) (r+1) ↔ InR M h p s r := by
  rw [InR,Tmp,InR,Tmp,f.dads (Nat.le_of_lt rp) (Nat.le_refl _),
    f.dads (Nat.le_of_lt sp) (Nat.le_refl _),Option.some.injEq,freshInj,
    f.paths (Nat.le_refl _) (Nat.le_succ _)]
  simp [TailEq,f.pre _ rp,f.pre _ sp]

theorem Fits.alive (f : Fits M Y p h n) (w : r+i ≤ p) (l : j < h) :
    Live (drop Y (r+1)) j i ↔ Live (drop M r) j i := by
  have a := inDrop (Y:=M) (j:=j) (Nat.le_add_right r i)
  have b := inDrop (Y:=Y) (j:=j) (Nat.le_add_right (r+1) i)
  rw [Nat.add_sub_cancel_left] at a b
  rw [← a,← b,show r+1+i=r+i+1 by omega,f.paths w (by omega)]
  simp

theorem Fits.difference (f : Fits M Y p h n) (l : j < h) (rp : r ≤ p) :
    delta (drop Y (r+1)) (p+1-(r+1)) j = delta (drop M r) (p-r) j := by
  simp only [delta,drop,Nat.add_zero,Nat.add_sub_of_le rp,show r+1+(p-r)=p+1 by omega,
    f.cell rp (Nat.le_of_lt l),f.cell (Nat.le_refl _) (Nat.le_of_lt l),Nat.add_sub_add_right]

theorem Fits.deltaCell (f : Fits M Y p h n) (w : r+i ≤ p) (j k) :
    (if j < h ∧ Live (drop Y (r+1)) j i then k * delta (drop Y (r+1)) (p-r) j else 0) =
    (if j < h ∧ Live (drop M r) j i then k * delta (drop M r) (p-r) j else 0) := by
  by_cases l : j < h
  · have t := f.difference l (by omega : r ≤ p)
    rw [Nat.succ_sub_succ_eq_sub] at t
    simp [l,f.alive w l,t]
  simp [l]

theorem Fits.block (f : Fits M Y p h n) (g : Mountain M p) (t : Mountain Y (p+1))
    (e : dad M h p = some s) (q : InR M h p s r) (i j) :
    blockStream Y h (p+1) (s+1) (r+1) j i =
    blockStream M h p s r j i + ones n j := by
  have rp := (q.1.candidate (g.canon _) e).1
  have u := (f.roots (dadPath e).2 rp).mpr q
  have w := Nat.mod_lt i (Nat.sub_pos_of_lt rp)
  rw [blockStream,blockStream,actualColumn (t.canon _) (f.parent e) u.1,
    actualColumn (g.canon _) e q.1,Nat.succ_sub_succ_eq_sub,
    f.deltaCell (by omega),drop,drop,show r+1+i%(p-r)=r+i%(p-r)+1 by omega,
    f.pre _ (by omega)]
  omega

theorem mappedCols (v : ∀ i, i < w → ∀ j, Y j i = M j i + ones n j) :
    cols Y 0 w = (cols M 0 w).map (shift n) := by
  simp only [cols,List.map_map]
  apply List.map_inj_left.mpr
  intro i h
  simp only [Function.comp_apply,shift,Nat.zero_add]
  exact funext (v i (List.mem_range.mp h))

theorem Fits.prefix (f : Fits M Y p h n) :
    cols Y 0 (p+1) = wrap n (cols M 0 p) := by
  have t := Forest.prefixData Y 1 p
  rw [Nat.add_comm 1 p] at t
  have z : cols Y 0 1 = [zero] := by rw [stepCols,show (fun j => Y j 0) = zero from funext f.root];rfl
  rw [t,z,wrap,mappedCols (M:=M) (Y:=drop Y 1) (w:=p) (n:=n)
    (fun i w j => by rw [drop,Nat.add_comm];exact f.pre _ w _)]
  rfl

theorem Fits.outputEq (f : Fits M Y p h n) (g : Mountain M p) (t : Mountain Y (p+1))
    (e : dad M h p = some s) (q : InR M h p s r) (k) :
    output Y h (p+1) (s+1) (r+1) k = wrap n (output M h p s r k) := by
  rw [output,output,f.prefix,Nat.succ_sub_succ_eq_sub,
    mappedCols (w:=k*(p-r)) (fun i _ => f.block g t e q i)]
  simp [wrap]

#print axioms Fits.roots
#print axioms Fits.alive
#print axioms Fits.outputEq
end IHMS2.Crown
