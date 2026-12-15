import IHMS2Bounds.InsideSeam
namespace IHMS2.Sill
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem hingeParent (a : Hinge A t) (g : Std (graft V b (apex A t))) :
    dad (rows (apex (graft V b A) (b+t))) 1 (graft V b A).length = some V.length := by
  have e := (apexOffset a.top (apexLen _ _) (apexActive _ _) a.pos g).parent a.originDad
  rw [Nat.add_zero,graftApex] at e
  rwa [show (graft V b A).length = V.length+A.length by simp [graft]]

theorem joinPicked (a : Hinge A t) (x : Hinge X h) (c : Tree C)
    (l : MatLT (apex X h) C) (z : MatLT (apex X h) (apex A t))
    (g : Ground (graft V b A) (b+t)) (q : Std (C ++ apex X h))
    (u : Tree (graft (graft V b A) (b+t) (C ++ apex X h))) :
    IsPicked (rows (graft (graft V b A) (b+t) (C ++ apex X h))) 1
      ((graft V b A).length + (C.length + X.length)) 0 := by
  have w : (C ++ apex X h).length = C.length + X.length + 1 := by simp [Nat.add_assoc]
  have active : Active 1 (fun j => rows (C ++ apex X h) j (C.length + X.length)) := by
    simp only [postRows];exact apexActive X h
  have zero : rows (C ++ apex X h) 0 C.length = 0 := by
    simpa using (postRows C (apex X h) 0 0).trans (starts x.top.domain.1 0)
  have par : dad (rows (C ++ apex X h)) 1 (C.length+X.length) = some C.length := by
    rw [boundaryDad zero,rowsDrop,x.originDad];simp
  have cg : Std (graft V b (apex A t)) := by rw [graftApex];exact (groundTree g).std
  have d := apexOffset q w active (by have := x.pos;omega) u.std
  apply entryZero d (apexSeam g q (by omega)) (hingeParent a cg) zero par
  intro m
  let B := graft V b A
  let U := graft B (b+t) (C ++ apex X h)
  have len : U.length = B.length + (C.length + X.length) + 1 := by
    rw [show U = graft B (b+t) (C ++ apex X h) from rfl,graft,List.length_append,
      liftLen,w,← Nat.add_assoc]
  have l1 : V.length < B.length + (C.length + X.length) := by
    simp only [B,graft,List.length_append,liftLen];have := a.pos;omega
  have y : rows (graft A t (C ++ apex X h)) 0 0 = 0 := by
    rw [graft,preRows a.pos,← preRows a.pos [tip t]]
    exact starts a.top.domain.1 0
  have one := trialSuffix y (graftNest V b A t (C ++ apex X h)).symm len m l1
  have size : (graft B (b+t) C).length = B.length + C.length := by simp [graft]
  have mem := priorRows (dadPath (d.parent par)).1 (by decide : 1 ≤ 2)
  rw [← size] at mem
  have two := trialSuffix (starts x.top.domain.1 0) (graftTail B (b+t) C (apex X h)) len mem
    (by rw [size];have := x.pos;omega)
  rw [size] at two
  have above : MatLT (apex X h) (graft A t (C ++ apex X h)) := by
    rw [graftTail];exact extendRight (shortTip x.top c l z) _
  intro loss
  unfold small at loss
  rw [one,two,samePre,Spire.liftSign] at loss
  exact matAsym above loss

#print axioms hingeParent
#print axioms joinPicked
end IHMS2.Sill
