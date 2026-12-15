import IHMS2Bounds.ReturnRegion
namespace IHMS2.Diagonal
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc Sill
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}
variable {P Q : Matrix → Prop} {f : Matrix → Matrix}

theorem interiorLast (y : Tree B) (i : Interior (mount V B) t D) :
    LastAt D V.length 1 := by
  have w := lastMounted y V (by decide : 2 ≤ 2) []
  have h : LastAt (mount V B) V.length 1 := by simpa [graft,liftWord] using w
  obtain ⟨F,rfl⟩ := i.1.1
  have z := h.1
  refine ⟨by rw [List.length_append];omega,(preRows z _ _).trans h.2.1,?_⟩
  intro k u l
  rcases Nat.lt_or_ge k (mount V B).length with a|a
  · rw [preRows a];exact h.2.2 k u a
  exact i.1.2 _ a l

theorem interiorCopy (y : Tree B) (i : Interior (mount V B) t D)
    (s : Std (D ++ [liftRow 2 zero])) : Std (mount D B ++ [liftRow t zero]) := by
  have q := interiorLast y i
  obtain ⟨F,rfl⟩ := i.2
  unfold mount joinV at q s ⊢
  rw [List.append_assoc V,List.append_assoc V] at s q
  have h := repeatRight s q
  apply takeStd h
  exact ⟨F,by simp only [List.append_assoc]⟩

theorem mountAt (y : Index B) (l : B.length = p+1)
    (act : Active 0 (fun j => rows B j p)) (x : Tree X) (lt : MatLT X B)
    (g : Ground W b) (u : RegionAt (mount V (cols (rows B) 0 p)) (rows B 0 p+1) (apex W b))
    (a : earlier A (apex W b)) :
    ∃ D, Nest X D ∧ MatLT A D ∧ MatLT D (apex W b) := by
  have v : Valid 2 B := ⟨y.1.std.domain.1,y.2⟩
  have ip := Nat.lt_of_lt_of_le act.1 (positionBound v.1 (by omega) 0)
  obtain ⟨D,i,q,s,d,z⟩ := u.tail g a
  have h := clearedDown q v l act (interiorCopy (initTree y.1 l ip) i s) x.std lt
  refine ⟨_,⟨D,q.single,List.length_pos_iff.mpr q.ne,h,rfl⟩,extendRight d _,?_⟩
  apply matTrans _ z
  obtain ⟨c,F,rfl⟩ := List.exists_cons_of_ne_nil x.ne
  have eq : c = zero := funext (starts x.std.domain.1)
  subst c
  exact (samePre D).mpr (.first ⟨0,fun _ b => by omega,by decide⟩)

theorem stableAt (y : Index B) (l : B.length = p+1)
    (act : Active 0 (fun j => rows B j p)) (x : Tree X) (lt : MatLT X B)
    (c : Closed P) (m : ∀ U, Nest X U → P U) (V) : Stable P (mount V B) := by
  let R := RegionAt (mount V (cols (rows B) 0 p)) (rows B 0 p + 1)
  refine ⟨R,?_,fun _ _ r => RegionAt.step r,?_⟩
  · rw [mountedApex V l act]
    exact initial _ (Nat.succ_le_succ act.1)
  intro T Z region link
  have t := link.tree
  obtain ⟨_,_,_,_,_,_,rfl,g,_⟩ := link
  apply c t
  intro A a
  obtain ⟨D,i,u,v⟩ := mountAt y l act x lt g region a
  exact ⟨D,m D i,u,v⟩

#print axioms mountAt
#print axioms stableAt
end IHMS2.Diagonal
