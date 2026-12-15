import IHMS2Bounds.CrestRegion
namespace IHMS2.Terrace
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc Sill Diagonal
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v u z : Col}
variable {P Q : Matrix → Prop} {f : Matrix → Matrix}

theorem innerCopy (y : Tree B) (i : Inner (stack (n+1) V B) v D)
    (s : Std (D ++ [liftRow 2 zero])) : Std (stack (n+1) D B ++ [v]) := by
  have w := stackLast (v:=liftRow 2 zero) y V n (by decide) []
  have h : LastAt (stack (n+1) V B) V.length 1 := by simpa [joinV,plusWord] using w
  have q : LastAt D V.length 1 := by
    obtain ⟨F,rfl⟩ := i.1.1
    have z := h.1
    refine ⟨by rw [List.length_append];omega,(preRows z _ _).trans h.2.1,?_⟩
    intro k u l
    rcases Nat.lt_or_ge k (stack (n+1) V B).length with a|a
    · rw [preRows a];exact h.2.2 k u a
    exact i.1.2 _ a l
  obtain ⟨F,rfl⟩ := i.2
  unfold stack joinV at q s ⊢
  rw [List.append_assoc V,List.append_assoc V] at s q
  have p := repeatRight s q
  apply takeStd p
  exact ⟨F,by simp only [List.append_assoc]⟩

theorem plantedAt (y : Sized n B) (l : B.length = p+1)
    (act : Active h (fun j => rows B j p)) (low : h < n) (x : Tree X) (lt : MatLT X B)
    (g : Rooted W n u) (d : Band (beforeStack n V B p) n (clip n (rising B p)) (Arc.peak W n u))
    (a : earlier A (Arc.peak W n u)) :
    ∃ D, Planted n X D ∧ MatLT A D ∧ MatLT D (Arc.peak W n u) := by
  have valid : Valid (n+1) B := ⟨y.1.std.domain.1,y.2⟩
  have ip := Nat.lt_of_lt_of_le act.1 (positionBound valid.1 (by omega) h)
  obtain ⟨D,i,f,q,s,b,z⟩ := d.tail g (fun j m => by simp [clip,Nat.not_lt_of_ge m]) a
  have r := clearedStack q y.1 valid l act low (innerCopy (initTree y.1 l ip) i s) x.std lt
  refine ⟨_,⟨D,f,List.length_pos_iff.mpr q.ne,r,rfl⟩,extendRight b _,?_⟩
  apply matTrans _ z
  obtain ⟨c,F,rfl⟩ := List.exists_cons_of_ne_nil x.ne
  have eq : c = zero := funext (starts x.std.domain.1)
  subst c
  apply (samePre D).mpr
  apply MatLT.first
  exact ⟨0,fun _ b => by omega,by simp [Hill.bump,ones,zero,liftRow,inc]⟩

theorem stackPreserves (y : Sized n B) (l : B.length = p+1)
    (act : Active h (fun j => rows B j p)) (low : h < n)
    (x : Tree X) (lt : MatLT X B) (c : Closed P) (m : ∀ U, Planted n X U → P U) (V) :
    Preserves n P (stack (n+1) V B) := by
  let R := Band (beforeStack n V B p) n (clip n (rising B p))
  have valid : Valid (n+1) B := ⟨y.1.std.domain.1,y.2⟩
  have b := Nat.lt_of_lt_of_le act.1 (positionBound valid.1 (by omega) h)
  refine ⟨R,?_,fun _ _ r => Band.step r (fun j u => by simp [clip,Nat.not_lt_of_ge u]),?_⟩
  · rw [asPeak V valid l act low]
    apply bandStart _ (by omega)
    simpa [clip,rising,show 0<n by omega] using Nat.succ_le_succ (y.1.single p b (by omega))
  intro T Z region link
  have t := link.tree
  obtain ⟨_,_,_,_,_,_,_,rfl,g,_⟩ := link
  apply c t
  intro A a
  obtain ⟨D,i,u,w⟩ := plantedAt y l act low x lt g region a
  exact ⟨D,m D i,u,w⟩

theorem lowReady (f : Filled n V) (y : Sized n B) (l : B.length = p+1)
    (act : Active h (fun j => rows B j p)) (low : h < n) (std : Std (stack (n+1) V B)) :
    ReadyAt n (stack (n+1) V B) := by
  have valid : Valid (n+1) B := ⟨y.1.std.domain.1,y.2⟩
  have b := Nat.lt_of_lt_of_le act.1 (positionBound valid.1 (by omega) h)
  rw [asPeak V valid l act low]
  apply stackReady (initTree y.1 l b) (lowPeak f y.1 y.2 l act low std)
  simpa [clip,rising,show 0<n by omega] using Nat.succ_le_succ (y.1.single p b (by omega))

#print axioms innerCopy
#print axioms plantedAt
#print axioms stackPreserves
#print axioms lowReady
end IHMS2.Terrace
