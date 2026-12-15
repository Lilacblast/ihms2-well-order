import IHMS2Bounds.RootReturn
namespace IHMS2.Ridge
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v : Col}

theorem copyEdge (y : Tree B) (g : Hinge (mount V B) t) (l : 2 ≤ t)
    (a : Std A) (ne : A ≠ []) (w : MatLT A (apex (mount V B) t)) :
    Std (mount (graft (mount V B) t A) B ++ [liftRow t zero]) := by
  have z := floorTwo g l a w
  have u := lastMounted y V l A
  unfold graft mount joinV at z u
  rw [List.append_assoc V] at z u
  have f := repeatRight z u
  apply takeStd f
  obtain ⟨c,L,rfl⟩ := List.exists_cons_of_ne_nil ne
  have b : c = zero := funext (starts a.domain.1)
  subst c
  exact ⟨liftWord t L, by simp [mount,graft,joinV,List.append_assoc,liftWord]⟩

theorem clearedDown (vs : Tree V) (valid : Valid 2 B) (l : B.length = p+1)
    (act : Active 0 (fun j => rows B j p)) (z : Std (cleared V B p))
    (x : Std X) (lt : MatLT X B) : Std (mount V X) := by
  have m := valid.1 p (by omega)
  obtain ⟨r,f⟩ := pickExists (m.canon 0) act.1
  obtain ⟨s,o,e,d⟩ := f
  have f : IsPicked (rows B) 0 p r := ⟨s,o,e,d⟩
  have step := Public.FS.expand l (.copy _ _ _ act e f (k:=X.length))
  have more := step.beyond x lt valid.1 ⟨_,valid.2⟩ ⟨_,l,0,act.1⟩ (Nat.le_refl _)
  have m' := (show Move B _ from ⟨List.ne_nil_of_length_pos (by omega),_,step⟩).valid valid
  have h' := List.length_pos_iff.mpr vs.ne
  have ss := lowerMount vs.single h' valid l act e f z X.length
  exact mountDown vs.single h' m' ss x (matAsym more)

theorem lowerChild (v : Single V) (y : Tree B)
    (u : Below 2 B) (l : B.length = p+1) (act : Active 0 (fun j => rows B j p))
    (top : Std (mount V B)) (x : Std X) (lt : MatLT X B)
    (a : Std A) (ne : A ≠ []) (w : MatLT A (mount V B)) :
    Std (mount (graft (mount V (cols (rows B) 0 p)) (rows B 0 p+1) A) X) := by
  have valid : Valid 2 B := ⟨y.std.domain.1,u⟩
  have k := mountedHinge v valid l act top
  rw [mountedApex V l act] at w
  have tc := colsOfLength l
  rw [colsEnd] at tc
  have h : 0 < p := Nat.lt_of_lt_of_le act.1 (positionBound valid.1 (by omega) 0)
  have q : Tree (cols (rows B) 0 p) :=
    ⟨takeStd y.std ⟨_,tc⟩,List.ne_nil_of_length_pos (by rw [colsSize];omega),
      y.single.pre ⟨_,tc⟩⟩
  have t : 2 ≤ rows B 0 p+1 := Nat.succ_le_succ act.1
  have z := copyEdge q k t a ne w
  have vs := k.single a w
  exact clearedDown vs valid l act z x lt

#print axioms lowerChild
end IHMS2.Ridge
