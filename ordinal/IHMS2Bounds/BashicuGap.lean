import IHMS2Bounds.BashicuOnlySite
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

/-- An open interval with its lower cut given by all ordinary finite copies. -/
def Gap (A : Matrix) (p h s : Nat) (T : Matrix) :=
  Std T ∧ MatLT T A ∧ ∀ k, MatLT (output (rows A) h p s s k) T

theorem ordinaryCofinal (t : Checks T) (a : Std A) (w : A.length = p+1)
    (act : Active h (fun j => rows A j p)) (e : dad (rows A) h p = some s)
    (lt : MatLT T A) : ∃ k, ¬MatLT (output (rows A) h p s s k) T := by
  rcases beforeLast w lt with pre|⟨j,l,u⟩
  · exact ⟨0,by simpa only [output,Nat.zero_mul,cols,List.range_zero,List.map_nil,List.append_nil] using pre⟩
  have g := a.domain.1 p (by omega)
  have inc := u.2.2
  by_cases b : j < h ∨ rows T j p + 1 < rows A j p
  · exact ⟨1,matAsym (keepsOfTmp l u g act e (ordinaryRoot e).1 b)⟩
  obtain rfl : j = h := Nat.le_antisymm
    (Nat.le_of_not_gt (fun v => by have : rows A j p = 0 := act.2 _ v;omega))
    (Nat.le_of_not_gt (fun v => b (.inl v)))
  obtain ⟨x,k,d,v⟩ := t p l _ _ g ⟨u.1.flip,fun i y => (u.2.1 i y).symm⟩ (by omega) act.2
  obtain rfl := Option.some.inj (e.symm.trans d)
  exact ⟨_,v⟩

theorem noBashicu (a : Std A) (w : A.length = p+1)
    (act : Active h (fun j => rows A j p)) (e : dad (rows A) h p = some s)
    (g : Gap A p h s T) (f : Nat → Nat → Nat) : ¬ Term f T := by
  intro t
  obtain ⟨k,b⟩ := ordinaryCofinal t.sound.2 a w act e g.2.1
  exact b (g.2.2 k)

theorem aboveVirtual (a : Std A) (w : A.length = p+1)
    (act : Active h (fun j => rows A j p)) (e : dad (rows A) h p = some s)
    (t : Gap A p h s T) : ¬MatLT T (trial (rows A) h p s) := by
  intro b
  obtain ⟨n,v⟩ := validStd a
  have g := v.mountain p (by omega)
  have l : h < n := Nat.lt_of_not_ge fun q =>
    Nat.ne_of_gt act.1 (atRow v.bound (by omega : p < A.length) q)
  have o := virtualLegal g e (v.fits w) l
  obtain ⟨k,R,y,bad⟩ := universal t.1.domain.2.1 _ o.mountain ⟨n,o.bound⟩ b
  have eq := Option.some.inj (y.unique (virtualFS g e act k))
  subst R
  exact bad (t.2.2 _)

theorem forcesDelay (a : Std A) (w : A.length = p+1)
    (act : Active h (fun j => rows A j p)) (e : dad (rows A) h p = some s)
    (pick : IsPicked (rows A) h p r) (t : Gap A p h s T) : r < s := by
  have g := a.domain.1 p (by omega)
  apply Nat.lt_of_le_of_ne ((pickIn e pick).1.bound (g.canon _) e)
  intro z;subst r
  obtain ⟨k,R,y,bad⟩ := universal t.1.domain.2.1 _ a.domain.1 (stdBounded a) t.2.1
  have eq := Option.some.inj (y.unique (.expand w (.copy h s s act e pick)))
  subst R
  exact bad (t.2.2 _)

theorem minimum (a : Term f A) (w : A.length = p+1)
    (act : Active h (fun j => rows A j p)) (e : dad (rows A) h p = some s)
    (pick : IsPicked (rows A) h p r) (l : r < s) :
    Gap A p h s (trial (rows A) h p s) ∧
      ∀ T, Gap A p h s T → ¬MatLT T (trial (rows A) h p s) := by
  obtain ⟨n,v⟩ := validStd a.sound.1
  have g := v.mountain p (by omega)
  have q : h < n := Nat.lt_of_not_ge fun y =>
    Nat.ne_of_gt act.1 (atRow v.bound (by omega : p < A.length) y)
  have b := upperEdge g e (ordinaryRoot e).1
  rw [colsOfLength w] at b
  exact ⟨⟨virtualStd g e act pick l (by rw [colsOfLength w];exact a.sound.2) (v.fits w) q,
    b,lowerEdge g e act⟩,fun _ => aboveVirtual a.sound.1 w act e⟩

theorem existsIff (a : Term f A) (w : A.length = p+1)
    (act : Active h (fun j => rows A j p)) (e : dad (rows A) h p = some s)
    (pick : IsPicked (rows A) h p r) : (∃ T, Gap A p h s T) ↔ r < s :=
  ⟨fun ⟨_,t⟩ => forcesDelay a.sound.1 w act e pick t,
    fun l => ⟨_,(minimum a w act e pick l).1⟩⟩

#print axioms noBashicu
#print axioms aboveVirtual
#print axioms minimum
#print axioms existsIff
end IHMS2.Bashicu
