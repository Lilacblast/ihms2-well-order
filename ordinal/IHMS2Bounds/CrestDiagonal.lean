import IHMS2Bounds.CrestIteration
namespace IHMS2.Terrace
open Columns Copies Spine Certificate Routes Forest Crown Spire Floor Hill Level Ledge Ridge Arc Sill Diagonal
variable {M N Y : Rows} {A B C D E L R S T U V X Z : Matrix}
variable {p n k i j b s r d t x y h u w m : Nat}
variable {v u z : Col}
variable {P Q : Matrix → Prop} {f : Matrix → Matrix}

theorem anyLayer (a : Std A) : Closed (layer A) ∧ Diagonal.Family (layer A) :=
  everywhere (trees.inSet a)

theorem layerSystem (a : Std A) (b : Std B) :
    Lists (level (layer A) B) (Domain (layer A) B) :=
  (anyLayer a).2.lists b

theorem upperBank (d : 0 < n) (x : Sized n X) (g : Bank V (n+1)) :
    Strong (strata X) (summit V (n+1)) := by
  have r := prepared d x
  apply r.enough.family.strongClosed r.closed g.tree
  intro A a
  have len : 1 < (summit V (n+1)).length := by rw [summitLen];exact Nat.succ_lt_succ g.pos
  have y := nextSized x
  obtain ⟨U,m,k,l⟩ := localCofinal (plantMap y g) (fun _ v => (v.tree d).std) g.tree len a
  have u := (prepared d y).plant U m
  rw [successor x.1] at u
  exact ⟨U,u,k,l⟩

theorem heightStrong (w : 2 ≤ n) (a : Std A) (b : Below n A) :
    Strong (layer A) [zero,ones (n+1)] := by
  cases n with
  | zero => omega
  | succ n =>
    have x : Sized n (enumerate A) := ⟨trees.inSet a,(enumHeight (by omega) a).mpr b⟩
    exact upperBank (V:=[zero]) (by omega) x
      ⟨(Public.topSharp _).1,by simp,by omega,by intro i t l;simp at l;omega⟩

theorem heightEquality (w : 2 ≤ n) (a : Std A) (b : Below n A) :
    level (layer A) [zero,ones (n+1)] [] = [zero,ones (n+1)] :=
  ((anyLayer a).2.diagonalIff (Public.topSharp n).1).mp (heightStrong w a b)

theorem heightTerm (w : 2 ≤ n) (a : Std A) (b : Below n A)
    (u : Std U) (d : Below n U) :
    level (layer A) U [zero,ones (n+1)] = [zero,ones (n+1)] :=
  (heightStrong w a b).2 _ ⟨u,(rowSegment u n).mp d⟩

theorem heightSystem (w : 2 ≤ n) (a : Std A) (b : Below n A)
    (u : Std U) (d : Below n U) (T) :
    (∃ D, Std D ∧ Below n D ∧ level (layer A) U D = T) ↔
      Domain (layer A) U T ∧ Below n T := by
  have r := layerSystem a u
  have h (D) (e : Std D) : Below n (level (layer A) U D) ↔ Below n D := by
    rw [rowSegment (r.image e),rowSegment e,← heightTerm w a b u d]
    rw [r.sign e (Public.topSharp n).1,heightTerm w a b u d]
  constructor
  · rintro ⟨D,e,f,rfl⟩
    exact ⟨r.inSet e,(h D e).mpr f⟩
  rintro ⟨y,k⟩
  obtain ⟨D,e,rfl⟩ := r.onto y
  exact ⟨D,e,(h D e).mp k,rfl⟩

theorem layerLow (t : layer A T) (a : Std A) : ¬MatLT T A := by
  induction A using orderWF.induction generalizing T with
  | h A ih =>
    intro l
    obtain ⟨x,u⟩ := (layerEq a _).mp t
    have e := u T ⟨x.std,l⟩
    obtain ⟨c,L,k⟩ := List.exists_cons_of_ne_nil x.ne
    have g : earlier [] T := ⟨.zero,by rw [k];exact .shorter⟩
    have v := (anyLayer x.std).2.baseLists
    have z := v.up g.1 x.std g.2
    have r := e.2 _ g
    rw [baseLevel] at r
    rw [r] at z
    exact ih T ⟨x.std,l⟩ (v.inSet g.1) x.std z

theorem leastLayer (a : Std A) : layer A A ↔ listBy (layer A) [] = A := by
  have r := (anyLayer a).2.baseLists
  constructor
  · intro t
    exact ((matTri _ _).resolve_left (layerLow (r.inSet .zero) a)).resolve_right
      (r.least _ .zero _ ⟨t,by intro _ m;cases m.2⟩)
  intro t
  have f := r.inSet .zero
  rw [t] at f;exact f

theorem selfLayer (w : 2 ≤ n) : layer [zero,ones (n+1)] [zero,ones (n+1)] :=
  (layerEq (Public.topSharp n).1 _).mpr ⟨(heightCritical w).1,fun _ e =>
    heightStrong w e.1 ((rowSegment e.1 n).mpr e.2)⟩

theorem heightMinimum (w : 2 ≤ n) :
    listBy (layer [zero,ones (n+1)]) [] = [zero,ones (n+1)] :=
  (leastLayer (Public.topSharp n).1).mp (selfLayer w)

#print axioms anyLayer
#print axioms heightEquality
#print axioms heightSystem
#print axioms leastLayer
#print axioms heightMinimum
end IHMS2.Terrace
