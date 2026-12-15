import IHMS2Bounds.BashicuPacking
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

open Crown Level
theorem trialSingle (a : Tree A) (w : A.length = p+1) (e : dad (rows A) h p = some s)
    (z : 0 < s) : Single (trial (rows A) h p s) := by
  have g := a.std.domain.1 p (by omega)
  have l := (dadPath e).2
  have c := joinInsert g e (ordinaryRoot e) (identity (rows A) h p)
  rw [represented]
  intro i pos b
  rw [colsSize] at b
  rw [colsRead _ b]
  rcases Nat.lt_or_ge i p with u|u
  · rw [virtual,splicePre _ _ _ _ _ i u 0]
    exact a.single i pos (by omega)
  have v : i = (i-(p-s)) + (p-s) := by omega
  rw [v,virtual]
  exact Nat.lt_of_lt_of_le (a.single _ (by omega) (by omega)) (c.up (by omega) 0)

theorem delayedTree (a : Term short A) (w : A.length = p+1)
    (act : Active h (fun j => rows A j p)) (e : dad (rows A) h p = some s)
    (pick : IsPicked (rows A) h p r) :
    Hole A ↔ Single A ∧ r < s := by
  constructor
  · intro v
    refine ⟨v.tree.single,?_⟩
    obtain ⟨X,y,_⟩ := v
    apply forcesDelay a.sound.1 w act e pick (T:=X)
    refine ⟨y.src,y.lt,fun k => y.prior _ (.next a w act e k) ?_⟩
    have t := cutLess (a.sound.1.domain.1 p (by omega)) e (short k (p-s))
    rwa [colsOfLength w] at t
  rintro ⟨single,z⟩
  have t : Tree A := ⟨a.sound.1,List.ne_nil_of_length_pos (by omega),single⟩
  exact ⟨_,roofOfGap a w act e (minimum a w act e pick z).1,trialSingle t w e (by omega)⟩

noncomputable def omitted (f : Nat → Nat → Nat) := listBy (Missing f)

theorem omittedSmall (f : Nat → Nat → Nat) (a : Std A) : ¬MatLT (pack A) (omitted f A) := by
  induction A using orderWF.induction with
  | h A ih =>
    refine (fullSize f).least A a _ ⟨newTerm f a,?_⟩
    intro B b
    rcases (matTri _ _).resolve_left (ih B b b.1) with e|l
    · change MatLT (omitted f B) _
      rw [← e];exact packUp b.1 a b.2
    exact matTrans l (packUp b.1 a b.2)

theorem omittedHeight (f : Nat → Nat → Nat) (a : Std A) (w : 2 ≤ n) :
    Below n (omitted f A) ↔ Below n A :=
  ⟨fun b => belowOfLe a ((fullSize f).image a) b ((fullSize f).above a),
    fun b => belowOfLe ((fullSize f).image a) (packed a).src (packBound a w b) (omittedSmall f a)⟩

theorem omittedCut (f : Nat → Nat → Nat) (a : Std A) (v : Hole B) :
    MatLT (omitted f A) B ↔ MatLT A B := by
  constructor
  · intro l
    rcases (matTri _ _).resolve_left (show ¬MatLT (omitted f A) A from (fullSize f).above a) with e|e
    · rwa [← e]
    exact matTrans e l
  intro l
  rcases (matTri _ _).resolve_left (omittedSmall f a) with e|e
  · rw [← e];exact packInside a v l
  exact matTrans e (packInside a v l)

theorem omittedRange (f : Nat → Nat → Nat) (w : 2 ≤ n) (T : Matrix) :
    (∃ A, Std A ∧ Below n A ∧ omitted f A = T) ↔
    Std T ∧ Below n T ∧ ¬FromTable f T := by
  constructor
  · rintro ⟨A,a,b,rfl⟩
    obtain ⟨u,v⟩ := (fullSize f).inSet a
    exact ⟨u,(omittedHeight f a w).mpr b,fun t => v (algorithm.mp t)⟩
  rintro ⟨u,b,v⟩
  obtain ⟨A,a,e⟩ := (fullSize f).onto (B:=T) ⟨u,fun t => v (algorithm.mpr t)⟩
  exact ⟨A,a,(omittedHeight f a w).mp (by rw [omitted,e];exact b),e⟩

#print axioms delayedTree
#print axioms omittedHeight
#print axioms omittedCut
#print axioms omittedRange
end IHMS2.Bashicu
