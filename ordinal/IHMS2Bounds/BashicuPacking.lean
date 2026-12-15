import IHMS2Bounds.BashicuHoles
namespace IHMS2.Bashicu
open Columns Copies Spine Field Letter Certificate Forest
variable {M N Y : Rows} {a b c d h i j k m n p q r s t u v w x y z : Nat} {L R T A B : Matrix}
variable {f : Nat → Nat → Nat}

open Crown Level
variable {D E : Matrix}

noncomputable def endpoint (D : Matrix) := chooseLeast (fun A => Hole A ∧ MatLT D A)

theorem endpointAfter (d : Std D) : After D (endpoint D) := by
  obtain ⟨A,v⟩ := hasAfter d
  obtain ⟨⟨q,l⟩,p⟩ := chosenLeast (P:=fun B => Hole B ∧ MatLT D B)
    (fun _ t => t.1.tree.std) ⟨_,v.next,v.lt⟩
  exact ⟨q,l,fun _ b g => p _ ⟨b,g⟩⟩

theorem Hole.space (x : Hole A) :
    ∃ φ : Matrix → Matrix, (∀ D, earlier D A → Roof (φ D) A) ∧
      ∀ D E, Std D → MatLT D E → MatLT (φ D) (φ E) :=
  x.choose_spec.1.fill x.choose_spec.2

open Classical in
noncomputable def room (A : Matrix) : Matrix → Matrix :=
  if x : Hole A then x.space.choose else id

noncomputable def pack (D : Matrix) := room (endpoint D) D

theorem packed (d : Std D) : Roof (pack D) (endpoint D) := by
  have x := endpointAfter d
  rw [pack,room,dif_pos x.next]
  exact x.next.space.choose_spec.1 _ ⟨d,x.lt⟩

theorem packInside (d : Std D) (v : Hole A) (l : MatLT D A) : MatLT (pack D) A := by
  rcases (matTri _ _).resolve_left ((endpointAfter d).least A v l) with e|e
  · rw [e];exact (packed d).lt
  exact matTrans (packed d).lt e

theorem packUp (d : Std D) (e : Std E) (l : MatLT D E) : MatLT (pack D) (pack E) := by
  have a := endpointAfter d
  have b := endpointAfter e
  rcases (matTri _ _).resolve_left (a.least _ b.next (matTrans l b.lt)) with z|z
  · rw [pack,pack,z,room,dif_pos a.next]
    exact a.next.space.choose_spec.2 D E d l
  exact matTrans (packed d).lt ((packed e).prior _ a.next.upper z)

theorem packBound (d : Std D) (w : 2 ≤ n) (b : Below n D) : Below n (pack D) :=
  belowOfLe (packed d).src (endpointAfter d).next.tree.std
    ((endpointAfter d).bounded d w b) (matAsym (packed d).lt)

def Missing (f : Nat → Nat → Nat) (D : Matrix) := Std D ∧ ¬ Term f D

theorem inShort (a : Term f D) : Term short D :=
  (intrinsic shortCofinal).mpr ⟨a.sound.1.domain.1,stdBounded a.sound.1,a.sound.2⟩

theorem newTerm (f : Nat → Nat → Nat) (d : Std D) : Missing f (pack D) :=
  ⟨(packed d).src,fun t => (packed d).outside (inShort t)⟩

theorem fullSize (f : Nat → Nat → Nat) : Lists (listBy (Missing f)) (Missing f) :=
  listBySpec (f:=pack) (fun _ t => t.1) (fun _ d => newTerm f d) (fun _ _ => packUp)

#print axioms packInside
#print axioms packUp
#print axioms packBound
#print axioms fullSize
end IHMS2.Bashicu
