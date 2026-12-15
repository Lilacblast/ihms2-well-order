import IHMS2Z2.BM4DiagramRank
import IHMS2Bounds.BM4LocalRank
import IHMS2Bounds.BM4GuardAssembly

namespace IHMS2.OrdinalComparison
open Columns Copies Certificate Forest BM4Bridge Bashicu
open YesMetaZFC.BMS StabilityFrame Z2BM4 Item1SchemaChallenge

/-- Finite terms only, including the empty matrix. -/
abbrev FiniteTerm := Subtype Forest.Std
def earlier (x y : FiniteTerm) := MatLT x.val y.val

instance finiteWO : IsWellOrder FiniteTerm earlier where
  wf := by
    let f : FiniteTerm → Public.Term := fun x => ⟨some x.val,x.property⟩
    exact InvImage.wf f Public.wellFounded
  trichotomous x y noXY noYX := by
    rcases matTri x.val y.val with l|e|l
    · exact False.elim (noXY l)
    · exact Subtype.ext e
    · exact False.elim (noYX l)

noncomputable def ihms2Ordinal : Ordinal.{0} := Ordinal.type earlier

instance bmWO : IsWellOrder GeneratedArray GeneratedStrictDescent where
  wf := bm4WellOrdered.wellFounded
  trichotomous x y noXY noYX := (bm4WellOrdered.trichotomy x y).resolve_right
    (fun h => h.elim noXY noYX)

theorem lower : z2Ordinal ≤ ihms2Ordinal := by
  rw [z2_eq_bm4]
  change Ordinal.type GeneratedStrictDescent ≤ Ordinal.type earlier
  apply Ordinal.type_le_iff'.mpr
  exact ⟨RelEmbedding.ofMonotone (fun x : GeneratedArray =>
    (⟨code x,BM4Bridge.std x⟩ : FiniteTerm)) (fun _ _ t => ltOfEarlier t)⟩

theorem equality_of_layers (h : Layers) : ihms2Ordinal = z2Ordinal := by
  apply le_antisymm _ lower
  rw [z2_eq_bm4]
  change Ordinal.type earlier ≤ Ordinal.type GeneratedStrictDescent
  obtain ⟨f,_,_,ff⟩ := Address.asItems (Address.toImages h)
  exact Ordinal.type_le_iff'.mpr ⟨RelEmbedding.ofMonotone f (fun x y t => (ff x y).mp t)⟩

theorem layers_of_upper (h : ihms2Ordinal ≤ z2Ordinal) : Layers := by
  rw [z2_eq_bm4] at h
  change Ordinal.type earlier ≤ Ordinal.type GeneratedStrictDescent at h
  obtain ⟨f⟩ := Ordinal.type_le_iff'.mp h
  let map (a : FiniteTerm) := code (f a)
  classical
  let ext (A : Columns.Matrix) := if s : Forest.Std A then map ⟨A,s⟩ else []
  have eq (A) (s : Forest.Std A) : ext A = map ⟨A,s⟩ := dif_pos s
  intro m
  refine ⟨ext,fun A s => ?_,fun A B a b e => ?_⟩
  · rw [eq A s.1]
    exact fromBM4 (f ⟨A,s.1⟩).property
  rw [eq A a.1,eq B b.1]
  exact ltOfEarlier (f.map_rel_iff.mpr e)

theorem equality_iff_layers : ihms2Ordinal = z2Ordinal ↔ Layers :=
  ⟨fun h => layers_of_upper h.le,equality_of_layers⟩

/-- Finite diagrams with an arbitrary numerical mask. The larger (source)
    diagram has to be forward whenever a certificate is used. -/
def edge (h : Nat) (y x : Nat × Nat) :=
  CertificateRank.Forward (M := fullModel) h x.1 x.2 ∧
  CertificateSyntax.Accepted (M := fullModel) h x.1 x.2 y.1 y.2

def Local := ∀ m : Nat, ∃ h : Nat, Nonempty (LocalRank.Chart m (Relation.TransGen (edge h)))

theorem layers_of_local (u : Local) : Layers := by
  intro m
  obtain ⟨h,⟨p⟩⟩ := u m
  obtain ⟨f,_,d⟩ := DiagramRank.onCodes h
  apply p.embeds (fun t => f t.1 t.2)
  intro x y path
  induction path with
  | single e => exact d e.1 e.2
  | tail _ e ih => exact bm4WellOrdered.transitive ih (d e.1 e.2)

theorem equality_of_local (u : Local) : ihms2Ordinal = z2Ordinal :=
  equality_of_layers (layers_of_local u)

def mask (h : Nat) (a : ValidArray) :=
  (a.raw.length, StandardCertificateTrace.ancestryMask h a)

theorem mask_step {h : Nat} {a b : ValidArray}
    (bound : HeightDescent.height_l b ≤ h) (s : YesMetaZFC.BMS.Step a b) :
    edge h (mask h a) (mask h b) := by
  constructor
  · intro k i j kh iw jw e
    apply (StandardCertificateTrace.below_iff i j).mpr
    apply isAncestor_lt (row := k) (array := b.raw)
    exact (StandardCertificateTrace.ancestryMask_at h b
      ((StandardCertificateTrace.below_iff ..).mp kh)
      ((StandardCertificateTrace.below_iff ..).mp iw)
      ((StandardCertificateTrace.below_iff ..).mp jw)).mp e
  · obtain ⟨⟨n,eq⟩,ne⟩ := s
    unfold mask
    simp only [eq]
    exact StandardCertificateTrace.expansionAccepted h b bound n (fun e => ne (eq.trans e))

private abbrev diagram (h : Nat) (a : GeneratedArray) := mask h a.val

private theorem move {h : Nat} {a b : GeneratedArray}
    (bound : HeightDescent.height_l b.val ≤ h) (s : GeneratedStep a b) :
    edge h (diagram h a) (diagram h b) := mask_step bound s

private theorem route {h : Nat} {a b : GeneratedArray}
    (path : GeneratedStrictDescent a b) (bound : HeightDescent.height_l b.val ≤ h) :
    HeightDescent.height_l a.val ≤ h ∧ Relation.TransGen (edge h) (diagram h a) (diagram h b) := by
  induction path with
  | single e => exact ⟨Nat.le_trans (HeightDescent.step_le_l e) bound,.single (move bound e)⟩
  | tail _ e ih =>
    obtain ⟨v,p⟩ := ih (Nat.le_trans (HeightDescent.step_le_l e) bound)
    exact ⟨v,.tail p (move bound e)⟩

/-- The chart criterion loses no strength. In this direction alone, the
    diagrams can simply be the ancestry masks of a BM4 embedding. -/
theorem local_of_layers (layers : Layers) : Local := by
  obtain ⟨g,_,_,lt⟩ := Address.asItems (Address.toImages layers)
  intro m
  let s : FiniteTerm := ⟨start m,(apexB m).sound.1⟩
  let h := HeightDescent.height_l (g s).val
  let fits (A : Columns.Matrix) (x : Nat × Nat) := ∃ a : Forest.Std A,
    HeightDescent.height_l (g ⟨A,a⟩).val ≤ h ∧ x = diagram h (g ⟨A,a⟩)
  refine ⟨h,⟨LocalRank.ofSteps fits ⟨diagram h (g s),s.property,Nat.le_refl _,rfl⟩ ?_⟩⟩
  rintro A B _ a ⟨_,bd,rfl⟩ step
  have b : Forest.Std B := by obtain ⟨_,_,e⟩ := step; exact .move a e
  obtain ⟨sm,down⟩ := route ((lt ⟨B,b⟩ ⟨A,a⟩).mp (step.strict a.domain.1)) bd
  exact ⟨_,⟨b,sm,rfl⟩,down⟩

theorem equality_iff_local : ihms2Ordinal = z2Ordinal ↔ Local :=
  ⟨fun e => local_of_layers (equality_iff_layers.mp e), equality_of_local⟩

#print axioms lower
#print axioms equality_iff_local
end IHMS2.OrdinalComparison
