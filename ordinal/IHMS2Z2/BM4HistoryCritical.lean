import IHMS2Z2.BM4HistoryWidth
import IHMS2Z2.BM4HistoryForestMinimum
import IHMS2Z2.BM4InternalPrune

/-! Only the last interval left over after all predecessors of bounded width
    have been accounted for needs an internal termination argument. -/
namespace IHMS2.History

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4 Z2BM4.CertifiedPresentation
open DiagramFormula (N S NT numberQuantifiers)
open Item1IntrinsicArithmeticLeaves (Arithmetic)
open YesMetaZFC.BMS StabilityFrame
open Item1IntrinsicSevenChallenger (sentence externalP)
open Item1IntrinsicZ2Ranking (proofCap closedCommand)
open Item1Reduction.Oracle (seedMatrix)
open DiagramColumns (Num Real member)
open Columns Copies Forest BM4Bridge OrdinalComparison

open Internal Primrec

variable {m : Nat} {p q r : Binary}

def Narrow (m i j : Nat) := MatLT (matrix m i) (matrix m j) ∧
    (matrix m i).length ≤ (matrix m j).length

def FinalGap (m i j : Nat) := MatLT (matrix m i) (matrix m j) ∧
    ∀ z, Narrow m z j → MatLT (matrix m z) (matrix m i)

def natOrder : Binary := DiagramColumns.belowAt (numF .here) (numF (.there .here))

theorem order_read {M : Structure.{0,0,0,0} sig} (i j : Num M) :
    Rel natOrder i j ↔ DiagramColumns.below i j :=
  DiagramColumns.below_read _ _ _

theorem order_proven : ProvenCover natOrder := by
  have hp : numberQuantifiers natOrder = true := rfl
  apply (cover_iff_copy hp).mpr
  apply (provenCopy_iff hp).mpr
  intro M hM _
  apply (minimum_cut hM natOrder).mpr
  rintro x ⟨B,h,d⟩
  obtain ⟨v,hv,f⟩ := FirstGap.leastNumber hM B ⟨x,h⟩
  obtain ⟨u,hu,lt⟩ := d v hv
  exact f u ((order_read _ _).mp lt) hu

theorem provenByNumber {R : Nat → Nat → Prop} {f : Nat → Nat}
    (a : Presents p R) (b : Presents r (fun i n => f i = n))
    (l : ∀ i j, R i j → f i < f j) : ProvenCover p := by
  have s : Simulation fullModel p natOrder r := by
    constructor
    · exact fun x _ _ => ⟨f x,(b.2 _ _).mpr rfl⟩
    intro x y n lt e
    have eq : f x = n := (b.2 _ _).mp e
    refine ⟨f y,(order_read _ _).mpr ((StandardCertificateTrace.below_iff ..).mpr ?_),
      (b.2 _ _).mpr rfl⟩
    rw [← eq]
    exact l _ _ ((a.2 _ _).mp lt)
  exact s.proven a.1 rfl b.1 order_proven

theorem narrowPresents (m : Nat) : ∃ q : Binary, Presents q (Narrow m) := by
  have d : Primrec (fun i => (data m i).length) :=
    list_length.comp (dataPR.comp (const m) Primrec.id)
  have b : Primrec₂ (test m) := lex (wordPR.comp (const m) fst) (wordPR.comp (const m) snd)
  have h : Primrec₂ (fun i j => test m i j && decide ((data m i).length ≤ (data m j).length)) :=
    Primrec.and.comp b ((nat_le.comp (d.comp fst) (d.comp snd)).decide)
  obtain ⟨q,u,v⟩ := presentsBool h
  refine ⟨q,u,fun i j => (v _ _).trans ?_⟩
  simp only [Bool.and_eq_true,decide_eq_true_eq,testIff,Narrow,matrix,Engine.read,List.length_map]

theorem narrowProven (b : Presents q (Narrow m)) : ProvenCover q := by
  obtain ⟨_,u⟩ := widthPresents m
  exact provenByNumber b u (fun i j l => widthMono m i j l.1 l.2)

theorem comparisonOrder (a : Presents p (fun i j => MatLT (matrix m i) (matrix m j))) :
    Internal.WeakOrder fullModel p := by
  constructor
  · exact fun i j k l h => (a.2 i k).mpr (matTrans ((a.2 _ _).mp l) ((a.2 _ _).mp h))
  intro i j k l
  rcases matTri (matrix m i) (matrix m k) with e|e|e
  · exact Or.inl ((a.2 _ _).mpr e)
  · have v : MatLT (matrix m i) (matrix m j) := (a.2 i j).mp l
    rw [e] at v
    exact Or.inr ((a.2 _ _).mpr v)
  exact Or.inr ((a.2 _ _).mpr (matTrans e ((a.2 _ _).mp l)))

theorem finalPresents (a : Presents p (fun i j => MatLT (matrix m i) (matrix m j)))
    (b : Presents q (Narrow m)) : Presents (prune p q) (FinalGap m) := by
  refine ⟨prune_numeric a.1 b.1,fun i j => (prune_read ..).trans ?_⟩
  change (Rel (M := fullModel) p i j ∧
    ∀ z : Nat, Rel (M := fullModel) q z j → Rel (M := fullModel) p z i) ↔ _
  simp only [a.2,b.2,FinalGap]

theorem finalExists (m : Nat) : ∃ q : Binary, Presents q (FinalGap m) := by
  obtain ⟨_,h⟩ := graphExists
  obtain ⟨_,b⟩ := narrowPresents m
  exact ⟨_,finalPresents (comparisonPresents h m) b⟩

theorem comparison_iff_final (a : Presents p (fun i j => MatLT (matrix m i) (matrix m j)))
    (b : Presents r (FinalGap m)) : ProvenCover p ↔ ProvenCover r := by
  obtain ⟨q,k⟩ := narrowPresents m
  have f := finalPresents a k
  have s : Refines q p := fun i j l => (a.2 _ _).mpr ((k.2 i j).mp l).1
  rw [proven_prune (comparisonOrder a) a.1 k.1 s]
  exact ⟨fun u => u.2.sub fun i j h => (f.2 _ _).mpr ((b.2 i j).mp h),
    fun u => ⟨narrowProven k,u.sub fun i j h => (b.2 _ _).mpr ((f.2 i j).mp h)⟩⟩

theorem equality_of_final (step : ∀ m, 2 ≤ m → ∃ r : Binary,
    Presents r (FinalGap m) ∧ ProvenCover r) : ihms2Ordinal = z2Ordinal := by
  apply equality_of_heads
  intro m hm
  obtain ⟨r,b,d⟩ := step m hm
  obtain ⟨_,v⟩ := graphExists
  obtain ⟨_,e⟩ := leadPresents m
  have a := comparisonPresents v m
  exact ⟨_,e,(comparison_iff_lead a e).mp ((comparison_iff_final a b).mpr d)⟩

#print axioms order_proven
#print axioms narrowProven
#print axioms comparison_iff_final
#print axioms equality_of_final
end IHMS2.History
