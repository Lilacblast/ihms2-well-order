import IHMS2Z2.BM4ChartRootComparison
import IHMS2Z2.BM4ChartLeadBoard

namespace IHMS2.Internal.Chart

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4
open DiagramFormula (N S NT ST)
open Z2BM4.DiagramColumns (Num Real member column below pair zero succ)
open Z2BM4.DiagramPairing (below_trans below_irrefl below_trichotomy)
variable {M : Structure.{0,0,0,0} sig} {B F G : SortContext sig} {s t : sig.SortSymbol}

open OrdinalChart (Code IsWellOrder InitialIso Below)
open OrdinalTypes (Label OrdType typeOf)
variable {hM : Theory.Models M Z2}

open OP Machine Inner Mirror
open Inner.Word Inner.Letter
namespace Arithmetic.Board
variable {X : Real M} {K : Tables} {w : Nat} (b : Board (model hM X) K w)
variable {i j k l n m x y z p q : Num M}
variable {f g : OrdType hM → Num M} {U V : OrdType hM → Obj hM X}
variable {P Q R A B : Obj hM X}

open IHMS2.OrdinalComparison

/-- These are the remaining geometric obligations. At level zero the
    abstract layer uses physical row one. -/
def Layers (d : 0 < w) :=
  ∃ D : Nat → Inner.Layer hM X,
    (D 0).Bottom ∧
    (∀ i, i < w-1 → (D i).Up (D (i+1))) ∧
    (∀ i, i < w-1 → (D i).Down (D (i+1))) ∧
    (D (w-1)).Top ∧
    (∀ x, b.Actual d 0 x → (D 0).actual x) ∧
    ∀ x y, (D 0).obs.V x y → b.LE d x y

theorem equality_of_layers (s : ∀ w, 2 ≤ w → ∀ (d : 0 < w)
    (M : Structure.{0,0,0,0} sig) (hM : Theory.Models M Z2) (X : Real M)
    (b : Board (model hM X) nativeTables w), b.Layers d) :
    ihms2Ordinal = z2Ordinal := by
  apply equality_of_leading
  intro w l
  have d : 0 < w := by omega
  obtain ⟨φ,h⟩ := History.leadPresents w
  refine ⟨φ,h,?_⟩
  intro M hM X e
  obtain ⟨b,t⟩ := Input.assemble (M := model hM X) e d h
  obtain ⟨D,x,u,v,y,g,z⟩ := s w l d M hM X b
  exact b.leading d (L := relIn hM X φ) t D x u v y g z

end Arithmetic.Board
#print axioms Arithmetic.Board.equality_of_layers

end IHMS2.Internal.Chart
