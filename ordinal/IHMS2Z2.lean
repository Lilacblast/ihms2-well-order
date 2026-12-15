import IHMS2Z2.BM4ChartAllLevels
import IHMS2Z2.BM4ChartObservationCriterion

namespace IHMS2.OrdinalComparison

open Z2BM4

/-- All finite standard IHMS2 matrices, including the empty matrix and
    excluding the external symbol Limit, have order type |Z₂|. -/
theorem ihms2_eq_z2 : ihms2Ordinal = z2Ordinal := by
  apply IHMS2.Internal.Chart.Arithmetic.Board.equality_of_observations
  intro _ _ d _ _ _ b
  exact b.allLevels d

/-- Counting the external maximum adds exactly one final point. -/
theorem type_with_limit : Ordinal.type Public.smaller = z2Ordinal + 1 := by
  rw [with_limit, ihms2_eq_z2]

end IHMS2.OrdinalComparison

#print IHMS2.OrdinalComparison.ihms2_eq_z2
#print axioms IHMS2.OrdinalComparison.ihms2_eq_z2
#print axioms IHMS2.OrdinalComparison.type_with_limit
