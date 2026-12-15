import IHMS2Z2

open IHMS2 IHMS2.OrdinalComparison Z2BM4

#print IHMS2.OrdinalComparison.ihms2Ordinal
#print IHMS2.Forest.Std
#print Z2BM4.z2Ordinal
#check ihms2_eq_z2
#check type_with_limit
#print axioms IHMS2.OrdinalComparison.ihms2_eq_z2
#print axioms IHMS2.OrdinalComparison.type_with_limit

example : Ordinal.type earlier = z2Ordinal := ihms2_eq_z2

example : Ordinal.type Public.smaller = z2Ordinal + 1 := type_with_limit

example : ihms2Ordinal = bm4Ordinal := ihms2_eq_z2.trans z2_eq_bm4

example (m : Nat) : rowOrdinal m < z2Ordinal :=
  equality_iff_strict_rows.mp ihms2_eq_z2 m
