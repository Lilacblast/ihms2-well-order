import IHMS2

#check IHMS2.Public.standardWellOrder
#check IHMS2.Public.leastStandard
#check IHMS2.Engine.reachIff
#check IHMS2.Engine.arrayWellOrder
#check IHMS2.Engine.rawNoDescent
#check IHMS2.Engine.fsExact
#check IHMS2.Engine.fsLess

#print axioms IHMS2.Public.standardWellOrder
#print axioms IHMS2.Public.leastStandard
#print axioms IHMS2.Engine.reachIff
#print axioms IHMS2.Engine.arrayWellOrder
#print axioms IHMS2.Engine.rawNoDescent
#print axioms IHMS2.Engine.fsExact
#print axioms IHMS2.Engine.fsLess

open IHMS2.Engine in
example : step none 1 = some [[0,0],[1,1]] := by decide

open IHMS2.Engine in
example : step (step (step none 0) 0) 0 = some [] := by decide
