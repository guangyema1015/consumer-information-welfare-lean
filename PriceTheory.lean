import Consequences

-- Audit every named result, including supporting lemmas.
-- Equilibrium.lean
#print axioms PriceTheory.revMax
#print axioms PriceTheory.revPos
#print axioms PriceTheory.increasing
#print axioms PriceTheory.lower
#print axioms PriceTheory.indiff
#print axioms PriceTheory.sdec
#print axioms PriceTheory.endpoints
#print axioms PriceTheory.onBand
#print axioms PriceTheory.rising
#print axioms PriceTheory.lowerValue
#print axioms PriceTheory.noJump
#print axioms PriceTheory.bandEq
#print axioms PriceTheory.equilibriumExists
#print axioms PriceTheory.optimalRank
#print axioms PriceTheory.equilibriumValue
#print axioms PriceTheory.compareCDF
#print axioms PriceTheory.equilibriumUnique
#print axioms PriceTheory.monopolyOnly
#print axioms PriceTheory.bertrandOnly
#print axioms PriceTheory.pureEq
#print axioms PriceTheory.monopolyExists
#print axioms PriceTheory.bertrandExists

-- Laws.lean
#print axioms PriceTheory.Nash
#print axioms PriceTheory.nearRank
#print axioms PriceTheory.optimalPoint
#print axioms PriceTheory.lawValue
#print axioms PriceTheory.lawUnique
#print axioms PriceTheory.lawMonopoly
#print axioms PriceTheory.lawBertrand
#print axioms PriceTheory.lawExists
#print axioms PriceTheory.pureLawExists
#print axioms PriceTheory.lawPayoff

-- Pressure.lean
#print axioms PriceTheory.fewerSwitches
#print axioms PriceTheory.gainDeriv
#print axioms PriceTheory.shareBound
#print axioms PriceTheory.gainLip
#print axioms PriceTheory.marginalFormula
#print axioms PriceTheory.centeredDrop
#print axioms PriceTheory.strictIntegral
#print axioms PriceTheory.marginalFalls
#print axioms PriceTheory.marginalAffine
#print axioms PriceTheory.stability

-- Welfare.lean
#print axioms PriceTheory.directIdentity
#print axioms PriceTheory.valInt
#print axioms PriceTheory.symmetricBenefit
#print axioms PriceTheory.gapPositive
#print axioms PriceTheory.directRises
#print axioms PriceTheory.directMarginal
#print axioms PriceTheory.allocation
#print axioms PriceTheory.response
#print axioms PriceTheory.decomposition
#print axioms PriceTheory.surplusDecomposition
#print axioms PriceTheory.dispersionAccounting

-- Consequences.lean
#print axioms PriceTheory.densityShape
#print axioms PriceTheory.noGapAtom
#print axioms PriceTheory.pressureFromDensity
#print axioms PriceTheory.stabilityFromDensity
#print axioms PriceTheory.monopolyLaw
#print axioms PriceTheory.bertrandLaw
#print axioms PriceTheory.lowerFalls
#print axioms PriceTheory.cdfOrder
#print axioms PriceTheory.reversionBound
#print axioms PriceTheory.endpointsMatch
#print axioms PriceTheory.criticalRoot
#print axioms PriceTheory.uniqueWidth
#print axioms PriceTheory.widthRises

#print axioms PriceTheory.marginalWelfare
#print axioms PriceTheory.welfareRises
