import Support
import MinimumMoments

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
#print axioms PriceTheory.candidateNoDeviation
#print axioms PriceTheory.pureEq
#print axioms PriceTheory.monopolyExists
#print axioms PriceTheory.bertrandExists

-- Laws.lean
#print axioms PriceTheory.Nash.base
#print axioms PriceTheory.lawMonopoly
#print axioms PriceTheory.lawExists
#print axioms PriceTheory.pureLawExists
#print axioms PriceTheory.lawPayoff

-- Support.lean
#print axioms PriceTheory.priceInterior
#print axioms PriceTheory.atomlessByUndercutting
#print axioms PriceTheory.cdfContinuous
#print axioms PriceTheory.continuousPayoff
#print axioms PriceTheory.indifferentSupport
#print axioms PriceTheory.supportCompact
#print axioms PriceTheory.topRank
#print axioms PriceTheory.bottomRank
#print axioms PriceTheory.supportCeiling
#print axioms PriceTheory.noSupportGaps
#print axioms PriceTheory.upperEndpoint
#print axioms PriceTheory.supportCharacterisation
#print axioms PriceTheory.uniqueBySupport
#print axioms PriceTheory.bertrandBySupport

-- Pressure.lean
#print axioms PriceTheory.fewerSwitches
#print axioms PriceTheory.gainDeriv
#print axioms PriceTheory.shareBound
#print axioms PriceTheory.gainLip
#print axioms PriceTheory.marginalFormula
#print axioms PriceTheory.strictIntegral

-- Welfare.lean
#print axioms PriceTheory.directIdentity
#print axioms PriceTheory.gapPositive
#print axioms PriceTheory.directMarginal
#print axioms PriceTheory.allocation
#print axioms PriceTheory.response
#print axioms PriceTheory.decomposition
#print axioms PriceTheory.surplusDecomposition
#print axioms PriceTheory.dispersionAccounting

-- Consequences.lean
#print axioms PriceTheory.densityShape
#print axioms PriceTheory.noGapAtom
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

-- Exchange.lean
#print axioms PriceTheory.scaledWins
#print axioms PriceTheory.standardisePrice
#print axioms PriceTheory.priceDensityAtDraw
#print axioms PriceTheory.profitInPrices
#print axioms PriceTheory.signIsPriceSign
#print axioms PriceTheory.meanSign
#print axioms PriceTheory.jumpInt
#print axioms PriceTheory.conditionalRank
#print axioms PriceTheory.exchangeStep
#print axioms PriceTheory.exchangeability
#print axioms PriceTheory.squareDensity

-- MarginalCut.lean
#print axioms PriceTheory.shockBound
#print axioms PriceTheory.finiteTerms
#print axioms PriceTheory.kernelInt
#print axioms PriceTheory.profitExpansion
#print axioms PriceTheory.marginalCut
#print axioms PriceTheory.expandGain
#print axioms PriceTheory.expandSlope
#print axioms PriceTheory.scaleDerivative
#print axioms PriceTheory.negativeSlope
#print axioms PriceTheory.locallyFeasible
#print axioms PriceTheory.marginalProfitSlope
#print axioms PriceTheory.pressureByDerivative
#print axioms PriceTheory.stabilityByBracket

-- MinimumMoments.lean
#print axioms PriceTheory.reflectedMinimum
#print axioms PriceTheory.reflectedMoment
#print axioms PriceTheory.shockPairBound
#print axioms PriceTheory.boundedMoments
#print axioms PriceTheory.minimumMoments
#print axioms PriceTheory.shiftSquare
#print axioms PriceTheory.directByMoments
#print axioms PriceTheory.welfareByMoments
