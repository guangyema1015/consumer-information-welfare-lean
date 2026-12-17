# Paper-to-proof map

**Consumer Information and Welfare under Algorithmic Pricing**

Manuscript version: 17 December 2026

This guide is for checking the correspondence between the economics and the
formal statements. All declaration names below belong to `PriceTheory`.
Greek letters in the manuscript correspond to real-valued variables in Lean:
`b,c` are shopper shares, `m` is the mean price, `s,t` are positive scales,
`h` is the amount subtracted from one firm's prices. Here `μ` denotes a
probability measure, **not** the mean. All expectations use real integrals.

| Manuscript | Main declarations to inspect | Conclusion |
|---|---|---|
| Proposition 1, Section 2 and Appendix A | [Laws](Laws.lean): `lawExists`, `lawPayoff`, `lawMonopoly`; [Support](Support.lean): `supportCharacterisation`, `uniqueBySupport`, `bertrandBySupport`; [Consequences](Consequences.lean): `monopolyLaw`, `bertrandLaw` | Symmetric equilibrium, atomless interval support for interior shares, profit and both boundary choices |
| Proposition 2(i), Section 5.1 and Appendix B.2 | [Exchange](Exchange.lean): `scaledWins`; [Pressure](Pressure.lean): `fewerSwitches`; [Consequences](Consequences.lean): `noGapAtom` | A fixed cut attracts weakly fewer additional shoppers as dispersion rises |
| Proposition 2(ii), same sections | [Pressure](Pressure.lean): `marginalFormula`; [Exchange](Exchange.lean): `exchangeability`, `squareDensity`; [MarginalCut](MarginalCut.lean): `marginalCut`, `marginalProfitSlope`, `pressureByDerivative` | With a positive shopper share and interior support, the marginal current-profit gain has a strictly negative scale derivative |
| Corollary 1, Section 5.3 and Appendix B.3 | [MarginalCut](MarginalCut.lean): `stabilityByBracket` | At a fixed mean below one half and fixed shape, any second stationary scale at a higher shopper share is larger |
| Proposition 3, Section 6.1 and Appendix B.4 | [MinimumMoments](MinimumMoments.lean): `reflectedMinimum`, `minimumMoments`, `directByMoments`, `welfareByMoments` | The direct marginal welfare value of information strictly increases with the common scale |

## 1. Symmetric equilibrium

The model has two identical firms, feasible prices in [0,1], linear demand,
zero cost, equal assignment of non-shoppers, cheaper-firm allocation of shoppers,
and half of ties for each firm. In [Equilibrium](Equilibrium.lean), `rev p = p(1-p)`.
For a rival price law, L(p) is the probability of a price strictly below p
and F(p) the probability of a price at or below p. The expected profit at p is

    p(1-p) [(1-b)/2 + b(1 - (L(p)+F(p))/2)].

This is `returnAt`. The firm receives half the shoppers in a tie.
`Nash b μ v`, used with `IsProbabilityMeasure μ`, means that prices are feasible
almost surely, every feasible pure deviation earns at most v, and almost every
price drawn from the common law earns v. This is the symmetric mixed best-response
form of the game. `lawPayoff` integrates the last condition.
The proof does not assume atomlessness, connected support or an optimal price
at every quantile.

**Necessity (Appendix A).** For 0 < b < 1, the argument in
[Support.lean](Support.lean) proceeds as follows.

1. Charging 1/2 guarantees at least (1-b)/8. A positive value and the
   bound by per-consumer revenue exclude both endpoints, including as
   limit points (`lowerValue`, `priceInterior`).
2. Undercutting rules out atoms: at a positive atom, approaching from
   below would bring a discrete gain in shoppers (`noJump`,
   `atomlessByUndercutting`). Continuity of the resulting CDF extends
   indifference from almost every price to the whole support
   (`cdfContinuous`, `indifferentSupport`).
3. The revenue comparison with 1/2 excludes higher prices
   (`supportCeiling`). If the support had a gap, a firm at the left
   endpoint could increase its price into the gap without changing its
   sales probability (`noSupportGaps`).
4. At the upper endpoint F = 1. The option to charge 1/2 to non-shoppers
   forces that endpoint to equal 1/2 and the value to equal (1-b)/8
   (`topRank`, `upperEndpoint`). At the lower endpoint F = 0.
   Equating its revenue with that value identifies r = (1 - sqrt(2b/(1+b)))/2
   (`bottomRank`, `lower`, `supportCharacterisation`).
5. `uniqueBySupport` pins down the CDF at every real price. It is zero
   below r, one above 1/2, and on the support it is

       F(p) = 1 - (1-b)/(8b) [1/(p(1-p)) - 4].

**Sufficiency.** `endpoints`, `rising` and `indiff` verify the candidate
CDF. `candidateNoDeviation` checks deviations on and off the support.
`lawExists` constructs its Stieltjes probability measure and verifies
the mixed best-response conditions.

**Boundary cases.** For b = 0, maximising per-consumer revenue gives a point
mass at 1/2. For b = 1, positive equilibrium profit would imply atomlessness
and zero profit at the top of the support, a contradiction. With zero profit,
every positive deviation must attract no shoppers, so the price is zero
almost surely. The interior formula is not evaluated at b = 0. No uniqueness
claim is made for arbitrary asymmetric strategy profiles.

## 2. Switching and the marginal gain from a cut

Use the common-shape representation from Appendix B.1: price = m + sZ,
with two independent draws. Unit variance is the paper's normalisation;
the switching and profit comparisons only require the shape to be fixed.
With unit variance the scale is the standard deviation. A positive h is a cut.
`feasible` requires prices at each scale to be in [0,1] almost surely.
For a two-sided economic derivative the manuscript requires interior support.
Lean differentiates the algebraic payoff extension around zero, which agrees
with the feasible-shift payoff there. It does not differentiate a clipped price.

**Part (i).** Apart from ties, a new win requires 0 < s(Z1-Z2) < h. The common location cancels.
`scaledWins` rewrites this event as 0 < Z1-Z2 < h/s.
`noGapAtom` proves that both boundary events have probability zero for
independent draws from a bounded-density law. `fewerSwitches` proves the
nested-event comparison multiplied by b. This inclusion itself does not need
independence, symmetry, or a strictly positive density everywhere.

**Part (ii).** `DensityLaw` specifies a centred, integrable shock with a
measurable, integrable density g in [0,K] representing the probability of
each measurable set by integration. A bounded density can be represented
pointwise this way by choosing its values on null sets. `densityShape`
derives the technical hypotheses of `Shape`, including absolute continuity,
the Lipschitz bound for the CDF and g(Z)>0 almost surely under its own law.
It does not require a continuously differentiable density.

### Appendix B.2(ii): from a price shift to the dispersion derivative

Use F for the price CDF, H for the shock CDF, g for the shock density,
and X = m + sZ for the first firm's price. The last argument of `U`
is the unilateral price reduction h; the rival does not shift. The two
derivatives below are taken with respect to **different variables**.

1. **Expected profit.** `standardisePrice` proves F(p) = H((p-m)/s)
   for the price law obtained from the shock law. `profitInPrices`
   expresses the conditional expected payoff in the manuscript's units:

       U_s(h) = (1/2) E[(X-h)(1-X+h) (1+b(1-2F(X-h)))].

2. **Differentiate in h at zero.** `priceDensityAtDraw` proves that
   f(X) = g(Z)/s almost surely. `gainDeriv` uses Lebesgue differentiation,
   and `gainLip` and `marginalFormula` justify differentiation inside
   the integral. `profitExpansion` gives the first displayed derivative:

       U_s'(0) = -(1-2m)/2 - (b/2) E[(1-2X)(1-2F(X))]
                 + b E[X(1-X) f(X)].

3. **Exchangeability.** For an independent rival price Y, `signIsPriceSign`
   describes the sign of Y-X including a zero for a tie. `meanSign` and
   `conditionalRank` integrate this sign conditionally on the first draw.
   `exchangeStep` averages over the two orders of the firms, and
   `exchangeability` takes out the common positive scale:

       E[(1-2X)(1-2F(X))] = E[(1-2X) sign(Y-X)]
                           = E[(Y-X) sign(Y-X)]
                           = s E|Z1-Z2|.

4. **Equation marginal-cut.** In the density term one g comes from the
   derivative and one from the probability measure. `squareDensity`
   checks this change of measure. Write D = E|Z1-Z2|. `marginalCut` proves

       U_s'(0) = -(1-2m)/2 + b B(s),
       B(s) = ∫ [m(1-m)/s + (1-2m)z - s z²] g(z)² dz - s D/2.

5. **Differentiate in s, holding m and g fixed.** `finiteTerms` establishes
   integrability. `expandGain` and `expandSlope` collect the three constant
   moments of g². Differentiating their coefficients in `scaleDerivative`
   gives exactly the derivative in the paper:

       d U_s'(0)/ds = -b [∫ (m(1-m)/s² + z²) g(z)² dz + D/2] < 0.

   `insidePrices` states that the support has a positive margin to the
   boundaries, the interior-support condition in the paper.
   `locallyFeasible` shows the formula remains valid near the given scale.
   `marginalProfitSlope` proves the derivative **of the marginal payoff**
   and the strict sign, not just a derivative of the right-hand expression.
   The integral is nonnegative and D is positive by independence and
   atomlessness. `pressureByDerivative` applies the mean value theorem to
   the formula between any two feasible positive scales.

## 3. Mean-price stability

In Appendix B.3, `stabilityByBracket` fixes m in (0,1/2) and compares
0 ≤ b < c ≤ 1. A zero initial marginal gain forces B(s) > 0 in the
equation above. Increasing the shopper share therefore raises the gain
at the original scale. The negative scale derivative then implies that
any new stationary scale must exceed s. This is a conditional result, not
a claim of existence or global optimality.

## 4. Direct welfare

Appendix B.4 assumes independent draws from the same continuous law
symmetric about a positive mean. The proof uses an atomless symmetric
shock law with mean zero and second moment one; it needs no density.

- `reflectedMinimum` equates the laws of the minimum shock and the
  negative of the maximum shock. `reflectedMoment` transfers expectations.
- `minimumMoments` uses max - min = |Z1-Z2| and the equality of the sums
  of squares before and after sorting. Thus E[min] = -D/2 and E[min²] = 1.
- `shiftSquare` expands the second moment of a shifted price.
  `directByMoments` substitutes the two moments into the paper's
  fixed-distribution derivative (M_N - M_S)/2. It obtains

      direct marginal welfare = (m s/2) E|Z1-Z2|.

- `gapPositive` proves D > 0. `welfareByMoments` gives strict increase
  with s at fixed m and shape. This is the direct derivative in the
  shopper share, not the total derivative when firms change prices.

## Related checks and boundaries

- `lowerFalls` and `cdfOrder`: the lower support endpoint decreases and the
  equilibrium CDF weakly increases between interior shopper shares.
- `reversionBound`: the scalar Nash-reversion incentive bound is equivalent
  to a discount factor of at least 1/2 for b > 0. This is not a formalisation
  of the full repeated game or of subgame perfection.
- `endpointsMatch`, `criticalRoot`, `uniqueWidth`, `widthRises`: the uniform
  example's endpoint-profit condition, unique positive half-width and its
  monotonicity. No proof of optimality against every finite shift is claimed.
- `allocation`, `response`, `decomposition`, `surplusDecomposition` and
  `dispersionAccounting` verify algebraic identities in supplied moments.
  They do not certify estimated moments, ratios or numerical examples.

No claim is made about numerical quadrature, maximisers, simulations, learning
convergence, figures, empirical estimates, citations or the full manuscript.
Lean checks the stated mathematics, not the author's choice of model or
whether the formal and informal statements have the same interpretation.

## Manuscript reference

This map follows the 17 December 2026 draft. The proposition names and
economic conditions above identify the intended results if a later revision
changes the numbering. Changes to the assumptions or conclusions require a
new comparison with the Lean statements.
