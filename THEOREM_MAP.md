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
| Proposition 1, Section 2 and Appendix A | [Laws](Laws.lean): `lawExists`, `lawUnique`, `lawPayoff`, `lawMonopoly`, `lawBertrand`; [Consequences](Consequences.lean): `monopolyLaw`, `bertrandLaw` | Symmetric equilibrium, cumulative probabilities, absence of atoms in the interior case, profit, boundary choices |
| Proposition 2(i), Section 5.1 and Appendix B.2 | [Pressure](Pressure.lean): `fewerSwitches`; [Consequences](Consequences.lean): `noGapAtom` | A fixed cut attracts weakly fewer additional shoppers as dispersion rises |
| Proposition 2(ii), same sections | [Pressure](Pressure.lean): `marginalFormula`, `centeredDrop`, `marginalFalls`; [Consequences](Consequences.lean): `densityShape`, `pressureFromDensity` | For positive shopper share, the marginal current-profit gain from a cut strictly decreases |
| Corollary 1, Section 5.3 and Appendix B.3 | [Pressure](Pressure.lean): `marginalAffine`, `stability`; [Consequences](Consequences.lean): `stabilityFromDensity` | At a fixed mean below one half and fixed shape, any second stationary scale at a higher shopper share is larger |
| Proposition 3, Section 6.1 and Appendix B.4 | [Welfare](Welfare.lean): `directIdentity`, `symmetricBenefit`, `gapPositive`, `directRises`; [Consequences](Consequences.lean): `marginalWelfare`, `welfareRises` | The direct marginal welfare value of information strictly increases with the common scale |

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
form of the game. `lawPayoff` integrates the last condition. No absence of atoms,
connectedness of support or quantile optimality is assumed in `Nash`.

For 0 < b < 1, define r = (1 - sqrt(2b/(1+b)))/2. The candidate is zero below r,
one above 1/2, and on that interval it is

    F(p) = 1 - (1-b)/(8b) [1/(p(1-p)) - 4].

`lower`, `endpoints`, `rising` and `indiff` prove the support bounds, endpoint
values, strict increase and indifference. `equilibriumExists` checks deviations.
`lawExists` constructs the corresponding Stieltjes probability measure using the
continuous extended CDF. `lawUnique` gives F and L at **every** feasible price,
and per-firm profit (1-b)/8. Support and atomlessness are expressed by the CDF
properties, rather than by a separate theorem about topological support.

The key uniqueness step is `nearRank`: among best replies up to x one can
approach the full cumulative mass through x. `noJump` uses deviations from below
to rule out a profitable atom. This bounds the equilibrium value and pins down
the CDF. The alternative rank-based formulation `Eqm` in Equilibrium.lean is
not a hypothesis of `lawUnique`. At b = 0 and b = 1 the corresponding laws are
point masses at 1/2 and 0. The interior formula is not evaluated at b = 0.
No uniqueness claim is made for arbitrary asymmetric strategy profiles.

## 2. Switching and the marginal gain from a cut

Use the common-shape representation from Appendix B.1: price = m + sZ,
with two independent draws. Unit variance is the paper's normalisation;
the arguments work without it, since they compare scales of the **same** law.
With unit variance the scale is the standard deviation. A positive h is a cut.
`feasible` requires prices at each scale to be in [0,1] almost surely.
For a two-sided economic derivative the manuscript requires interior support.
Lean differentiates the algebraic payoff extension around zero, which agrees
with the feasible-shift payoff there. It does not differentiate a clipped price.

**Part (i).** Apart from ties, a new win requires 0 < s(Z1-Z2) < h. The common location cancels.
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

Let F denote the shock CDF, not the price CDF. A rival's price is at most
m + sz - h exactly when its shock is at most z - h/s. Integrating out the
independent rival gives the following expected current profit, the starting
economic equation for the Lean proof:

    U_s(h) = E[rev(m+sZ-h) ((1-b)/2 + b(1-F(Z-h/s)))].

`gainDeriv` uses Lebesgue differentiation. `gainLip` and `marginalFormula`
justify differentiation inside the integral. Writing D_s(z) for the resulting
integrand and q(r) = (1-b)/2 + b(1-r), the formal proof uses the identity

    D_t(z) - D_s(z) - 2(t-s)q(F(0))z
      = -b(t-s)[2z(F(z)-F(0)) + g(z)(m(1-m)/(st) + z²)].

For t > s > 0, 0 < m < 1 and b > 0 this is negative almost surely.
The subtracted term has mean zero. This proves the same strict comparison
as the paper without taking a second derivative or assuming its sign.
This is an alternative proof, not a verification of every intermediate
exchangeability calculation in the printed derivation.

## 3. Mean-price stability

`stabilityFromDensity` compares 0 ≤ b < c ≤ 1 at fixed m in (0,1/2).
Starting from a zero derivative in h, the derivative at that same scale is
strictly positive when the shopper share rises. Any feasible zero derivative
at the new share requires t > s. This is a conditional comparison: it does not
assert that a stationary scale exists for every share, or that stationarity
implies equilibrium or global optimality.

## 4. Direct welfare

`jointWelfare` uses the two second moments under the product law:
the equal-weight average of the squared prices and the squared minimum.
`marginalWelfare` proves that holding that law fixed, differentiating with
respect to b gives the expectation of |x-y|(x+y)/4. This is G(J)/2, not
the total derivative when firms also change prices.

Proposition 3 requires a common **atomless** law symmetric about a positive
mean, not a bounded density. `symmetricBenefit` reflects both shocks at once
and uses invariance of the product law to obtain

    direct marginal welfare = (m s/2) E|Z1-Z2|.

`gapPositive` uses independence and the null diagonal to give strict
positivity. `welfareRises` compares the derivatives at two feasible scales.
The proof does not apply that independence assumption to the learned prices.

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
