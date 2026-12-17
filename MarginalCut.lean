import Exchange
import Mathlib.Analysis.Calculus.Deriv.Inv

open Set Filter Topology MeasureTheory
noncomputable section
namespace PriceTheory
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
variable {g : ℝ → ℝ} {K m b c s t : ℝ}

-- Appendix B.2(ii), equation marginal-cut. Expectations below are over Z, not prices.
def bracket (μ : Measure ℝ) (g : ℝ → ℝ) (m s : ℝ) :=
  (∫ z, (m*(1-m)/s + (1-2*m)*z - s*z^2)*g z^2) - s/2 * ∫ z, gap z ∂μ.prod μ

def paperGain (μ : Measure ℝ) (g : ℝ → ℝ) (m b s : ℝ) :=
  -(1-2*m)/2 + b * bracket μ g m s

def paperSlope (μ : Measure ℝ) (g : ℝ → ℝ) (m b s : ℝ) :=
  -b*((∫ z, (m*(1-m)/s^2 + z^2) * g z^2) + (1/2)*∫ z, gap z ∂μ.prod μ)

omit [IsProbabilityMeasure μ] in
lemma shockBound (hm : m ∈ Icc (0:ℝ) 1) (hs : 0 < s) (ps : feasible μ m s) :
    ∀ᵐ z ∂μ, |z| ≤ 1/s := by
  filter_upwards [ps] with z hz
  rw [abs_le,← neg_div,div_le_iff₀ hs,le_div_iff₀ hs]
  constructor <;> linarith [hm.1,hm.2,hz.1,hz.2]

structure FiniteTerms (μ : Measure ℝ) (g : ℝ → ℝ) : Prop where
  zero : Integrable g μ
  one : Integrable (fun z => z*g z) μ
  two : Integrable (fun z => z^2*g z) μ

lemma finiteTerms (H : DensityLaw μ g K) (hm : m ∈ Icc (0:ℝ) 1)
    (hs : 0 < s) (ps : feasible μ m s) : FiniteTerms μ g := by
  have mg := H.meas
  have bg : ∀ z, |g z| ≤ K := fun z => by
    rw [abs_of_nonneg (H.bounds z).1]; exact (H.bounds z).2
  have kp := (H.bounds 0).1.trans (H.bounds 0).2
  have q := shockBound hm hs ps
  constructor
  · exact Integrable.of_bound mg.aestronglyMeasurable K
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact bg z)
  · apply Integrable.of_bound (C := (1/s)*K)
    · apply Measurable.aestronglyMeasurable; fun_prop
    filter_upwards [q] with z hz
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul hz (bg z) (abs_nonneg _) (by positivity)
  · refine Integrable.of_bound ?_ ((1/s)^2*K) ?_
    · apply Measurable.aestronglyMeasurable; fun_prop
    filter_upwards [q] with z hz
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hz _) (bg z) (abs_nonneg _) (by positivity)

omit [IsProbabilityMeasure μ] in
lemma kernelInt (T : FiniteTerms μ g) (m s : ℝ) :
    Integrable (fun z => (m*(1-m)/s+(1-2*m)*z-s*z^2)*g z) μ := by
  have e : (fun z => (m*(1-m)/s+(1-2*m)*z-s*z^2)*g z) =
      fun z => m*(1-m)/s*g z+(1-2*m)*(z*g z)-s*(z^2*g z) := by funext z; ring
  rw [e]
  exact ((T.zero.const_mul _).add (T.one.const_mul _)).sub (T.two.const_mul _)

theorem profitExpansion (H : DensityLaw μ g K) (hm : m ∈ Ioo (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hs : 0 < s) (ps : feasible μ m s) :
    deriv (U μ (through μ) m b s) 0 =
      -(1-2*m)/2 - b/2*(∫ x, rankTerm μ m s x ∂μ)
        + b*(∫ x, rev (m+s*x)*(g x/s) ∂μ) := by
  have T := finiteTerms H (Ioo_subset_Icc_self hm) hs ps
  have a : Integrable (fun x => (m-1/2)+s*x) μ :=
    (integrable_const _).add (H.first.const_mul _)
  have r : Integrable (fun x => b/2*rankTerm μ m s x) μ :=
    (conditionalRank H ps).1.const_mul _
  have expand : (fun x => rev (m+s*x)*(g x/s)) =
      fun x => (m*(1-m)/s+(1-2*m)*x-s*x^2)*g x := by
    funext x; unfold rev; field_simp; ring
  have k : Integrable (fun x => b*(rev (m+s*x)*(g x/s))) μ := by
    apply Integrable.const_mul
    rw [expand]; exact kernelInt T m s
  have eq : D (through μ) g m b s =
      fun x => (m-1/2+s*x - b/2*rankTerm μ m s x) + b*(rev (m+s*x)*(g x/s)) := by
    funext x; unfold D share rankTerm; ring
  have sub : Integrable (fun x => (m-1/2+s*x - b/2*rankTerm μ m s x)) μ := a.sub r
  rw [(marginalFormula (densityShape H) hb hs ps).2.deriv,eq]
  dsimp only
  rw [integral_add sub k,integral_sub a r,integral_const_mul,integral_const_mul,
    integral_add (integrable_const _) (H.first.const_mul s),integral_const_mul,H.centered]
  simp
  ring

theorem marginalCut (H : DensityLaw μ g K) (hm : m ∈ Ioo (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hs : 0 < s) (ps : feasible μ m s) :
    deriv (U μ (through μ) m b s) 0 = paperGain μ g m b s := by
  have expand : (fun x => rev (m+s*x)*(g x/s)) =
      fun x => (m*(1-m)/s+(1-2*m)*x-s*x^2)*g x := by
    funext x; unfold rev; field_simp; ring
  rw [profitExpansion H hm hb hs ps,exchangeability H ps,expand]
  unfold paperGain bracket
  rw [squareDensity H (fun x => m*(1-m)/s+(1-2*m)*x-s*x^2)]
  ring

lemma expandGain (H : DensityLaw μ g K) (T : FiniteTerms μ g) (m b s : ℝ) :
    paperGain μ g m b s = -(1-2*m)/2 + b * (
      m*(1-m)/s*(∫ z, g z ∂μ) + (1-2*m)*(∫ z, z*g z ∂μ)
      - s*(∫ z, z^2*g z ∂μ) - s/2*(∫ z, gap z ∂μ.prod μ)) := by
  have a : Integrable (fun z => m*(1-m)/s*g z) μ := T.zero.const_mul _
  have d : Integrable (fun z => (1-2*m)*(z*g z)) μ := T.one.const_mul _
  have e : Integrable (fun z => s*(z^2*g z)) μ := T.two.const_mul _
  have ad : Integrable (fun z => m*(1-m)/s*g z+(1-2*m)*(z*g z)) μ := a.add d
  have f : (fun z => (m*(1-m)/s+(1-2*m)*z-s*z^2)*g z) =
      fun z => m*(1-m)/s*g z+(1-2*m)*(z*g z)-s*(z^2*g z) := by funext z; ring
  unfold paperGain bracket
  rw [← squareDensity H (fun z => m*(1-m)/s+(1-2*m)*z-s*z^2),f]
  rw [integral_sub ad e,integral_add a d,integral_const_mul,integral_const_mul,integral_const_mul]

lemma expandSlope (H : DensityLaw μ g K) (T : FiniteTerms μ g) (m b s : ℝ) :
    paperSlope μ g m b s = -b*(m*(1-m)/s^2*(∫ z, g z ∂μ) +
      (∫ z, z^2*g z ∂μ) + (1/2)*(∫ z, gap z ∂μ.prod μ)) := by
  have a : Integrable (fun z => m*(1-m)/s^2*g z) μ := T.zero.const_mul _
  have f : (fun z => (m*(1-m)/s^2 + z^2)*g z) =
      fun z => m*(1-m)/s^2*g z+z^2*g z := by funext z; ring
  unfold paperSlope
  rw [← squareDensity H (fun z => m*(1-m)/s^2+z^2),f]
  rw [integral_add a T.two,integral_const_mul]

-- Only the coefficients of the three finite density moments depend on the scale.
theorem scaleDerivative (H : DensityLaw μ g K) (T : FiniteTerms μ g)
    (m b : ℝ) (hs : 0 < s) :
    HasDerivAt (paperGain μ g m b) (paperSlope μ g m b s) s := by
  rw [show paperGain μ g m b = _ from funext (expandGain H T m b),expandSlope H T]
  have x := hasDerivAt_id' s
  have r := (hasDerivAt_const s (m*(1-m))).div x hs.ne'
  have a := (r.mul_const (∫ z, g z ∂μ)).add_const ((1-2*m)*(∫ z, z*g z ∂μ))
  have d := (a.sub (x.mul_const (∫ z, z^2*g z ∂μ))).sub
    ((x.div_const 2).mul_const (∫ z, gap z ∂μ.prod μ))
  convert (d.const_mul b).const_add (-(1-2*m)/2) using 1
  ring

theorem negativeSlope (H : DensityLaw μ g K) (hm : m ∈ Ioo (0:ℝ) 1)
    (hb : 0 < b) (hs : 0 < s) (ps : feasible μ m s) :
    paperSlope μ g m b s < 0 := by
  letI : NoAtoms μ := ⟨fun x => (densityShape H).ac (measure_singleton x)⟩
  have p := gapPositive ps hs
  have h : 0 ≤ ∫ z, (m*(1-m)/s^2 + z^2) * g z^2 := by
    have := revPos hm
    unfold rev at this
    exact integral_nonneg fun z => mul_nonneg
      (add_nonneg (div_nonneg this.le (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hb) (by linarith)

-- The paper restricts the price support to the interior for two-sided shifts.
def insidePrices (μ : Measure ℝ) (m s : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᵐ z ∂μ, m+s*z ∈ Icc ε (1-ε)

omit [IsProbabilityMeasure μ] in
lemma locallyFeasible (hm : m ∈ Icc (0:ℝ) 1) (hs : 0 < s)
    (inter : insidePrices μ m s) : ∀ᶠ t in 𝓝 s, feasible μ m t := by
  obtain ⟨ε,he,hp⟩ := inter
  have ps : feasible μ m s := hp.mono fun z hz => ⟨he.le.trans hz.1,by linarith [hz.2]⟩
  filter_upwards [Metric.ball_mem_nhds s (mul_pos he hs)] with t ht
  have ht' : |t-s| < ε*s := by simpa [Real.dist_eq] using ht
  filter_upwards [hp,shockBound hm hs ps] with z hz h
  have k : |(t-s)*z| ≤ ε := by
    rw [abs_mul]
    exact (mul_le_mul ht'.le h (abs_nonneg _) (mul_pos he hs).le).trans
      (by field_simp; exact le_rfl)
  rw [abs_le] at k
  constructor <;> linarith [hz.1,hz.2,k.1,k.2]

-- This is the derivative of the marginal profit itself, not just of a proxy.
theorem marginalProfitSlope (H : DensityLaw μ g K) (hm : m ∈ Ioo (0:ℝ) 1)
    (hb : b ∈ Ioc (0:ℝ) 1) (hs : 0 < s) (inter : insidePrices μ m s) :
    HasDerivAt (fun r => deriv (U μ (through μ) m b r) 0) (paperSlope μ g m b s) s ∧
    paperSlope μ g m b s < 0 := by
  have near := locallyFeasible (Ioo_subset_Icc_self hm) hs inter
  have ps := near.self_of_nhds
  have T := finiteTerms H (Ioo_subset_Icc_self hm) hs ps
  refine ⟨(scaleDerivative H T m b hs).congr_of_eventuallyEq ?_,negativeSlope H hm hb.1 hs ps⟩
  filter_upwards [near,Ioi_mem_nhds hs] with r pr hr
  exact marginalCut H hm (Ioc_subset_Icc_self hb) hr pr

theorem pressureByDerivative (H : DensityLaw μ g K) (hb : b ∈ Ioc (0:ℝ) 1)
    (hm : m ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (ht : s < t)
    (ps : feasible μ m s) (pt : feasible μ m t) :
    deriv (U μ (through μ) m b t) 0 < deriv (U μ (through μ) m b s) 0 := by
  have T := finiteTerms H (Ioo_subset_Icc_self hm) hs ps
  have d : ∀ x ∈ Icc s t, HasDerivAt (paperGain μ g m b) (paperSlope μ g m b x) x :=
    fun x hx => scaleDerivative H T m b (hs.trans_le hx.1)
  have neg : ∀ x ∈ interior (Icc s t), deriv (paperGain μ g m b) x < 0 := by
    intro x hx
    have i := interior_subset hx
    rw [(d x i).deriv]
    have px : feasible μ m x := by
      filter_upwards [ps,pt] with z p q
      rcases le_total 0 z with pos|neg
      · constructor <;> nlinarith [p.1,q.2,i.1,i.2]
      · constructor <;> nlinarith [p.2,q.1,i.1,i.2]
    exact negativeSlope H hm hb.1 (hs.trans_le i.1) px
  have anti := strictAntiOn_of_deriv_neg (convex_Icc s t)
    (fun x hx => (d x hx).continuousAt.continuousWithinAt) neg
  rw [marginalCut H hm (Ioc_subset_Icc_self hb) (hs.trans ht) pt,
    marginalCut H hm (Ioc_subset_Icc_self hb) hs ps]
  exact anti (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht

-- Appendix B.3: stationarity forces the square bracket in marginal-cut to be positive.
theorem stabilityByBracket (H : DensityLaw μ g K) (hm : m ∈ Ioo (0:ℝ) (1/2))
    (hb : b ∈ Icc (0:ℝ) 1) (bc : b < c) (hc : c ≤ 1)
    (hs : 0 < s) (ht : 0 < t) (ps : feasible μ m s) (pt : feasible μ m t)
    (old : deriv (U μ (through μ) m b s) 0 = 0) :
    0 < bracket μ g m s ∧ 0 < deriv (U μ (through μ) m c s) 0 ∧
      (deriv (U μ (through μ) m c t) 0 = 0 → s < t) := by
  have p : m ∈ Ioo (0:ℝ) 1 := ⟨hm.1,by linarith [hm.2]⟩
  rw [marginalCut H p hb hs ps,paperGain] at old
  have pos : 0 < bracket μ g m s := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hb.1 h,hm.2]
  have cp := hb.1.trans_lt bc
  have gainPos : 0 < deriv (U μ (through μ) m c s) 0 := by
    rw [marginalCut H p ⟨cp.le,hc⟩ hs ps,paperGain]
    nlinarith
  refine ⟨pos,gainPos,fun new => ?_⟩
  rcases lt_trichotomy s t with h|h|h
  · exact h
  · rw [h] at gainPos; linarith
  · linarith [pressureByDerivative H ⟨cp,hc⟩ p ht h pt ps]

end PriceTheory
