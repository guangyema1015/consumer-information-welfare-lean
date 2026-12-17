import Consequences
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Set Filter Topology MeasureTheory
noncomputable section
namespace PriceTheory
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
variable {g : ℝ → ℝ} {K m b c s t : ℝ}

-- Appendix B.2(i): express the same switching event in standardised prices.
theorem scaledWins (hs : 0 < s) (h : ℝ) :
    wins s h = {z : ℝ × ℝ | 0 < z.1-z.2 ∧ z.1-z.2 < h/s} := by
  ext z
  change 0 < s*z.1-s*z.2 ∧ s*z.1-s*z.2 < h ↔ 0 < z.1-z.2 ∧ z.1-z.2 < h/s
  rw [← mul_sub,mul_pos_iff_of_pos_left hs,lt_div_iff₀ hs,mul_comm s]

-- F in the paper is the rival's price CDF, not the CDF of the shock.
def priceCDF (μ : Measure ℝ) (m s p : ℝ) := through (μ.map (fun z => m+s*z)) p

omit [IsProbabilityMeasure μ] in
theorem standardisePrice (hs : 0 < s) (m p : ℝ) :
    priceCDF μ m s p = through μ ((p-m)/s) := by
  unfold priceCDF through Measure.real
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
  have eq : (fun z => m+s*z) ⁻¹' Iic p = Iic ((p-m)/s) := by
    ext z
    change m+s*z ≤ p ↔ z ≤ (p-m)/s
    rw [le_div_iff₀ hs]
    constructor <;> intro h <;> linarith
  rw [eq]

theorem priceDensityAtDraw (H : DensityLaw μ g K) (hs : 0 < s) (m : ℝ) :
    ∀ᵐ z ∂μ, HasDerivAt (priceCDF μ m s) (g z/s) (m+s*z) := by
  have sh := densityShape H
  have hh : ∀ᵐ z ∂μ, ∀ a : ℝ, HasDerivAt (fun x => ∫ t in a..x, g t) (g z) z :=
    (LocallyIntegrable.ae_hasDerivAt_integral sh.density).filter_mono sh.ac.ae_le
  filter_upwards [hh] with z hz
  have df : HasDerivAt (through μ) (g z) z :=
    ((hz 0).const_add (through μ 0)).congr_of_eventuallyEq (Eventually.of_forall sh.primitive)
  have d := ((hasDerivAt_id' (m+s*z)).sub_const m).div_const s
  have k := df.comp_of_eq (m+s*z) d (by field_simp; ring)
  rw [show priceCDF μ m s = through μ ∘ (fun p => (p-m)/s) from funext (standardisePrice hs m)]
  convert k using 1
  ring

omit [IsProbabilityMeasure μ] in
theorem profitInPrices (hs : 0 < s) (m b h : ℝ) :
    U μ (through μ) m b s h =
    1/2 * ∫ z, ((m+s*z)-h)*(1-(m+s*z)+h)*
      (1+b*(1-2*priceCDF μ m s (m+s*z-h))) ∂μ := by
  unfold U
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [standardisePrice hs,show (m+s*z-h-m)/s = z-h/s by field_simp; ring]
  unfold gain rev share
  ring

-- The sign of the second price minus the first, including zero for ties.
def signGap (x y : ℝ) : ℝ := (1 - (if y ≤ x then 1 else 0)) - (if y < x then 1 else 0)
def signedJump (m s : ℝ) (z : ℝ × ℝ) := (1-2*(m+s*z.1))*signGap z.1 z.2
def rankTerm (μ : Measure ℝ) (m s x : ℝ) := (1-2*(m+s*x))*(1-2*through μ x)

theorem signIsPriceSign (hs : 0 < s) (x y m : ℝ) :
    signGap x y = if m+s*x < m+s*y then 1 else if m+s*y < m+s*x then -1 else 0 := by
  unfold signGap
  simp only [add_lt_add_iff_left,mul_lt_mul_iff_right₀ hs]
  split_ifs <;> linarith

lemma meanSign (H : DensityLaw μ g K) (x : ℝ) :
    (∫ y, signGap x y ∂μ) = 1 - 2 * through μ x := by
  let one : ℝ → ℝ := fun _ => 1
  have i : Integrable one μ := integrable_const _
  have eq : signGap x = fun y => one y - (Iic x).indicator one y - (Iio x).indicator one y := by
    funext y; simp only [signGap,one,indicator,mem_Iio,mem_Iic]
  have io : Integrable ((Iio x).indicator one) μ := i.indicator measurableSet_Iio
  have ic : Integrable ((Iic x).indicator one) μ := i.indicator measurableSet_Iic
  have j : Integrable (fun y => one y - (Iic x).indicator one y) μ := i.sub ic
  rw [eq]
  dsimp only
  rw [integral_sub j io,integral_sub i ic]
  unfold one through
  rw [integral_indicator_const (1:ℝ) measurableSet_Iic,integral_indicator_const (1:ℝ) measurableSet_Iio,
    measureReal_congr (Iio_ae_eq_Iic' ((densityShape H).ac (measure_singleton x)))]
  simp
  ring

lemma jumpInt (ps : feasible μ m s) : Integrable (signedJump m s) (μ.prod μ) := by
  apply Integrable.of_bound (C := 1)
  · apply Measurable.aestronglyMeasurable
    unfold signedJump signGap
    exact (measurable_const.sub (measurable_const.mul
      (measurable_const.add (measurable_const.mul measurable_fst)))).mul
      ((measurable_const.sub (Measurable.ite (measurableSet_le measurable_snd measurable_fst)
        measurable_const measurable_const)).sub
        (Measurable.ite (measurableSet_lt measurable_snd measurable_fst)
        measurable_const measurable_const))
  have h₁ : ∀ᵐ z ∂μ.prod μ, m+s*z.1 ∈ Icc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae ps
  filter_upwards [h₁] with z h
  rw [Real.norm_eq_abs,abs_le]
  unfold signedJump signGap
  split_ifs <;> constructor <;> linarith [h.1,h.2]

theorem conditionalRank (H : DensityLaw μ g K) (ps : feasible μ m s) :
    Integrable (rankTerm μ m s) μ ∧
    (∫ x, rankTerm μ m s x ∂μ) = ∫ z, signedJump m s z ∂μ.prod μ := by
  have i := jumpInt ps
  have e : (fun x => ∫ y, signedJump m s (x,y) ∂μ) = rankTerm μ m s := by
    funext x
    simp only [signedJump,rankTerm]
    rw [integral_const_mul,meanSign H]
  rw [integral_prod _ i,e,← e]
  exact ⟨i.integral_prod_left,rfl⟩

theorem exchangeStep (ps : feasible μ m s) :
    (∫ z, signedJump m s z ∂μ.prod μ) =
      ∫ z, ((m+s*z.2)-(m+s*z.1))*signGap z.1 z.2 ∂μ.prod μ := by
  have a := jumpInt ps
  have f : (fun z : ℝ × ℝ => (signedJump m s z + signedJump m s z.swap)/2) =
      fun z => ((m+s*z.2)-(m+s*z.1))*signGap z.1 z.2 := by
    funext z
    rcases z with ⟨x,y⟩
    simp only [signedJump,Prod.swap,signGap]
    rcases lt_trichotomy x y with h|h|h
    · simp only [if_neg (not_le.mpr h),if_neg (not_lt.mpr h.le),if_pos h.le,if_pos h]; ring
    · simp [h]
    · simp only [if_neg (not_le.mpr h),if_neg (not_lt.mpr h.le),if_pos h.le,if_pos h]; ring
  have i : Integrable (fun z => signedJump m s z.swap) (μ.prod μ) := a.swap
  rw [← f,integral_div,integral_add a i,integral_prod_swap,add_self_div_two]

theorem exchangeability (H : DensityLaw μ g K) (ps : feasible μ m s) :
    (∫ x, rankTerm μ m s x ∂μ) = s * ∫ z, gap z ∂μ.prod μ := by
  rw [(conditionalRank H ps).2,exchangeStep ps,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold signGap gap
  rcases lt_trichotomy z.1 z.2 with a|a|a
  · rw [if_neg (not_le.mpr a),if_neg (not_lt.mpr a.le),abs_of_neg (sub_neg.mpr a)]
    ring
  · simp [a]
  · rw [if_pos a.le,if_pos a,abs_of_pos (sub_pos.mpr a)]
    ring

-- Change of measure: integrating g against its own distribution produces g squared.
theorem squareDensity (H : DensityLaw μ g K) (φ : ℝ → ℝ) :
    (∫ x, φ x * g x ∂μ) = ∫ x, φ x * g x ^ 2 := by
  have eq : μ = volume.withDensity (fun x => ENNReal.ofReal (g x)) := by
    ext A h
    rw [withDensity_apply _ h,← ENNReal.ofReal_toReal (measure_ne_top μ A)]
    change ENNReal.ofReal (μ.real A) = _
    rw [H.represents A h,ofReal_integral_eq_lintegral_ofReal H.integrable.integrableOn
      (Eventually.of_forall fun x => (H.bounds x).1)]
  rw [eq,integral_withDensity_eq_integral_toReal_smul H.meas.ennreal_ofReal
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (H.bounds x).1,smul_eq_mul]
  ring

end PriceTheory
