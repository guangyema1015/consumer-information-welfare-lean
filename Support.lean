import Laws
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Set Filter Topology MeasureTheory
noncomputable section
namespace PriceTheory
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {b v : ℝ}

-- Appendix A. Positive value rules out both endpoints even as limit points.
lemma priceInterior (N : Nash b μ v) (hb : b ∈ Icc (0:ℝ) 1) (hv : 0 < v) :
    μ.support ⊆ Ioo (0:ℝ) 1 := by
  have bounds : μ.support ⊆ Icc (0:ℝ) 1 :=
    Measure.support_subset_of_isClosed isClosed_Icc N.prices
  have val : μ.support ⊆ {x | v ≤ rev x} := by
    apply Measure.support_subset_of_isClosed
      (isClosed_le continuous_const (show Continuous rev by unfold rev; fun_prop))
    filter_upwards [N.prices,N.best] with x hx eq
    obtain ⟨l,c,_⟩ := N.base.bounds x hx
    have q : share b ((below μ x+through μ x)/2) ≤ 1 := by
      unfold share
      nlinarith [hb.1,hb.2]
    have r : 0 ≤ rev x := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    change v ≤ rev x
    rw [← eq,returnAt]
    exact mul_le_of_le_one_right r q
  intro x hx
  have gt := hv.trans_le (show v ≤ rev x from val hx)
  obtain ⟨l,u⟩ := bounds hx
  unfold rev at gt
  exact ⟨lt_of_le_of_ne l (by intro h; rw [← h] at gt; norm_num at gt),
    lt_of_le_of_ne u (by intro h; rw [h] at gt; norm_num at gt)⟩

theorem atomlessByUndercutting (N : Nash b μ v) (hb : b ∈ Ioc (0:ℝ) 1)
    (hv : 0 < v) : NoAtoms μ := by
  constructor
  intro x
  by_contra h
  have mem : x ∈ μ.support := by
    rw [Measure.mem_support_iff_forall]
    exact fun U hu => lt_of_lt_of_le (pos_of_ne_zero h)
      (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hu)))
  have best : returnAt b μ x = v := by
    by_contra no
    apply h
    exact measure_mono_null (singleton_subset_iff.mpr no) (ae_iff.mp N.best)
  have jump := noJump hb.1 N.base (priceInterior N (Ioc_subset_Icc_self hb) hv mem) best
  apply h
  apply (measureReal_eq_zero_iff (measure_ne_top μ _)).mp
  rw [← Iic_diff_Iio_same,measureReal_diff Iio_subset_Iic_self measurableSet_Iio]
  exact sub_eq_zero.mpr jump.symm

lemma cdfContinuous [NoAtoms μ] : Continuous (through μ) := by
  let k := fun p : ℝ => (Iic p).indicator (fun _ => (1:ℝ))
  have rep : through μ = fun p => ∫ x, k p x ∂μ := by
    funext p; unfold k through
    rw [integral_indicator_const _ measurableSet_Iic,smul_eq_mul,mul_one]
  rw [rep,continuous_iff_continuousAt]
  intro p
  apply tendsto_integral_filter_of_dominated_convergence (F := k) (f := k p) (fun _ => 1)
  · exact Eventually.of_forall fun _ => (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable
  · filter_upwards with q
    filter_upwards with z
    unfold k indicator
    split <;> simp
  · exact integrable_const _
  · have ne : ∀ᵐ x ∂μ, x ≠ p := by rw [ae_iff]; simp
    filter_upwards [ne] with x h
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne h with l|l
    · filter_upwards [Ioi_mem_nhds l] with r hr
      simp [k,l.le,(show x < r from hr).le]
    filter_upwards [Iio_mem_nhds l] with r hr
    simp [k,not_le.mpr l,not_le.mpr (show r < x from hr)]

omit [IsProbabilityMeasure μ] in
lemma continuousPayoff [NoAtoms μ] (b x : ℝ) :
    returnAt b μ x = rev x * share b (through μ x) := by
  have e : below μ x = through μ x := measureReal_congr Iio_ae_eq_Iic
  rw [returnAt,e,add_self_div_two]

lemma indifferentSupport [NoAtoms μ] (N : Nash b μ v) {x : ℝ} (hx : x ∈ μ.support) :
    rev x * share b (through μ x) = v := by
  have f : Continuous (fun p => rev p * share b (through μ p)) := by
    have q : Continuous (through μ) := cdfContinuous
    unfold rev share; fun_prop
  have sub : μ.support ⊆ {p | rev p * share b (through μ p) = v} :=
    Measure.support_subset_of_isClosed (isClosed_eq f continuous_const)
      (N.best.mono fun p h => (continuousPayoff b p).symm.trans h)
  exact sub hx

omit [IsProbabilityMeasure μ] in
lemma supportCompact (N : Nash b μ v) : IsCompact μ.support :=
  isCompact_Icc.of_isClosed_subset Measure.isClosed_support
    (Measure.support_subset_of_isClosed isClosed_Icc N.prices)

lemma topRank {u : ℝ} (hu : IsGreatest μ.support u) : through μ u = 1 := by
  have a : Iic u =ᵐ[μ] (univ : Set ℝ) := by
    filter_upwards [Measure.support_mem_ae] with x hx
    exact propext ⟨fun _ => trivial,fun _ => hu.2 hx⟩
  exact (measureReal_congr a).trans probReal_univ

omit [IsProbabilityMeasure μ] in
lemma bottomRank [NoAtoms μ] {l : ℝ} (hl : IsLeast μ.support l) : through μ l = 0 := by
  have a : Iio l =ᵐ[μ] (∅ : Set ℝ) := by
    filter_upwards [Measure.support_mem_ae] with x hx
    exact propext ⟨fun h => (not_lt.mpr (hl.2 hx) h).elim,fun h => False.elim h⟩
  rw [through,← measureReal_congr Iio_ae_eq_Iic,measureReal_congr a]; simp

theorem supportCeiling [NoAtoms μ] (N : Nash b μ v) (hb : b ∈ Ioo (0:ℝ) 1) :
    μ.support ⊆ Iic (1/2:ℝ) := by
  intro x hx
  change x ≤ 1/2
  by_contra! h
  have dev := N.dev (1/2) (by constructor <;> norm_num)
  rw [continuousPayoff,← indifferentSupport N hx] at dev
  have pos : 0 < share b (through μ x) := by
    have k : through μ x ≤ 1 := measureReal_le_one
    unfold share; nlinarith [hb.1,hb.2]
  have rank : through μ (1/2) ≤ through μ x := measureReal_mono (Iic_subset_Iic.mpr h.le)
  have lt : rev x < rev (1/2) := by unfold rev; nlinarith [sq_pos_of_pos (sub_pos.mpr h)]
  exact dev.not_gt ((mul_lt_mul_of_pos_right lt pos).trans_le
    (mul_le_mul_of_nonneg_left ((sdec hb.1).antitone rank) (by norm_num [rev])))

-- A point missing from the support would let its left neighbour raise price
-- to this point without changing the probability of making the sale.
theorem noSupportGaps [NoAtoms μ] (N : Nash b μ v) (hb : b ∈ Ioo (0:ℝ) 1)
    {l u : ℝ} (hl : IsLeast μ.support l) (hu : IsGreatest μ.support u) :
    μ.support = Icc l u := by
  refine Set.Subset.antisymm (fun _ hx => ⟨hl.2 hx,hu.2 hx⟩) ?_
  intro x hx
  by_contra h
  obtain ⟨p,k⟩ := ((supportCompact N).inter_right (isClosed_Iic (a := x))).exists_isGreatest
    ⟨l,hl.1,hx.1⟩
  have lt : p < x := lt_of_le_of_ne k.1.2 (by intro e; exact h (e ▸ k.1.1))
  have eq : Iic x =ᵐ[μ] Iic p := by
    filter_upwards [Measure.support_mem_ae] with z hz
    exact propext ⟨fun a => k.2 ⟨hz,a⟩,fun a => le_trans a lt.le⟩
  have rank : through μ x = through μ p := measureReal_congr eq
  have cap : x ≤ 1/2 := hx.2.trans (supportCeiling N hb hu.1)
  have px := (Measure.support_subset_of_isClosed isClosed_Icc N.prices) k.1.1
  have dev := N.dev x ⟨px.1.trans lt.le,by linarith⟩
  rw [continuousPayoff,rank,← indifferentSupport N k.1.1] at dev
  have pos : 0 < share b (through μ p) := by
    have w : through μ p ≤ 1 := measureReal_le_one
    unfold share; nlinarith [hb.1,hb.2]
  exact dev.not_gt (mul_lt_mul_of_pos_right (increasing lt cap) pos)

theorem upperEndpoint [NoAtoms μ] (N : Nash b μ v) (hb : b ∈ Ioo (0:ℝ) 1)
    {u : ℝ} (hu : IsGreatest μ.support u) : u = 1/2 ∧ v = bench b := by
  have cap : u ≤ 1/2 := supportCeiling N hb hu.1
  have eq := indifferentSupport N hu.1
  rw [topRank hu] at eq
  have h : u = 1/2 := by
    by_contra k
    have e := mul_lt_mul_of_pos_right (increasing (lt_of_le_of_ne cap k) le_rfl)
      (show 0 < share b 1 by unfold share; linarith [hb.2])
    have d := lowerValue (Ioo_subset_Icc_self hb) N.base
    unfold share rev bench at *
    linarith
  rw [h] at eq
  exact ⟨h,by unfold share rev at eq; unfold bench; linarith⟩

theorem supportCharacterisation (N : Nash b μ v) (hb : b ∈ Ioo (0:ℝ) 1) :
    NoAtoms μ ∧ μ.support = Icc (floorP b) (1/2) ∧ v = bench b := by
  have pos : 0 < v := lt_of_lt_of_le (by unfold bench; linarith [hb.2])
    (lowerValue (Ioo_subset_Icc_self hb) N.base)
  letI a := atomlessByUndercutting N ⟨hb.1,hb.2.le⟩ pos
  have nonempty := Measure.nonempty_support (NeZero.ne μ)
  obtain ⟨u,hu⟩ := (supportCompact N).exists_isGreatest nonempty
  obtain ⟨l,hl⟩ := (supportCompact N).exists_isLeast nonempty
  have interval := noSupportGaps N hb hl hu
  obtain ⟨high,profit⟩ := upperEndpoint N hb hu
  have eq := indifferentSupport N hl.1
  rw [bottomRank hl,profit] at eq
  have k := mul_right_cancel₀ (show share b 0 ≠ 0 by unfold share; linarith [hb.1])
    (eq.trans (lower hb).2.2.symm)
  have low : l = floorP b := by
    rcases lt_trichotomy l (floorP b) with lt|e|gt
    · exact ((increasing lt (lower hb).2.1.le).ne k).elim
    · exact e
    exact ((increasing gt (supportCeiling N hb hl.1)).ne k.symm).elim
  exact ⟨a,by rw [interval,low,high],profit⟩

-- The CDF on the support is pinned down by the same profit at every price.
theorem uniqueBySupport (hb : b ∈ Ioo (0:ℝ) 1) (N : Nash b μ v) :
    v = bench b ∧ ∀ p : ℝ, through μ p = distFn b p ∧ below μ p = through μ p := by
  obtain ⟨a,interval,profit⟩ := supportCharacterisation N hb
  letI := a
  refine ⟨profit,fun p => ⟨?_,measureReal_congr Iio_ae_eq_Iic⟩⟩
  by_cases l : p < floorP b
  · have e : Iic p =ᵐ[μ] (∅ : Set ℝ) := by
      filter_upwards [Measure.support_mem_ae] with x hx
      rw [interval] at hx
      exact propext ⟨fun h => (not_le.mpr (l.trans_le hx.1) h).elim,fun h => False.elim h⟩
    rw [through,measureReal_congr e]; simp [distFn,l]
  by_cases u : p ≤ 1/2
  · have hp : p ∈ Icc (floorP b) (1/2) := ⟨le_of_not_gt l,u⟩
    have eq := indifferentSupport N (show p ∈ μ.support by rw [interval]; exact hp)
    have r := onBand hb hp
    rw [bandEq hp]
    exact (sdec hb.1).injective
      (mul_left_cancel₀ r.ne' (eq.trans (profit.trans (indiff hb r).symm)))
  have e : Iic p =ᵐ[μ] (univ : Set ℝ) := by
    filter_upwards [Measure.support_mem_ae] with x hx
    rw [interval] at hx
    exact propext ⟨fun _ => trivial,fun _ => le_trans hx.2 (le_of_not_ge u)⟩
  rw [through,measureReal_congr e,probReal_univ,distFn,if_neg l,if_neg u]

theorem bertrandBySupport (N : Nash 1 μ v) :
    v = 0 ∧ ∀ᵐ p ∂μ, p = 0 := by
  have ev : v = 0 := by
    have low := lowerValue (by constructor <;> norm_num) N.base
    norm_num [bench] at low
    by_contra h
    have hv := lt_of_le_of_ne low (Ne.symm h)
    letI := atomlessByUndercutting N ⟨by norm_num,le_rfl⟩ hv
    obtain ⟨u,hu⟩ := (supportCompact N).exists_isGreatest
      (Measure.nonempty_support (NeZero.ne μ))
    have high := indifferentSupport N hu.1
    rw [topRank hu] at high
    norm_num [share] at high
    exact h high.symm
  refine ⟨ev,?_⟩
  have h : ∀ n : ℕ, ∀ᵐ p ∂μ, p ∈ Iic (1 / ((n:ℝ)+1)) := by
    intro n
    let x := 1 / ((n:ℝ)+1)
    have hx : 0 < x := by unfold x; positivity
    have hu : x ≤ 1 := (div_le_one (by positivity : 0 < (n:ℝ)+1)).mpr (by simp)
    have l : 1 ≤ through μ x := by
      rcases hu.eq_or_lt with e|lt
      · rw [e,N.base.ends.2]
      have d := N.base.dev x ⟨hx.le,hu⟩
      have y := (N.base.bounds x ⟨hx.le,hu⟩).2.1
      by_contra! k
      rw [ev] at d
      exact d.not_gt (mul_pos (revPos ⟨hx,lt⟩) (by unfold share; linarith))
    apply (mem_ae_iff_prob_eq_one measurableSet_Iic).mpr
    change μ (Iic x) = 1
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Iic x)),
      (le_antisymm (show through μ x ≤ 1 from measureReal_le_one) l :
        (μ (Iic x)).toReal = 1),ENNReal.ofReal_one]
  filter_upwards [N.prices,ae_all_iff.mpr h] with p hp hle
  exact le_antisymm (ge_of_tendsto tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall hle)) hp.1

end PriceTheory
