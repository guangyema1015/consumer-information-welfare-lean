import Equilibrium
import Mathlib.MeasureTheory.Measure.Stieltjes

open Set Filter Topology MeasureTheory
noncomputable section
namespace PriceTheory
set_option autoImplicit false
set_option maxHeartbeats 1200000

-- Symmetric mixed best response, with the tie probability split equally.
def below (μ : Measure ℝ) (x : ℝ) := μ.real (Iio x)
def through (μ : Measure ℝ) (x : ℝ) := μ.real (Iic x)
def returnAt (b : ℝ) (μ : Measure ℝ) (x : ℝ) :=
  rev x * share b ((below μ x + through μ x)/2)

structure Nash (b : ℝ) (μ : Measure ℝ) (v : ℝ) : Prop where
  prices : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1
  dev : ∀ x ∈ Icc (0:ℝ) 1, returnAt b μ x ≤ v
  best : ∀ᵐ x ∂μ, returnAt b μ x = v

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {b v : ℝ}

lemma Nash.base (N : Nash b μ v) : NoDeviation b (below μ) (through μ) v := by
  refine ⟨fun x _ => ⟨measureReal_nonneg,measureReal_mono Iio_subset_Iic_self,
    measureReal_le_one⟩,fun _ _ _ _ h => measureReal_mono (Iic_subset_Iio.mpr h),⟨?_,?_⟩,N.dev⟩
  · have e : Iio (0:ℝ) =ᵐ[μ] (∅ : Set ℝ) := by
      filter_upwards [N.prices] with z hz
      exact propext ⟨fun h => (not_lt.mpr hz.1 h).elim,fun h => False.elim h⟩
    rw [below,measureReal_congr e]; simp
  · have e : Iic (1:ℝ) =ᵐ[μ] (univ : Set ℝ) := by
      filter_upwards [N.prices] with z hz
      exact propext ⟨fun _ => trivial,fun _ => hz.2⟩
    rw [through,measureReal_congr e,probReal_univ]

theorem lawMonopoly (N : Nash 0 μ v) :
    v = 1/8 ∧ ∀ᵐ p ∂μ, p = 1/2 := by
  have lo := lowerValue (by constructor <;> norm_num) N.base
  unfold bench at lo
  have eq : ∀ᵐ p ∂μ, p = 1/2 := by
    filter_upwards [N.best] with p h
    unfold returnAt share rev at h
    nlinarith [sq_nonneg (p-1/2)]
  obtain ⟨p,e,h⟩ := (eq.and N.best).exists
  rw [e] at h
  norm_num [returnAt,rev,share] at h
  exact ⟨h.symm,eq⟩

theorem lawExists (hb : b ∈ Ioo (0:ℝ) 1) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ Nash b ν (bench b) ∧
      ∀ p : ℝ, through ν p = distFn b p ∧ below ν p = distFn b p := by
  let clip := fun p : ℝ => max (floorP b) (min p (1/2))
  have l := (lower hb).1
  have u := (lower hb).2.1
  have inside : ∀ p, clip p ∈ Icc (floorP b) (1/2) :=
    fun p => ⟨le_max_left _ _,max_le u.le (min_le_right _ _)⟩
  have clamp : distFn b = fun p => curve b (clip p) := by
    funext p
    by_cases a : p < floorP b
    · rw [show clip p = floorP b by exact max_eq_left ((min_le_left _ _).trans a.le)]
      simp [distFn,a,(endpoints hb).1]
    by_cases c : p ≤ 1/2
    · rw [bandEq ⟨le_of_not_gt a,c⟩]
      simp only [clip,min_eq_left c,max_eq_right (le_of_not_gt a)]
    simp only [distFn,clip,if_neg a,if_neg c,min_eq_right (le_of_not_ge c),max_eq_right u.le,(endpoints hb).2]
  have mono : Monotone (distFn b) := by
    rw [clamp]
    intro p q h
    exact (rising hb).monotoneOn (inside p) (inside q) (by unfold clip; gcongr)
  have cont : Continuous (distFn b) := by
    rw [clamp]
    have r : Continuous (fun p => rev (clip p)) := by unfold rev clip; fun_prop
    unfold curve
    exact continuous_const.sub (continuous_const.mul
      ((continuous_const.div r (fun p => (onBand hb (inside p)).ne')).sub continuous_const))
  let f : StieltjesFunction ℝ := ⟨distFn b,mono,fun _ => cont.continuousAt.continuousWithinAt⟩
  have bot : Tendsto f atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot (floorP b)] with x hx
    change 0 = distFn b x
    simp [distFn,hx]
  have top : Tendsto f atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (1/2:ℝ)] with x hx
    change 1 = distFn b x
    simp only [distFn,if_neg (not_lt.mpr (u.trans hx).le),if_neg (not_le.mpr hx)]
  letI := f.isProbabilityMeasure bot top
  have laws : ∀ p, through f.measure p = distFn b p ∧ below f.measure p = distFn b p := by
    intro p
    have nn : 0 ≤ distFn b p := by
      rw [clamp,← (endpoints hb).1]
      exact (rising hb).monotoneOn (left_mem_Icc.mpr u.le) (inside p) (inside p).1
    have lim : Function.leftLim f p = f p :=
      f.mono'.continuousWithinAt_Iio_iff_leftLim_eq.mp cont.continuousAt.continuousWithinAt
    change (f.measure (Iic p)).toReal = f p ∧ (f.measure (Iio p)).toReal = f p
    rw [f.measure_Iic bot,f.measure_Iio bot,lim,sub_zero,ENNReal.toReal_ofReal nn]
    exact ⟨rfl,rfl⟩
  have prices : ∀ᵐ p ∂f.measure, p ∈ Icc (floorP b) (1/2) := by
    have low : ∀ᵐ p ∂f.measure, p ∉ Iic (floorP b) := by
      have h := (laws (floorP b)).1
      rw [bandEq (left_mem_Icc.mpr u.le),(endpoints hb).1] at h
      rw [ae_iff]
      simp only [not_not]
      exact (measureReal_eq_zero_iff (measure_ne_top f.measure _)).mp h
    have high : ∀ᵐ p ∂f.measure, p ∈ Iic (1/2:ℝ) := by
      apply (mem_ae_iff_prob_eq_one measurableSet_Iic).mpr
      rw [f.measure_Iic bot]
      change ENNReal.ofReal (distFn b (1/2) - 0) = 1
      rw [bandEq (right_mem_Icc.mpr u.le),(endpoints hb).2,sub_zero,ENNReal.ofReal_one]
    filter_upwards [low,high] with p h k
    exact ⟨(lt_of_not_ge h).le,k⟩
  refine ⟨f.measure,inferInstance,⟨?_,?_,?_⟩,laws⟩
  · filter_upwards [prices] with p hp
    exact ⟨l.le.trans hp.1,by linarith [hp.2]⟩
  · intro x hx
    rw [returnAt,(laws x).1,(laws x).2]
    exact (candidateNoDeviation hb).dev _ hx
  · filter_upwards [prices] with p hp
    rw [returnAt,(laws p).1,(laws p).2,add_self_div_two,bandEq hp,indiff hb (onBand hb hp)]

theorem pureLawExists {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1)
    (H : NoDeviation b (atomL k) (atomF k) (rev k/2)) :
    Nash b (Measure.dirac k) (rev k/2) := by
  have f : ∀ p : ℝ, returnAt b (Measure.dirac k) p =
      rev p * share b ((atomL k p + atomF k p)/2) := by
    intro p
    simp only [returnAt,below,through,Measure.real,Measure.dirac_apply' _ measurableSet_Iio,
      Measure.dirac_apply' _ measurableSet_Iic,indicator,mem_Iio,mem_Iic,atomL,atomF]
    split_ifs <;> simp
  refine ⟨by simpa using hk,fun p hp => (f p).le.trans (H.dev p hp),?_⟩
  simp only [ae_dirac_eq, eventually_pure,f,atomL,atomF,lt_self_iff_false,if_false,
    le_refl,if_true,share]
  ring

theorem lawPayoff (N : Nash b μ v) : ∫ p, returnAt b μ p ∂μ = v := by
  calc
    _ = ∫ _ : ℝ, v ∂μ := integral_congr_ae N.best
    _ = v := by simp

end PriceTheory
