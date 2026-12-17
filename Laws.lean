import Equilibrium
import Mathlib.MeasureTheory.Measure.Stieltjes

open Set Filter Topology MeasureTheory
noncomputable section
namespace PriceTheory
set_option autoImplicit false
set_option maxHeartbeats 1200000

-- Symmetric mixed best response for an actual price law, without a rank hypothesis.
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

-- A full-measure set contains points of arbitrarily high cumulative rank below x.
lemma nearRank (N : Nash b μ v) {x t : ℝ} (ht : 0 ≤ t) (lt : t < through μ x) :
    ∃ p ∈ Icc (0:ℝ) 1, p ≤ x ∧ t < through μ p ∧ returnAt b μ p = v := by
  let A := {p | p ∈ Icc (0:ℝ) 1 ∧ p ≤ x ∧ returnAt b μ p = v}
  have mass : μ (Iic x) ≤ μ A := by
    apply measure_mono_ae
    filter_upwards [N.prices,N.best] with p hp e
    exact fun h => ⟨hp,h,e⟩
  have big : ENNReal.ofReal t < μ A := lt_of_lt_of_le
    ((ENNReal.ofReal_lt_iff_lt_toReal ht (measure_ne_top μ _)).mpr lt) mass
  have ne : A.Nonempty := by
    by_contra! h
    rw [h,measure_empty] at big
    exact not_lt_of_ge (zero_le _) big
  have bd : BddAbove A := ⟨x,fun _ h => h.2.1⟩
  suffices ∃ p ∈ A, t < through μ p by
    obtain ⟨p,⟨h,k,e⟩,a⟩ := this
    exact ⟨p,h,k,a,e⟩
  by_contra! le
  have small : ∀ p ∈ A, μ (Iic p) ≤ ENNReal.ofReal t :=
    fun p hp => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μ _) ht).mpr (le p hp)
  by_cases a : sSup A ∈ A
  · exact big.not_ge ((measure_mono (show A ⊆ Iic (sSup A) from
      fun _ h => le_csSup bd h)).trans (small _ a))
  obtain ⟨u,mono,lim,hu⟩ := exists_seq_tendsto_sSup ne bd
  have sub : A ⊆ ⋃ i, Iic (u i) := by
    intro y hy
    have l := lt_of_le_of_ne (le_csSup bd hy) (by rintro rfl; contradiction)
    obtain ⟨i,hi⟩ := (lim.eventually (Ioi_mem_nhds l)).exists
    exact mem_iUnion.mpr ⟨i,le_of_lt hi⟩
  have mo : Monotone (fun i => Iic (u i)) := fun _ _ h => Iic_subset_Iic.mpr (mono h)
  apply big.not_ge
  refine (measure_mono sub).trans ?_
  rw [mo.measure_iUnion]
  exact iSup_le fun i => small _ (hu i)

lemma optimalPoint (N : Nash b μ v) (hb : 0 < b) (hv : 0 < v)
    {x t : ℝ} (ht : 0 ≤ t) (h : t < through μ x) :
    ∃ p ∈ Ioo (0:ℝ) 1, p ≤ x ∧ t < through μ p ∧ rev p * share b (through μ p) = v := by
  obtain ⟨p,⟨l,u⟩,a,c,e⟩ := nearRank N ht h
  unfold returnAt at e
  have hp : p ∈ Ioo (0:ℝ) 1 := by
    rcases l.eq_or_lt with k|k
    · rw [← k] at e; simp [rev] at e; linarith
    rcases u.eq_or_lt with j|j
    · rw [j] at e; simp [rev] at e; linarith
    exact ⟨k,j⟩
  rw [noJump hb N.base hp e,add_self_div_two] at e
  exact ⟨p,hp,a,c,e⟩

theorem lawValue (hb : b ∈ Ioc (0:ℝ) 1) (N : Nash b μ v) : v = bench b := by
  apply le_antisymm _ (lowerValue (Ioc_subset_Icc_self hb) N.base)
  by_contra! lt
  have pos : 0 < v := by unfold bench at lt; linarith [hb.2]
  let t := max 0 (1-(v-bench b))
  have ht : t < through μ 1 := by rw [N.base.ends.2]; exact max_lt (by norm_num) (by linarith)
  obtain ⟨p,hp,_,a,e⟩ := optimalPoint N hb.1 pos (le_max_left _ _) ht
  have w := (N.base.bounds _ (Ioo_subset_Icc_self hp)).2.2
  have le : v ≤ 1/4 * share b (through μ p) := e ▸ mul_le_mul_of_nonneg_right (revMax p)
    (by unfold share; nlinarith [hb.1,hb.2])
  have sub := lt_of_le_of_lt (le_max_right _ _) a
  unfold share at le
  unfold bench at *
  nlinarith [hb.2]

theorem lawUnique (hb : b ∈ Ioo (0:ℝ) 1) (N : Nash b μ v) :
    v = bench b ∧ ∀ x ∈ Icc (0:ℝ) 1, through μ x = distFn b x ∧ below μ x = through μ x := by
  have ev := lawValue ⟨hb.1,hb.2.le⟩ N
  have D := equilibriumExists hb
  have pos : 0 < v := by rw [ev]; unfold bench; linarith [hb.2]
  have upper : ∀ x ∈ Icc (0:ℝ) 1, through μ x ≤ distFn b x := by
    intro x hx
    by_contra! h
    obtain ⟨p,hp,px,a,e⟩ := optimalPoint N hb.1 pos (D.bounds x hx).1 h
    have ord : distFn b p ≤ distFn b x := by
      rcases px.eq_or_lt with rfl|lt
      · exact le_rfl
      exact D.order _ _ (Ioo_subset_Icc_self hp) hx lt
    have dev := D.dev p (Ioo_subset_Icc_self hp)
    rw [add_self_div_two,← ev,← e] at dev
    exact dev.not_gt (mul_lt_mul_of_pos_left ((sdec hb.1) (ord.trans_lt a)) (revPos hp))
  have band : ∀ x ∈ Icc (floorP b) (1/2), through μ x = distFn b x ∧ below μ x = through μ x := by
    intro x hx
    have h : x ∈ Icc (0:ℝ) 1 := ⟨(lower hb).1.le.trans hx.1,by linarith [hx.2]⟩
    have d := N.base.dev x h
    have r := onBand hb hx
    rw [ev,← indiff hb r,← bandEq hx] at d
    have l : distFn b x ≤ (below μ x + through μ x)/2 := by
      by_contra! k
      exact d.not_gt (mul_lt_mul_of_pos_left ((sdec hb.1) k) r)
    constructor <;> linarith [upper x h,(N.base.bounds _ h).2.1]
  refine ⟨ev,fun x hx => ?_⟩
  obtain ⟨l,k,u⟩ := N.base.bounds x hx
  by_cases a : x < floorP b
  · have z := upper x hx
    rw [show distFn b x = 0 by simp [distFn,a]] at z ⊢
    constructor <;> linarith
  by_cases c : x ≤ 1/2
  · exact band x ⟨le_of_not_gt a,c⟩
  have m := right_mem_Icc.mpr (lower hb).2.1.le
  have hi := (band _ m).1
  rw [bandEq m,(endpoints hb).2] at hi
  have r := N.base.order (1/2) x (by constructor <;> norm_num) hx (lt_of_not_ge c)
  rw [show distFn b x = 1 by simp only [distFn,if_neg a,if_neg c]]
  constructor <;> linarith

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

theorem lawBertrand (N : Nash 1 μ v) :
    v = 0 ∧ ∀ᵐ p ∂μ, p = 0 := by
  have ev := lawValue (by constructor <;> norm_num) N
  norm_num [bench] at ev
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
    exact (equilibriumExists hb).dev _ hx
  · filter_upwards [prices] with p hp
    rw [returnAt,(laws p).1,(laws p).2,add_self_div_two,bandEq hp,indiff hb (onBand hb hp)]

theorem pureLawExists {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1)
    (H : Eqm b (atomL k) (atomF k) (rev k/2)) :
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
