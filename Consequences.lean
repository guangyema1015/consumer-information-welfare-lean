import Laws
import Welfare

open Set Filter Topology MeasureTheory
noncomputable section
namespace PriceTheory
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
variable {g : ℝ → ℝ} {K m b c s t : ℝ}

-- A nonnegative representative of the bounded Lebesgue density of the shock law.
structure DensityLaw (μ : Measure ℝ) (g : ℝ → ℝ) (K : ℝ) : Prop where
  centered : ∫ z, z ∂μ = 0
  first : Integrable (fun z => z) μ
  meas : Measurable g
  integrable : Integrable g
  bounds : ∀ x, g x ∈ Icc (0:ℝ) K
  represents : ∀ A : Set ℝ, MeasurableSet A → μ.real A = ∫ z in A, g z

theorem densityShape (H : DensityLaw μ g K) : Shape μ (through μ) g K := by
  have diff : ∀ x y : ℝ, through μ y - through μ x = ∫ z in x..y, g z := by
    intro x y
    rw [through,through,H.represents _ measurableSet_Iic,H.represents _ measurableSet_Iic]
    exact intervalIntegral.integral_Iic_sub_Iic H.integrable.integrableOn H.integrable.integrableOn
  refine ⟨H.centered,H.first,fun _ _ h => measureReal_mono (Iic_subset_Iic.mpr h),
    fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩,
    (H.bounds 0).1.trans (H.bounds 0).2,?_,H.integrable.locallyIntegrable,H.meas,?_,?_,?_⟩
  · intro x y
    rw [diff,← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro z _
    rw [Real.norm_eq_abs,abs_of_nonneg (H.bounds z).1]
    exact (H.bounds z).2
  · apply Measure.AbsolutelyContinuous.mk
    intro A ha h
    apply (measureReal_eq_zero_iff (measure_ne_top μ A)).mp
    rw [H.represents A ha,Measure.restrict_eq_zero.mpr h,integral_zero_measure]
  · intro x
    linarith [diff 0 x]
  · rw [ae_iff]
    let A := {x | ¬ 0 < g x}
    have a : MeasurableSet A := (measurableSet_lt measurable_const H.meas).compl
    apply (measureReal_eq_zero_iff (measure_ne_top μ A)).mp
    rw [H.represents _ a]
    have z : EqOn g (fun _ => 0) A := fun x h => le_antisymm (not_lt.mp h) (H.bounds x).1
    rw [setIntegral_congr_fun a z]
    simp

-- Neither a tie before the cut (h = 0) nor a tie after the cut contributes mass.
theorem noGapAtom (H : DensityLaw μ g K) (hs : 0 < s) (h : ℝ) :
    (μ.prod μ) {z | s*z.1-s*z.2 = h} = 0 := by
  rw [Measure.prod_apply (measurableSet_eq_fun (by fun_prop) measurable_const)]
  have e : ∀ x : ℝ, μ (Prod.mk x ⁻¹' {z : ℝ × ℝ | s*z.1-s*z.2 = h}) = 0 := by
    intro x
    have k : Prod.mk x ⁻¹' {z : ℝ × ℝ | s*z.1-s*z.2 = h} = {x-h/s} := by
      ext y
      change s*x-s*y = h ↔ y = x-h/s
      rw [eq_sub_iff_add_eq]
      constructor <;> intro hy <;> field_simp at * <;> linarith
    rw [k]
    exact (densityShape H).ac (measure_singleton _)
  simp_rw [e]
  simp

theorem pressureFromDensity (H : DensityLaw μ g K) (hb : b ∈ Ioc (0:ℝ) 1)
    (hm : m ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (ht : s < t)
    (ps : feasible μ m s) (pt : feasible μ m t) :
    deriv (U μ (through μ) m b t) 0 < deriv (U μ (through μ) m b s) 0 :=
  marginalFalls (densityShape H) hb hm hs ht ps pt

theorem stabilityFromDensity (H : DensityLaw μ g K) (hm : m ∈ Ioo (0:ℝ) (1/2))
    (hb : b ∈ Icc (0:ℝ) 1) (bc : b < c) (hc : c ≤ 1)
    (hs : 0 < s) (ht : 0 < t) (ps : feasible μ m s) (pt : feasible μ m t)
    (old : deriv (U μ (through μ) m b s) 0 = 0) :
    0 < deriv (U μ (through μ) m c s) 0 ∧
      (deriv (U μ (through μ) m c t) 0 = 0 → s < t) :=
  stability (densityShape H) hm hb bc hc hs ht ps pt old

theorem monopolyLaw : Nash 0 (Measure.dirac (1/2)) (rev (1/2)/2) :=
  pureLawExists (by constructor <;> norm_num) monopolyExists

theorem bertrandLaw : Nash 1 (Measure.dirac 0) (rev 0/2) :=
  pureLawExists (by constructor <;> norm_num) bertrandExists

theorem lowerFalls (hb : 0 < b) (bc : b < c) : floorP c < floorP b := by
  have hc := hb.trans bc
  have d : 2*b/(1+b) < 2*c/(1+c) := (div_lt_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
  unfold floorP
  linarith [Real.sqrt_lt_sqrt (by positivity) d]

theorem cdfOrder (hb : b ∈ Ioo (0:ℝ) 1) (hc : c ∈ Ioo (0:ℝ) 1) (bc : b < c)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : distFn b x ≤ distFn c x := by
  have ord := lowerFalls hb.1 bc
  by_cases a : x < floorP b
  · rw [show distFn b x = 0 by simp [distFn,a]]
    exact ((equilibriumExists hc).bounds _ hx).1
  by_cases d : x ≤ 1/2
  · have z : x ∈ Icc (floorP b) (1/2) := ⟨le_of_not_gt a,d⟩
    rw [bandEq z,bandEq ⟨ord.le.trans z.1,d⟩]
    have rat : (1-c)/(8*c) ≤ (1-b)/(8*b) := by
      apply (div_le_div_iff₀ (by linarith [hc.1]) (by linarith [hb.1])).mpr
      linarith
    have k : 0 ≤ 1/rev x - 4 := sub_nonneg.mpr ((le_div_iff₀ (onBand hb z)).mpr (by linarith [revMax x]))
    exact sub_le_sub_left (mul_le_mul_of_nonneg_right rat k) _
  simp only [distFn,if_neg a,if_neg (not_lt.mpr (ord.le.trans (le_of_not_gt a))),if_neg d,le_refl]

theorem reversionBound (hb : 0 < b) (δ : ℝ) :
    (1-δ)*((1+b)/8)+δ*bench b ≤ 1/8 ↔ 1/2 ≤ δ := by
  unfold bench
  constructor
  · intro h
    by_contra! k
    nlinarith
  · intro h
    nlinarith

def critical (m b : ℝ) :=
  (Real.sqrt ((1-2*m)^2+4*b^2*m*(1-m))-(1-2*m))/(2*b)

theorem endpointsMatch (a : ℝ) :
    (1-b)*rev (m+a) = (1+b)*rev (m-a) ↔ b*a^2+(1-2*m)*a = b*rev m := by
  unfold rev
  constructor <;> intro h <;> linarith

theorem criticalRoot (hm : m ∈ Ioo (0:ℝ) (1/2)) (hb : 0 < b) :
    0 < critical m b ∧ b*(critical m b)^2+(1-2*m)*critical m b = b*rev m := by
  have l := hm.1
  have h : 0 < 1-m := by linarith [hm.2]
  have d : (1-2*m)^2 < (1-2*m)^2+4*b^2*m*(1-m) := lt_add_of_pos_right _ (by positivity)
  have sq := Real.sq_sqrt ((sq_nonneg _).trans d.le)
  unfold critical rev
  constructor
  · refine div_pos (sub_pos.mpr ?_) (by positivity)
    nlinarith [Real.sqrt_nonneg ((1-2*m)^2+4*b^2*m*(1-m))]
  · generalize Real.sqrt ((1-2*m)^2+4*b^2*m*(1-m)) = y at sq ⊢
    field_simp
    linarith

theorem uniqueWidth (hm : m ∈ Ioo (0:ℝ) (1/2)) (hb : 0 < b) {a : ℝ} (ha : 0 < a) :
    (1-b)*rev (m+a) = (1+b)*rev (m-a) ↔ a = critical m b := by
  rw [endpointsMatch]
  obtain ⟨hp,e⟩ := criticalRoot hm hb
  refine ⟨fun h => ?_,by rintro rfl; exact e⟩
  have p : 0 < b*(a+critical m b)+(1-2*m) := by
    have : 0 < 1-2*m := by linarith [hm.2]
    positivity
  apply mul_right_cancel₀ p.ne'
  linarith

theorem widthRises (hm : m ∈ Ioo (0:ℝ) (1/2)) (hb : 0 < b) (bc : b < c) :
    critical m b < critical m c := by
  obtain ⟨l,e⟩ := criticalRoot hm hb
  obtain ⟨u,f⟩ := criticalRoot hm (hb.trans bc)
  have pos : 0 < 1-2*m := by linarith [hm.2]
  have p : 0 < b*c*(critical m b+critical m c)+b*(1-2*m) := by
    have := hb.trans bc
    positivity
  apply lt_of_mul_lt_mul_right _ p.le
  linarith [congrArg (fun x => c*x) e,congrArg (fun x => b*x) f,
    mul_pos (mul_pos (sub_pos.mpr bc) pos) l]

-- Group second moments under an independent pair of price draws.
def rawN (m s : ℝ) (z : ℝ × ℝ) := ((m+s*z.1)^2+(m+s*z.2)^2)/2
def rawS (m s : ℝ) (z : ℝ × ℝ) := (min (m+s*z.1) (m+s*z.2))^2
def jointWelfare (μ : Measure ℝ) (m s b : ℝ) :=
  welfare b (∫ z, rawN m s z ∂μ.prod μ) (∫ z, rawS m s z ∂μ.prod μ)

theorem marginalWelfare (ps : feasible μ m s) (b : ℝ) :
    deriv (jointWelfare μ m s) b = benefit μ m s := by
  have h₁ : ∀ᵐ z ∂μ.prod μ, m+s*z.1 ∈ Icc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae ps
  have h₂ : ∀ᵐ z ∂μ.prod μ, m+s*z.2 ∈ Icc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae ps
  have bn : Integrable (rawN m s) (μ.prod μ) := by
    apply Integrable.of_bound (C := 1)
    · unfold rawN; apply Measurable.aestronglyMeasurable; fun_prop
    filter_upwards [h₁,h₂] with z h k
    rw [Real.norm_eq_abs,rawN,abs_of_nonneg (by positivity)]
    nlinarith [h.1,h.2,k.1,k.2]
  have bs : Integrable (rawS m s) (μ.prod μ) := by
    apply Integrable.of_bound (C := 1)
    · unfold rawS; apply Measurable.aestronglyMeasurable; fun_prop
    filter_upwards [h₁,h₂] with z h k
    rw [Real.norm_eq_abs,rawS,abs_of_nonneg (sq_nonneg _)]
    have l := le_min h.1 k.1
    have u := (min_le_left _ (m+s*z.2)).trans h.2
    nlinarith
  unfold jointWelfare benefit
  rw [(directMarginal _ _ _).deriv,← integral_sub bn bs,← integral_div]
  apply integral_congr_ae
  filter_upwards with z
  exact directIdentity _ _

theorem welfareRises [NoAtoms μ] (symm : μ.map (fun x => -x) = μ)
    (hm : 0 < m) (hs : 0 < s) (st : s < t)
    (ps : feasible μ m s) (pt : feasible μ m t) (b : ℝ) :
    deriv (jointWelfare μ m s) b < deriv (jointWelfare μ m t) b := by
  rw [marginalWelfare ps,marginalWelfare pt]
  exact directRises symm hm hs st ps pt

end PriceTheory
