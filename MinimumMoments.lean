import MarginalCut

open Set Filter Topology MeasureTheory
noncomputable section
namespace PriceTheory
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]
variable {g : ℝ → ℝ} {K m b c s t : ℝ}

-- Appendix B.4: Z is the standardised shock, so its second moment is one.
def lo (z : ℝ × ℝ) := min z.1 z.2
def hi (z : ℝ × ℝ) := max z.1 z.2

theorem reflectedMinimum (symm : μ.map (fun x => -x) = μ) :
    (μ.prod μ).map lo = (μ.prod μ).map (fun z => -hi z) := by
  let neg := fun x : ℝ => -x
  have hp : MeasurePreserving neg μ μ := ⟨by unfold neg; fun_prop,symm⟩
  have pp := hp.prod hp
  have reflectEq : lo ∘ Prod.map neg neg = fun z => -hi z := by
    funext z; change min (-z.1) (-z.2) = -max z.1 z.2
    rcases le_total z.1 z.2 with h|h
    · rw [max_eq_right h,min_eq_right (neg_le_neg h)]
    · rw [max_eq_left h,min_eq_left (neg_le_neg h)]
  rw [← reflectEq,← Measure.map_map (show Measurable lo by unfold lo; fun_prop) pp.measurable,
    pp.map_eq]

lemma reflectedMoment (symm : μ.map (fun x => -x) = μ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ z, f (lo z) ∂μ.prod μ) = ∫ z, f (-hi z) ∂μ.prod μ := by
  have l : Measurable lo := by unfold lo; fun_prop
  have h : Measurable (fun z => -hi z) := by unfold hi; fun_prop
  rw [← integral_map l.aemeasurable hf.aestronglyMeasurable,reflectedMinimum symm,
    integral_map h.aemeasurable hf.aestronglyMeasurable]

omit [IsProbabilityMeasure μ] in
lemma shockPairBound (hm : m ∈ Icc (0:ℝ) 1) (hs : 0 < s) (ps : feasible μ m s) :
    ∀ᵐ z ∂μ.prod μ, |lo z| ≤ 1/s ∧ |hi z| ≤ 1/s := by
  have p := shockBound hm hs ps
  have a : ∀ᵐ z ∂μ.prod μ, |z.1| ≤ 1/s := Measure.quasiMeasurePreserving_fst.ae p
  have b : ∀ᵐ z ∂μ.prod μ, |z.2| ≤ 1/s := Measure.quasiMeasurePreserving_snd.ae p
  filter_upwards [a,b] with z x y
  unfold lo hi
  rcases le_total z.1 z.2 with h|h
  · rw [min_eq_left h,max_eq_right h]; exact ⟨x,y⟩
  · rw [min_eq_right h,max_eq_left h]; exact ⟨y,x⟩

lemma boundedMoments {α : Type} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {X : α → ℝ} {B : ℝ} (meas : Measurable X) (bd : ∀ᵐ z ∂ν, |X z| ≤ B) :
    Integrable X ν ∧ Integrable (fun z => X z ^ 2) ν := by
  constructor
  · exact Integrable.of_bound meas.aestronglyMeasurable B
      (bd.mono fun z h => by rw [Real.norm_eq_abs]; exact h)
  · refine Integrable.of_bound ?_ (B^2) ?_
    · apply Measurable.aestronglyMeasurable; fun_prop
    filter_upwards [bd] with z h
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h _

theorem minimumMoments (symm : μ.map (fun x => -x) = μ)
    (unit : (∫ z, z^2 ∂μ) = 1) (hm : m ∈ Icc (0:ℝ) 1) (hs : 0 < s) (ps : feasible μ m s) :
    (∫ z, lo z ∂μ.prod μ) = -(∫ z, gap z ∂μ.prod μ)/2 ∧
    (∫ z, lo z ^ 2 ∂μ.prod μ) = 1 := by
  have bd := shockPairBound hm hs ps
  obtain ⟨l,l₂⟩ := boundedMoments (X := lo) (by unfold lo; fun_prop) (bd.mono fun _ a => a.1)
  obtain ⟨h,h₂⟩ := boundedMoments (X := hi) (by unfold hi; fun_prop) (bd.mono fun _ a => a.2)
  constructor
  · have e := reflectedMoment symm (f := id) measurable_id
    simp only [id,integral_neg] at e
    have d : gap = (fun z => hi z - lo z) := by
      funext z; unfold gap hi lo
      rcases le_total z.1 z.2 with a|a
      · rw [max_eq_right a,min_eq_left a,abs_of_nonpos (sub_nonpos.mpr a)]; ring
      rw [max_eq_left a,min_eq_right a,abs_of_nonneg (sub_nonneg.mpr a)]
    rw [d,integral_sub h l]
    linarith
  · have e := reflectedMoment symm (f := fun x => x^2) (by fun_prop)
    simp only [neg_sq] at e
    have i : Integrable (fun x => x^2) μ :=
      (boundedMoments (X := id) measurable_id (shockBound hm hs ps)).2
    have a : Integrable (fun z : ℝ × ℝ => z.1^2) (μ.prod μ) := i.comp_fst μ
    have b : Integrable (fun z : ℝ × ℝ => z.2^2) (μ.prod μ) := i.comp_snd μ
    have d : (fun z => lo z ^ 2 + hi z ^ 2) = (fun z : ℝ × ℝ => z.1^2+z.2^2) := by
      funext z; unfold lo hi
      rcases le_total z.1 z.2 with k|k
      · rw [max_eq_right k,min_eq_left k]
      rw [max_eq_left k,min_eq_right k,add_comm]
    have total := integral_add l₂ h₂
    rw [d,integral_add a b,integral_fun_fst (fun x : ℝ => x^2),
      integral_fun_snd (fun x : ℝ => x^2),unit,probReal_univ,one_smul] at total
    linarith

lemma shiftSquare {α : Type} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {X : α → ℝ} (i : Integrable X ν) (j : Integrable (fun z => X z^2) ν) (m s : ℝ) :
    (∫ z, (m+s*X z)^2 ∂ν) =
      m^2+2*m*s*(∫ z, X z ∂ν)+s^2*(∫ z, X z^2 ∂ν) := by
  have k : Integrable (fun z => m^2+2*m*s*X z) ν :=
    (integrable_const _).add (i.const_mul _)
  have q : Integrable (fun z => s^2*X z^2) ν := j.const_mul _
  have e : (fun z => (m+s*X z)^2) = (fun z => m^2+2*m*s*X z+s^2*X z^2) := by
    funext z; ring
  rw [e,integral_add k q,integral_add (integrable_const _) (i.const_mul (2*m*s)),
    integral_const_mul,integral_const_mul]
  simp

theorem directByMoments (symm : μ.map (fun x => -x) = μ)
    (center : (∫ z, z ∂μ) = 0) (unit : (∫ z, z^2 ∂μ) = 1)
    (hm : m ∈ Icc (0:ℝ) 1) (hs : 0 < s) (ps : feasible μ m s) (b : ℝ) :
    deriv (jointWelfare μ m s) b = m*s/2 * ∫ z, gap z ∂μ.prod μ := by
  have bd := shockPairBound hm hs ps
  obtain ⟨l,l₂⟩ := boundedMoments (X := lo) (by unfold lo; fun_prop) (bd.mono fun _ a => a.1)
  obtain ⟨a,d⟩ := minimumMoments symm unit hm hs ps
  have shoppers : (∫ z, rawS m s z ∂μ.prod μ) =
      m^2+2*m*s*(-(∫ z, gap z ∂μ.prod μ)/2)+s^2*1 := by
    have e : rawS m s = fun z => (m+s*lo z)^2 := by
      funext z; unfold rawS lo
      rcases le_total z.1 z.2 with h|h
      · rw [min_eq_left h,min_eq_left (by nlinarith : m+s*z.1 ≤ m+s*z.2)]
      rw [min_eq_right h,min_eq_right (by nlinarith : m+s*z.2 ≤ m+s*z.1)]
    rw [e,shiftSquare l l₂,a,d]
  have posted : (∫ z, rawN m s z ∂μ.prod μ) = m^2 + s^2 := by
    obtain ⟨i,j⟩ := boundedMoments (X := fun z => z) measurable_id (shockBound hm hs ps)
    have w := shiftSquare i j m s
    rw [center,unit] at w
    have p : Integrable (fun z => (m+s*z)^2) μ := by
      refine Integrable.of_bound ?_ 1 ?_
      · apply Measurable.aestronglyMeasurable; fun_prop
      filter_upwards [ps] with z h
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [h.1,h.2]
    have x : Integrable (fun z : ℝ × ℝ => (m+s*z.1)^2) (μ.prod μ) := p.comp_fst μ
    have y : Integrable (fun z : ℝ × ℝ => (m+s*z.2)^2) (μ.prod μ) := p.comp_snd μ
    unfold rawN
    rw [integral_div,integral_add x y,integral_fun_fst (fun z => (m+s*z)^2),
      integral_fun_snd (fun z => (m+s*z)^2),probReal_univ,one_smul,w]
    ring
  unfold jointWelfare
  rw [(directMarginal _ _ _).deriv,posted,shoppers]
  ring

theorem welfareByMoments [NoAtoms μ] (symm : μ.map (fun x => -x) = μ)
    (center : (∫ z, z ∂μ) = 0) (unit : (∫ z, z^2 ∂μ) = 1)
    (hm : m ∈ Ioc (0:ℝ) 1) (hs : 0 < s) (st : s < t)
    (ps : feasible μ m s) (pt : feasible μ m t) (b : ℝ) :
    deriv (jointWelfare μ m s) b < deriv (jointWelfare μ m t) b := by
  rw [directByMoments symm center unit (Ioc_subset_Icc_self hm) hs ps,
    directByMoments symm center unit (Ioc_subset_Icc_self hm) (hs.trans st) pt]
  exact mul_lt_mul_of_pos_right (by nlinarith [hm.1]) (gapPositive ps hs)

end PriceTheory
