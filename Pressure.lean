import Equilibrium

open Set Filter Topology MeasureTheory
noncomputable section
namespace PriceTheory
set_option autoImplicit false
set_option maxHeartbeats 1200000

-- The cut wins a shopper exactly on the strict crossing event, up to null ties.
def wins (s h : ℝ) := {z : ℝ × ℝ | 0 < s*z.1 - s*z.2 ∧ s*z.1 - s*z.2 < h}

theorem fewerSwitches (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    {s t h b : ℝ} (hs : 0 < s) (hst : s ≤ t) (hb : 0 ≤ b) :
    b * ν.real (wins t h) ≤ b * ν.real (wins s h) := by
  apply mul_le_mul_of_nonneg_left _ hb
  refine measureReal_mono ?_
  rintro ⟨x,y⟩ ⟨a,c⟩
  change 0 < t*x-t*y at a
  change t*x-t*y < h at c
  have xy : y < x := by nlinarith
  change 0 < s*x-s*y ∧ s*x-s*y < h
  constructor <;> nlinarith

-- Standardised shock law, specified by a density and its cumulative function.
-- We record the bounded-density consequences explicitly, including the
-- Lipschitz constant and strict positivity of density at an own draw a.s.
structure Shape (μ : Measure ℝ) (F g : ℝ → ℝ) (K : ℝ) : Prop where
  centered : ∫ z, z ∂μ = 0
  first : Integrable (fun z => z) μ
  mono : Monotone F
  range : ∀ z, F z ∈ Icc (0:ℝ) 1
  kpos : 0 ≤ K
  lip : ∀ x y, |F x - F y| ≤ K * |x-y|
  density : LocallyIntegrable g volume
  meas : Measurable g
  ac : μ ≪ volume
  primitive : ∀ x, F x = F 0 + ∫ t in (0:ℝ)..x, g t
  positive : ∀ᵐ z ∂μ, 0 < g z

def feasible (μ : Measure ℝ) (m s : ℝ) := ∀ᵐ z ∂μ, m+s*z ∈ Icc (0:ℝ) 1

def gain (F : ℝ → ℝ) (m b s h z : ℝ) :=
  rev (m+s*z-h) * share b (F (z-h/s))

def U (μ : Measure ℝ) (F : ℝ → ℝ) (m b s h : ℝ) :=
  ∫ z, gain F m b s h z ∂μ

def D (F g : ℝ → ℝ) (m b s z : ℝ) :=
  (2*(m+s*z)-1)*share b (F z) + rev (m+s*z)*b*g z/s

variable {μ : Measure ℝ} {F g : ℝ → ℝ} {K m b s t : ℝ}

lemma gainDeriv (H : Shape μ F g K) :
    ∀ᵐ z ∂μ, HasDerivAt (fun h => gain F m b s h z) (D F g m b s z) 0 := by
  have hh : ∀ᵐ z ∂μ, ∀ c : ℝ, HasDerivAt (fun x => ∫ t in c..x, g t) (g z) z :=
    (LocallyIntegrable.ae_hasDerivAt_integral H.density).filter_mono H.ac.ae_le
  filter_upwards [hh] with z hz
  have df : HasDerivAt F (g z) z := by
    have h := (hz 0).const_add (F 0)
    exact h.congr_of_eventuallyEq (Eventually.of_forall H.primitive)
  have x := (hasDerivAt_const (0:ℝ) (m+s*z)).sub (hasDerivAt_id' (0:ℝ))
  have y := (hasDerivAt_const (0:ℝ) z).sub ((hasDerivAt_id' (0:ℝ)).div_const s)
  have w := df.comp_of_eq 0 y (by simp)
  have a := x.mul ((hasDerivAt_const (0:ℝ) (1:ℝ)).sub x)
  have c := (((hasDerivAt_const (0:ℝ) (1:ℝ)).sub w).const_mul b).const_add ((1-b)/2)
  convert a.mul c using 1
  simp only [D,rev,share,Pi.sub_apply,Pi.mul_apply,Function.comp_apply,zero_div,sub_zero]
  ring

lemma shareBound (H : Shape μ F g K) (hb : b ∈ Icc (0:ℝ) 1) (x : ℝ) :
    |share b (F x)| ≤ 1 := by
  obtain ⟨l,r⟩ := H.range x
  unfold share
  rw [abs_le]
  constructor <;> nlinarith [hb.1,hb.2]

lemma gainLip (H : Shape μ F g K) (hb : b ∈ Icc (0:ℝ) 1) (hs : 0 < s)
    {z : ℝ} (hz : m+s*z ∈ Icc (0:ℝ) 1) :
    LipschitzOnWith (Real.nnabs (5+4*(K/s))) (fun h => gain F m b s h z) (Icc (-1:ℝ) 1) := by
  have hK := H.kpos
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rw [Real.dist_eq,Real.dist_eq,Real.coe_nnabs,abs_of_nonneg (by positivity : 0 ≤ 5+4*(K/s))]
  let p := m+s*z
  let f := fun a => share b (F (z-a/s))
  have hf : |f x-f y| ≤ K/s*|x-y| := by
    have eq : f x-f y = b*(F (z-y/s)-F (z-x/s)) := by unfold f share; ring
    rw [eq,abs_mul,abs_of_nonneg hb.1]
    apply le_trans (mul_le_of_le_one_left (abs_nonneg _) hb.2)
    have kl := H.lip (z-y/s) (z-x/s)
    rw [show z-y/s-(z-x/s)=(x-y)/s by ring,abs_div,abs_of_pos hs] at kl
    exact kl.trans_eq (by ring)
  obtain ⟨pl,pr⟩ := hz
  obtain ⟨xl,xr⟩ := hx
  obtain ⟨yl,yr⟩ := hy
  have dr : |rev (p-x) - rev (p-y)| ≤ 5*|x-y| := by
    rw [show rev (p-x) - rev (p-y) = (2*p-x-y-1)*(x-y) by unfold rev; ring,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    unfold p
    rw [abs_le]; constructor <;> linarith
  have vr : |rev (p-y)| ≤ 4 := by
    unfold rev p
    rw [abs_mul]
    exact (mul_le_mul (show |m+s*z-y| ≤ 2 by rw [abs_le]; constructor <;> linarith)
      (show |1-(m+s*z-y)| ≤ 2 by rw [abs_le]; constructor <;> linarith)
      (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  change |rev (p-x)*f x-rev (p-y)*f y| ≤ _
  apply le_trans (abs_sub_le _ (rev (p-y)*f x) _)
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,add_mul,mul_assoc 4]
  apply add_le_add
  · exact (mul_le_of_le_one_right (abs_nonneg _) (shareBound H hb _)).trans dr
  · exact mul_le_mul vr hf (abs_nonneg _) (by norm_num)

variable [IsProbabilityMeasure μ]

theorem marginalFormula (H : Shape μ F g K) (hb : b ∈ Icc (0:ℝ) 1)
    (hs : 0 < s) (p : feasible μ m s) :
    Integrable (D F g m b s) μ ∧
    HasDerivAt (U μ F m b s) (∫ z, D F g m b s z ∂μ) 0 := by
  have hf := H.mono.measurable
  have hg := H.meas
  apply hasDerivAt_integral_of_dominated_loc_of_lip
    (F := gain F m b s) (F' := D F g m b s) (bound := fun _ => 5+4*(K/s))
    (Icc_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num : (0:ℝ)<1))
  · filter_upwards with h
    unfold gain rev share
    apply Measurable.aestronglyMeasurable
    fun_prop
  · apply Integrable.of_bound (C := 1)
    · unfold gain rev share
      apply Measurable.aestronglyMeasurable
      fun_prop
    filter_upwards [p] with z hz
    rw [Real.norm_eq_abs,gain,sub_zero,abs_mul]
    apply le_trans (mul_le_of_le_one_right (abs_nonneg _) (shareBound H hb _))
    rw [abs_of_nonneg (show 0 ≤ rev (m+s*z) by
      exact mul_nonneg hz.1 (sub_nonneg.mpr hz.2))]
    linarith [revMax (m+s*z)]
  · unfold D rev share
    apply Measurable.aestronglyMeasurable
    fun_prop
  · exact p.mono fun _ hz => gainLip H hb hs hz
  · exact integrable_const _
  · exact gainDeriv H

-- Instead of exchangeability, subtract a centred linear term. The remaining
-- difference is strictly negative pointwise almost surely.
omit [IsProbabilityMeasure μ] in
lemma centeredDrop (H : Shape μ F g K) (hb : 0 < b) (hm : m ∈ Ioo (0:ℝ) 1)
    (hs : 0 < s) (ht : s < t) {z : ℝ} (hg : 0 < g z) :
    D F g m b t z - D F g m b s z < (2*(t-s)*share b (F 0))*z := by
  have pt := hs.trans ht
  have gap : 0 ≤ z * (F z - F 0) := by
    rcases le_total 0 z with a|a
    · exact mul_nonneg a (sub_nonneg.mpr (H.mono a))
    · exact mul_nonneg_of_nonpos_of_nonpos a (sub_nonpos.mpr (H.mono a))
  have h : 0 < 2*z*(F z-F 0)+g z*(rev m/(s*t)+z^2) := by
    have v := revPos hm
    exact add_pos_of_nonneg_of_pos (by nlinarith) (by positivity)
  have e : 2*(t-s)*share b (F 0)*z - (D F g m b t z-D F g m b s z) =
      b*(t-s)*(2*z*(F z-F 0)+g z*(rev m/(s*t)+z^2)) := by
    unfold D rev share
    field_simp
    ring
  exact sub_pos.mp (e.symm ▸ mul_pos (mul_pos hb (sub_pos.mpr ht)) h)

lemma strictIntegral {α : Type} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {f h : α → ℝ} (i : Integrable f ν) (j : Integrable h ν)
    (lt : ∀ᵐ x ∂ν, f x < h x) : (∫ x, f x ∂ν) < ∫ x, h x ∂ν := by
  refine lt_of_le_of_ne (integral_mono_ae i j (lt.mono fun _ e => e.le)) ?_
  intro eq
  have nn : 0 ≤ᵐ[ν] (fun x => h x-f x) := lt.mono fun _ e => sub_nonneg.mpr e.le
  have hz := (integral_eq_zero_iff_of_nonneg_ae nn (j.sub i)).mp
    (by rw [integral_sub j i,eq,sub_self])
  obtain ⟨x,hx,ex⟩ := (lt.and hz).exists
  change h x - f x = 0 at ex
  linarith

theorem marginalFalls (H : Shape μ F g K) (hb : b ∈ Ioc (0:ℝ) 1)
    (hm : m ∈ Ioo (0:ℝ) 1) (hs : 0 < s) (ht : s < t)
    (ps : feasible μ m s) (pt : feasible μ m t) :
    deriv (U μ F m b t) 0 < deriv (U μ F m b s) 0 := by
  obtain ⟨i,di⟩ := marginalFormula H (Ioc_subset_Icc_self hb) hs ps
  obtain ⟨j,dj⟩ := marginalFormula H (Ioc_subset_Icc_self hb) (hs.trans ht) pt
  rw [di.deriv,dj.deriv]
  let c := 2*(t-s)*share b (F 0)
  have h := strictIntegral (j.sub i) (H.first.const_mul c)
    (H.positive.mono fun _ e => centeredDrop H hb.1 hm hs ht e)
  change (∫ z, D F g m b t z-D F g m b s z ∂μ) < ∫ z, c*z ∂μ at h
  rw [integral_sub j i,integral_const_mul,H.centered,mul_zero] at h
  exact sub_neg.mp h

lemma marginalAffine (H : Shape μ F g K) (hb : b ∈ Icc (0:ℝ) 1)
    (hs : 0 < s) (ps : feasible μ m s) :
    deriv (U μ F m b s) 0 =
      (1-b)*(m-1/2)+b*deriv (U μ F m 1 s) 0 := by
  have i := marginalFormula H hb hs ps
  have j := marginalFormula H (show (1:ℝ) ∈ Icc (0:ℝ) 1 by constructor <;> norm_num) hs ps
  rw [i.2.deriv,j.2.deriv]
  have k : Integrable (fun z => (m-1/2)+s*z) μ := (integrable_const (μ := μ) (m-1/2)).add (H.first.const_mul s)
  calc
    _ = ∫ z, (1-b)*((m-1/2)+s*z) + b*D F g m 1 s z ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      unfold D share
      ring
    _ = _ := by
      rw [integral_add (k.const_mul (1-b)) (j.1.const_mul b),integral_const_mul,
        integral_const_mul,integral_add (integrable_const _) (H.first.const_mul s),
        integral_const_mul,H.centered]
      simp

theorem stability (H : Shape μ F g K) (hm : m ∈ Ioo (0:ℝ) (1/2))
    {c : ℝ} (hb : b ∈ Icc (0:ℝ) 1) (bc : b < c) (hc : c ≤ 1)
    (hs : 0 < s) (ht : 0 < t) (ps : feasible μ m s) (pt : feasible μ m t)
    (old : deriv (U μ F m b s) 0 = 0) :
    0 < deriv (U μ F m c s) 0 ∧ (deriv (U μ F m c t) 0 = 0 → s < t) := by
  have cp := hb.1.trans_lt bc
  have rise : 0 < deriv (U μ F m c s) 0 := by
    rw [marginalAffine H hb hs ps] at old
    rw [marginalAffine H ⟨cp.le,hc⟩ hs ps]
    have h : 0 < deriv (U μ F m 1 s) 0 - (m-1/2) := by
      by_contra! a
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hb.1 a, hm.2]
    nlinarith [mul_pos (sub_pos.mpr bc) h]
  refine ⟨rise,fun new => ?_⟩
  rcases lt_trichotomy s t with lt|eq|gt
  · exact lt
  · rw [eq] at rise; linarith
  · have z := marginalFalls H ⟨cp,hc⟩ ⟨hm.1,by linarith [hm.2]⟩ ht gt pt ps
    linarith

end PriceTheory
