import Pressure

open Set Filter Topology MeasureTheory
noncomputable section
namespace PriceTheory
set_option autoImplicit false
set_option maxHeartbeats 1200000

def direct (x y : ℝ) := |x-y| * (x+y)/4

theorem directIdentity (x y : ℝ) :
    (((x^2+y^2)/2 - min x y ^ 2)/2) = direct x y := by
  unfold direct
  rcases le_total x y with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

def value (m s : ℝ) (z : ℝ × ℝ) := direct (m+s*z.1) (m+s*z.2)
def gap (z : ℝ × ℝ) := |z.1-z.2|
def benefit (μ : Measure ℝ) (m s : ℝ) := ∫ z, value m s z ∂μ.prod μ

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {m s t : ℝ}

lemma gapPositive [NoAtoms μ] (p : feasible μ m s) (hs : 0 < s) :
    0 < ∫ z, gap z ∂μ.prod μ := by
  have h₁ : ∀ᵐ z ∂μ.prod μ, m+s*z.1 ∈ Icc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae p
  have h₂ : ∀ᵐ z ∂μ.prod μ, m+s*z.2 ∈ Icc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae p
  have gi : Integrable gap (μ.prod μ) := by
    apply Integrable.of_bound (C := 1/s)
    · unfold gap; apply Measurable.aestronglyMeasurable; fun_prop
    filter_upwards [h₁,h₂] with z h k
    rw [Real.norm_eq_abs,gap,abs_abs,abs_le,← neg_div]
    exact ⟨(div_le_iff₀ hs).mpr (by linarith [h.1,k.2]),
      (le_div_iff₀ hs).mpr (by linarith [h.2,k.1])⟩
  have nt : ∀ᵐ z ∂μ.prod μ, z.1 ≠ z.2 := by
    rw [ae_iff]
    simp only [not_not]
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    have eq : ∀ x : ℝ, Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {x} := by
      intro x; ext y; simp [eq_comm]
    simp [eq]
  have h := strictIntegral (integrable_const (μ := μ.prod μ) (0:ℝ)) gi
    (nt.mono fun _ e => abs_pos.mpr (sub_ne_zero.mpr e))
  simpa using h

def welfare (b n q : ℝ) := (1-(1-b)*n-b*q)/2

theorem directMarginal (b n q : ℝ) :
    HasDerivAt (fun x => welfare x n q) ((n-q)/2) b := by
  have c := hasDerivAt_const b (1:ℝ)
  have x := hasDerivAt_id' b
  convert ((c.sub ((c.sub x).mul_const n)).sub (x.mul_const q)).div_const 2 using 1
  ring

theorem allocation (a b n u q v : ℝ) :
    (welfare b n q-welfare a n q + (welfare b u v-welfare a u v))/2 =
    (b-a)/4*((n-q)+(u-v)) := by unfold welfare; ring

theorem response (a b n u q v : ℝ) :
    (welfare a u v-welfare a n q+(welfare b u v-welfare b n q))/2 =
    -1/2*((1-(a+b)/2)*(u-n)+(a+b)/2*(v-q)) := by unfold welfare; ring

theorem decomposition (a b n u q v : ℝ) :
    welfare b u v-welfare a n q =
    (b-a)/4*((n-q)+(u-v)) - 1/2*((1-(a+b)/2)*(u-n)+(a+b)/2*(v-q)) := by
  unfold welfare
  ring

theorem surplusDecomposition (a b n u q v : ℝ) :
    ((1-b)*u+b*v)-((1-a)*n+a*q) =
    (b-a)/2*(q-n+(v-u)) + (1-(a+b)/2)*(u-n)+(a+b)/2*(v-q) := by ring

theorem dispersionAccounting (x y xx yy xy : ℝ) :
    let temporal := (xx+yy+2*xy)/4-((x+y)/2)^2
    let between := (xx+yy-2*xy)/4
    (xx+yy)/2-((x+y)/2)^2 = temporal+between ∧
    temporal-between = xy-x*y-(x-y)^2/4 := by
  dsimp
  constructor <;> ring

end PriceTheory
