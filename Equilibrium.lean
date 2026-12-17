import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FunProp
import Mathlib.Data.Real.Sqrt

open Set Filter Topology MeasureTheory
noncomputable section
namespace PriceTheory
set_option autoImplicit false
set_option maxHeartbeats 1200000

def rev (p : ℝ) := p * (1-p)
def floorP (b : ℝ) := (1-Real.sqrt (2*b/(1+b)))/2
def bench (b : ℝ) := (1-b)/8
def share (b t : ℝ) := (1-b)/2+b*(1-t)
def curve (b p : ℝ) := 1-(1-b)/(8*b)*(1/rev p-4)
def distFn (b p : ℝ) :=
  if p < floorP b then 0 else if p ≤ 1/2 then curve b p else 1

lemma revMax (p : ℝ) : rev p ≤ 1/4 := by
  unfold rev
  nlinarith [sq_nonneg (p-1/2)]
lemma revPos {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : 0 < rev p :=
  mul_pos hp.1 (sub_pos.mpr hp.2)
lemma increasing {p q : ℝ} (lt : p < q) (h : q ≤ 1/2) : rev p < rev q := by
  unfold rev
  nlinarith [mul_pos (sub_pos.mpr lt) (show 0 < 1-q-p by linarith)]

variable {b : ℝ}
lemma lower (hb : b ∈ Ioo (0:ℝ) 1) :
    0 < floorP b ∧ floorP b < 1/2 ∧ rev (floorP b) * share b 0 = bench b := by
  obtain ⟨h,k⟩ := hb
  have d : 0 < 1+b := by linarith
  have lt : 2*b/(1+b) < 1 := (div_lt_one d).mpr (by linarith)
  have pos : 0 < 2*b/(1+b) := by positivity
  have sq := Real.sq_sqrt pos.le
  have hp := Real.sqrt_pos.2 pos
  unfold floorP rev share bench
  refine ⟨by nlinarith, by linarith, ?_⟩
  field_simp at sq
  linarith

lemma indiff (hb : b ∈ Ioo (0:ℝ) 1) {p : ℝ} (hp : 0 < rev p) :
    rev p * share b (curve b p) = bench b := by
  have := hb.1
  unfold curve share bench
  field_simp
  ring

lemma sdec (hb : 0 < b) : StrictAnti (share b) := by
  intro x y h
  unfold share
  nlinarith

lemma endpoints (hb : b ∈ Ioo (0:ℝ) 1) :
    curve b (floorP b) = 0 ∧ curve b (1/2) = 1 := by
  obtain ⟨l,u,e⟩ := lower hb
  have hp := revPos (show floorP b ∈ Ioo (0:ℝ) 1 from ⟨l,by linarith⟩)
  exact ⟨(sdec hb.1).injective (mul_left_cancel₀ hp.ne' ((indiff hb hp).trans e.symm)),
    by norm_num [curve, rev]⟩

lemma onBand (hb : b ∈ Ioo (0:ℝ) 1) {p : ℝ}
    (hp : p ∈ Icc (floorP b) (1/2)) : 0 < rev p := by
  exact revPos ⟨lt_of_lt_of_le (lower hb).1 hp.1, by linarith [hp.2]⟩

lemma rising (hb : b ∈ Ioo (0:ℝ) 1) :
    StrictMonoOn (curve b) (Icc (floorP b) (1/2)) := by
  intro x hx y hy hxy
  have h : 0 < (1-b)/(8*b) := div_pos (sub_pos.mpr hb.2) (mul_pos (by norm_num) hb.1)
  have ht := one_div_lt_one_div_of_lt (onBand hb hx) (increasing hxy hy.2)
  unfold curve
  nlinarith

-- L p and F p denote mass strictly below and weakly below p respectively.
-- The rank condition is the quantile form of the mixed best-response condition:
-- each interior rank has a representative best reply (including split ties).
structure NoDeviation (b : ℝ) (L F : ℝ → ℝ) (v : ℝ) : Prop where
  bounds : ∀ p ∈ Icc (0:ℝ) 1, 0 ≤ L p ∧ L p ≤ F p ∧ F p ≤ 1
  order : ∀ x y : ℝ, x ∈ Icc (0:ℝ) 1 → y ∈ Icc (0:ℝ) 1 → x < y → F x ≤ L y
  ends : L 0 = 0 ∧ F 1 = 1
  dev : ∀ p ∈ Icc (0:ℝ) 1, rev p * share b ((L p + F p)/2) ≤ v
structure Eqm (b : ℝ) (L F : ℝ → ℝ) (v : ℝ) : Prop extends NoDeviation b L F v where
  rank : ∀ t ∈ Ioo (0:ℝ) 1, ∃ p ∈ Icc (0:ℝ) 1,
    L p ≤ t ∧ t ≤ F p ∧ rev p * share b ((L p + F p)/2) = v

variable {L F : ℝ → ℝ} {v : ℝ}

lemma lowerValue (hb : b ∈ Icc (0:ℝ) 1) (E : NoDeviation b L F v) : bench b ≤ v := by
  have h : (1/2:ℝ) ∈ Icc (0:ℝ) 1 := by constructor <;> norm_num
  obtain ⟨_,le,u⟩ := E.bounds _ h
  have r := E.dev _ h
  unfold rev share at r
  unfold bench
  nlinarith [mul_nonneg hb.1 (show 0 ≤ 1-(L (1/2)+F (1/2))/2 by linarith)]

lemma noJump (hb : 0 < b) (E : NoDeviation b L F v) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (opt : rev p * share b ((L p + F p)/2) = v) : L p = F p := by
  have h : rev p * share b (L p) ≤ v := by
    have lim : Continuous (fun q => rev q * share b (L p)) := by unfold rev; fun_prop
    apply le_of_tendsto (lim.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] p ≤ 𝓝 p))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp.1)] with q hq hq0
    have q0 : 0 < q := hq0
    have qp : q < p := hq
    have qm : q ∈ Icc (0:ℝ) 1 := ⟨q0.le,(qp.trans hp.2).le⟩
    have ord := E.order q p qm (Ioo_subset_Icc_self hp) qp
    exact le_trans (mul_le_mul_of_nonneg_left ((sdec hb).antitone
      (show (L q+F q)/2 ≤ L p by linarith [(E.bounds q qm).2.1]))
      (revPos ⟨q0,qp.trans hp.2⟩).le) (E.dev q qm)
  apply le_antisymm (E.bounds p (Ioo_subset_Icc_self hp)).2.1
  by_contra! lt
  exact (not_lt_of_ge h) (opt ▸ mul_lt_mul_of_pos_left ((sdec hb)
    (show L p < (L p+F p)/2 by linarith)) (revPos hp))

lemma bandEq {x : ℝ} (hx : x ∈ Icc (floorP b) (1/2)) :
    distFn b x = curve b x := by
  simp only [distFn, if_neg (not_lt.mpr hx.1), if_pos hx.2]

theorem equilibriumExists (hb : b ∈ Ioo (0:ℝ) 1) :
    Eqm b (distFn b) (distFn b) (bench b) := by
  obtain ⟨l,u,e⟩ := lower hb
  obtain ⟨el,eu⟩ := endpoints hb
  have m := (rising hb).monotoneOn
  have bounds : ∀ x, 0 ≤ distFn b x ∧ distFn b x ≤ 1 := by
    intro x
    by_cases a : x < floorP b
    · simp [distFn,a]
    by_cases c : x ≤ 1/2
    · have d : x ∈ Icc (floorP b) (1/2) := ⟨le_of_not_gt a,c⟩
      rw [bandEq d]
      exact ⟨el ▸ m (left_mem_Icc.mpr u.le) d d.1,eu ▸ m d (right_mem_Icc.mpr u.le) c⟩
    simp only [distFn,if_neg a,if_neg c]; norm_num
  refine ⟨⟨fun x _ => ⟨(bounds x).1,le_rfl,(bounds x).2⟩,?_,?_,?_⟩,?_⟩
  · intro x y _ _ h
    by_cases a : x < floorP b
    · simpa [distFn,a] using (bounds y).1
    have d := le_of_not_gt a
    have f := d.trans h.le
    by_cases c : y ≤ 1/2
    · rw [bandEq ⟨d,h.le.trans c⟩,bandEq ⟨f,c⟩]
      exact m ⟨d,h.le.trans c⟩ ⟨f,c⟩ h.le
    rw [show distFn b y = 1 by simp only [distFn,if_neg (not_lt.mpr f),if_neg c]]
    exact (bounds x).2
  · simp [distFn,l,show ¬(1:ℝ) < floorP b by linarith]
    norm_num
  · intro p _
    rw [add_self_div_two]
    by_cases a : p < floorP b
    · rw [show distFn b p = 0 by simp [distFn,a],← e]
      exact mul_le_mul_of_nonneg_right (increasing a u.le).le
        (by unfold share; linarith [hb.1])
    by_cases c : p ≤ 1/2
    · have d : p ∈ Icc (floorP b) (1/2) := ⟨le_of_not_gt a,c⟩
      rw [bandEq d,indiff hb (onBand hb d)]
    rw [show distFn b p = 1 by simp only [distFn,if_neg a,if_neg c]]
    unfold share bench
    nlinarith [mul_nonneg (sub_nonneg.mpr (revMax p)) (sub_nonneg.mpr hb.2.le)]
  · intro t ht
    have cont : ContinuousOn (curve b) (Icc (floorP b) (1/2)) := by
      intro x hx
      have hn : rev x ≠ 0 := (onBand hb hx).ne'
      apply ContinuousAt.continuousWithinAt
      unfold curve
      have cr : ContinuousAt rev x := by unfold rev; fun_prop
      exact continuousAt_const.sub (continuousAt_const.mul ((continuousAt_const.div cr hn).sub continuousAt_const))
    obtain ⟨p,hp,he⟩ := intermediate_value_Icc u.le cont
      (show t ∈ Icc (curve b (floorP b)) (curve b (1/2)) by
        rw [el,eu]; exact Ioo_subset_Icc_self ht)
    refine ⟨p,⟨l.le.trans hp.1,by linarith [hp.2]⟩,?_⟩
    rw [bandEq hp,add_self_div_two]
    exact ⟨he.le,he.ge,indiff hb (onBand hb hp)⟩

lemma optimalRank (hb : 0 < b) (E : Eqm b L F v) (hv : 0 < v)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ p ∈ Ioo (0:ℝ) 1, L p = t ∧ F p = t ∧ rev p * share b t = v := by
  obtain ⟨p,⟨l,u⟩,a,c,e⟩ := E.rank t ht
  have hp : p ∈ Ioo (0:ℝ) 1 := by
    rcases l.eq_or_lt with h|h
    · rw [← h] at e; simp [rev] at e; linarith
    rcases u.eq_or_lt with j|j
    · rw [j] at e; simp [rev] at e; linarith
    exact ⟨h,j⟩
  have f := noJump hb E.toNoDeviation hp e
  have g : L p = t := by linarith
  have k : F p = t := by linarith
  rw [g,k,add_self_div_two] at e
  exact ⟨p,hp,g,k,e⟩

theorem equilibriumValue (hb : 0 < b) (hu : b ≤ 1) (E : Eqm b L F v) :
    v = bench b := by
  apply le_antisymm _ (lowerValue ⟨hb.le,hu⟩ E.toNoDeviation)
  by_contra! lt
  have pos : 0 < v := by unfold bench at lt; linarith
  let t := max (1/2) (1-(v-bench b))
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith)⟩
  obtain ⟨p,_,_,_,e⟩ := optimalRank hb E pos ht
  have le : v ≤ 1/4 * share b t := e ▸ mul_le_mul_of_nonneg_right (revMax p)
    (by unfold share; nlinarith [ht.2])
  have sub : 1-(v-bench b) ≤ t := le_max_right _ _
  unfold share at le
  unfold bench at *
  nlinarith [ht.2]

lemma compareCDF {A B : ℝ → ℝ} (hb : b ∈ Ioo (0:ℝ) 1)
    (E : Eqm b L F v) (D : Eqm b A B v) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    F x ≤ B x := by
  have ev := equilibriumValue hb.1 hb.2.le E
  have pos : 0 < v := by rw [ev]; unfold bench; linarith [hb.2]
  by_contra! lt
  obtain ⟨t,ht,tf⟩ := exists_between lt
  obtain ⟨p,hp,pl,pf,e⟩ := optimalRank hb.1 E pos
    (show t ∈ Ioo (0:ℝ) 1 from ⟨lt_of_le_of_lt
      ((D.bounds x hx).1.trans (D.bounds x hx).2.1) ht,tf.trans_le (E.bounds x hx).2.2⟩)
  have px : p ≤ x := by
    by_contra! h
    linarith [E.order x p hx (Ioo_subset_Icc_self hp) h]
  have pb : B p ≤ B x := by
    rcases px.eq_or_lt with rfl|h
    · exact le_rfl
    exact (D.order p x (Ioo_subset_Icc_self hp) hx h).trans (D.bounds x hx).2.1
  have hlt : (A p+B p)/2 < t := by
    linarith [(D.bounds p (Ioo_subset_Icc_self hp)).2.1]
  exact (not_lt_of_ge (D.dev p (Ioo_subset_Icc_self hp)))
    (e ▸ mul_lt_mul_of_pos_left (sdec hb.1 hlt) (revPos hp))

theorem equilibriumUnique (hb : b ∈ Ioo (0:ℝ) 1) (E : Eqm b L F v) :
    v = bench b ∧ ∀ x ∈ Icc (0:ℝ) 1, F x = distFn b x ∧ L x = F x := by
  have ev := equilibriumValue hb.1 hb.2.le E
  have D := equilibriumExists hb
  rw [← ev] at D
  refine ⟨ev,fun x hx => ⟨le_antisymm (compareCDF hb E D hx) (compareCDF hb D E hx),?_⟩⟩
  obtain ⟨l,m,u⟩ := E.bounds x hx
  apply le_antisymm m
  by_contra! h
  obtain ⟨t,a,c⟩ := exists_between h
  have pos : 0 < v := by rw [ev]; unfold bench; linarith [hb.2]
  obtain ⟨p,hp,pl,pf,_⟩ := optimalRank hb.1 E pos
    (show t ∈ Ioo (0:ℝ) 1 from ⟨l.trans_lt a,c.trans_le u⟩)
  rcases lt_trichotomy p x with q|rfl|q
  · linarith [E.order p x (Ioo_subset_Icc_self hp) hx q]
  · linarith
  · linarith [E.order x p hx (Ioo_subset_Icc_self hp) q]

theorem monopolyOnly (E : Eqm 0 L F v) :
    v = 1/8 ∧ ∀ t ∈ Ioo (0:ℝ) 1, L (1/2) ≤ t ∧ t ≤ F (1/2) := by
  have lo := lowerValue (by constructor <;> norm_num) E.toNoDeviation
  unfold bench at lo
  have aux : ∀ t ∈ Ioo (0:ℝ) 1, v = 1/8 ∧ L (1/2) ≤ t ∧ t ≤ F (1/2) := by
    intro t ht
    obtain ⟨p,_,a,c,e⟩ := E.rank t ht
    unfold rev share at e
    have h : p = 1/2 := by nlinarith [sq_nonneg (p-1/2)]
    subst p
    exact ⟨by linarith,a,c⟩
  exact ⟨(aux (1/2) (by constructor <;> norm_num)).1,fun t ht => (aux t ht).2⟩

theorem bertrandOnly (E : Eqm 1 L F v) : v = 0 ∧ F 0 = 1 := by
  have ev := equilibriumValue (by norm_num) le_rfl E
  norm_num [bench] at ev
  refine ⟨ev,?_⟩
  have aux : ∀ p ∈ Icc (0:ℝ) 1, 0 < p → L p = 1 := by
    intro p hp h
    have q : p/2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith [hp.2]⟩
    have le := Ioo_subset_Icc_self q
    have d := E.dev _ le
    have m := E.order _ _ le hp (by linarith)
    unfold share at d
    obtain ⟨_,a,c⟩ := E.bounds _ hp
    nlinarith [revPos q, (E.bounds _ le).2.1,
      mul_le_mul_of_nonneg_left (E.bounds _ le).2.1 (revPos q).le,
      mul_le_mul_of_nonneg_left m (revPos q).le]
  apply le_antisymm (E.bounds 0 ⟨le_rfl,by norm_num⟩).2.2
  by_contra! lt
  obtain ⟨t,a,c⟩ := exists_between lt
  have z := E.bounds 0 ⟨le_rfl,by norm_num⟩
  obtain ⟨p,hp,l,u,_⟩ := E.rank t ⟨by linarith [z.1,z.2.1],c⟩
  rcases hp.1.eq_or_lt with e|e
  · rw [← e] at u; linarith
  · linarith [aux p hp e]

def atomL (k x : ℝ) : ℝ := if k < x then 1 else 0
def atomF (k x : ℝ) : ℝ := if k ≤ x then 1 else 0

lemma pureEq {k : ℝ} (hk : k ∈ Icc (0:ℝ) 1)
    (h : ∀ p ∈ Icc (0:ℝ) 1, rev p * share b ((atomL k p + atomF k p)/2) ≤ rev k / 2) :
    Eqm b (atomL k) (atomF k) (rev k/2) := by
  refine ⟨⟨?_,?_,?_,h⟩,?_⟩
  · intro p _
    unfold atomL atomF
    split_ifs <;> constructor <;> norm_num
    all_goals linarith
  · intro p q _ _ e
    unfold atomL atomF
    split_ifs <;> linarith
  · simp [atomL,atomF,not_lt.mpr hk.1,hk.2]
  · intro t ht
    refine ⟨k,hk,?_,?_,?_⟩
    · simpa [atomL] using ht.1.le
    · simpa [atomF] using ht.2.le
    · simp only [atomL,atomF,lt_self_iff_false,if_false,le_refl,if_true,share]; ring

theorem monopolyExists : Eqm 0 (atomL (1/2)) (atomF (1/2)) (rev (1/2)/2) := by
  apply pureEq (by constructor <;> norm_num)
  intro p _
  unfold share rev
  nlinarith [sq_nonneg (p-1/2)]

theorem bertrandExists : Eqm 1 (atomL 0) (atomF 0) (rev 0/2) := by
  apply pureEq (by constructor <;> norm_num)
  intro p hp
  rcases hp.1.eq_or_lt with h|h
  · rw [← h]; norm_num [rev]
  · norm_num [atomL,atomF,h,h.le,rev,share]

end PriceTheory
