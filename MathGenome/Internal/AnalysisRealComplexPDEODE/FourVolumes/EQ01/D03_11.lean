import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.D03_11
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.FieldSimp
open Filter Set Real
open scoped Topology
namespace FourVolumes.EQ01.D03_11

private lemma denom {ε : ℝ} (h : 0 < ε) : 0 < 1 - exp (-1 / ε) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) h))

private lemma profile_ode (a b : ℝ) {ε : ℝ} (h : 0 < ε) (x : ℝ) :
    DifferentiableAt ℝ (profile a b ε) x ∧
    DifferentiableAt ℝ (deriv (profile a b ε)) x ∧
    ε * deriv (deriv (profile a b ε)) x + deriv (profile a b ε) x = 0 := by
  let D := 1 - exp (-1 / ε)
  have hd (x : ℝ) : HasDerivAt (fun y => exp (-y / ε)) (exp (-x / ε) * (-1 / ε)) x :=
    ((hasDerivAt_id' x).neg.div_const ε).exp
  have hp (x : ℝ) : HasDerivAt (profile a b ε)
      ((a-b) * ((exp (-x / ε) * (-1 / ε)) / D)) x :=
    ((((hd x).sub_const (exp (-1 / ε))).div_const D).const_mul (a-b)).const_add b
  have hp' : deriv (profile a b ε) = fun y => (a-b) * ((exp (-y / ε) * (-1 / ε)) / D) :=
    funext fun y => (hp y).deriv
  have h2 := (((hd x).mul_const (-1 / ε)).div_const D).const_mul (a-b)
  refine ⟨(hp x).differentiableAt, hp'.symm ▸ h2.differentiableAt, ?_⟩
  rw [hp', h2.deriv]
  field_simp
  ring

private lemma solves_profile (a b : ℝ) {ε : ℝ} (h : 0 < ε) :
    Solves a b ε (profile a b ε) := by
  refine ⟨fun x _ => (profile_ode a b h x).1.continuousAt.continuousWithinAt, ?_, ?_, ?_⟩
  · simp [profile, div_self (denom h).ne']
  · simp [profile]
  exact fun x _ => profile_ode a b h x

private lemma unique {a b ε : ℝ} (he : 0 < ε) {u v : ℝ → ℝ}
    (hu : Solves a b ε u) (hv : Solves a b ε v) : EqOn u v (Icc 0 1) := by
  let w := fun x => u x - v x
  let d := fun x => deriv u x - deriv v x
  have hw : ContinuousOn w (Icc 0 1) := hu.1.sub hv.1
  have h0 : w 0 = 0 := by simp [w, hu.2.1, hv.2.1]
  have h1 : w 1 = 0 := by simp [w, hu.2.2.1, hv.2.2.1]
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt w (d x) x := fun x hx =>
    (hu.2.2.2 x hx).1.hasDerivAt.sub (hv.2.2.2 x hx).1.hasDerivAt
  obtain ⟨c, hc, dc⟩ := exists_hasDerivAt_eq_zero zero_lt_one hw (h0.trans h1.symm) hd
  let g := fun x => d x * exp (x / ε)
  have hg (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt g 0 x := by
    obtain ⟨_, du, eu⟩ := hu.2.2.2 x hx
    obtain ⟨_, dv, ev⟩ := hv.2.2.2 x hx
    have hd' := (du.hasDerivAt.sub dv.hasDerivAt).mul ((hasDerivAt_id' x).div_const ε).exp
    convert hd' using 1
    dsimp
    field_simp
    linear_combination -exp (x / ε) * eu + exp (x / ε) * ev
  have dz (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : d x = 0 := by
    have eq := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (f := g) (fun y hy => (hg y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hg y hy).deriv) hx hc
    simpa [g, dc, Real.exp_ne_zero] using eq
  intro x hx
  apply sub_eq_zero.mp
  change w x = 0
  rcases hx.1.eq_or_lt with h | h
  · exact h ▸ h0
  have sub : Icc 0 x ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hx.2
  obtain ⟨y, hy, eq⟩ := exists_hasDerivAt_eq_slope w d h (hw.mono sub)
    (fun y hy => hd y ⟨hy.1, hy.2.trans_le hx.2⟩)
  rw [dz y ⟨hy.1, hy.2.trans_le hx.2⟩, h0, sub_zero, sub_zero] at eq
  exact (div_eq_zero_iff.mp eq.symm).resolve_right h.ne'

private lemma approx_bound (a b : ℝ) {ε x : ℝ} (he : 0 < ε) (hx : 0 ≤ x) :
    |profile a b ε x - (b + (a-b) * exp (-x / ε))| ≤
      |a-b| * exp (-1 / ε) / (1 - exp (-1 / ε)) := by
  have h := denom he
  have hx' : exp (-x / ε) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) he.le)
  have eq : profile a b ε x - (b + (a-b) * exp (-x / ε)) =
      -((a-b) * exp (-1 / ε) / (1 - exp (-1 / ε))) * (1 - exp (-x / ε)) := by
    unfold profile
    generalize exp (-1 / ε) = q at h ⊢
    field_simp [h.ne']
    ring
  rw [eq, abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (exp_pos _), abs_of_pos h,
    abs_of_nonneg (sub_nonneg.mpr hx')]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (exp_pos _).le)

private lemma outer_bound (a b : ℝ) {ε δ x : ℝ} (he : 0 < ε) (hδ : 0 < δ)
    (hx : x ∈ Icc δ 1) : |profile a b ε x - b| ≤ |a-b| * exp (-δ / ε) := by
  have h := denom he
  have h1 : exp (-1 / ε) ≤ exp (-x / ε) :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hx.2) he.le)
  have h2 : exp (-x / ε) ≤ exp (-δ / ε) :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hx.1) he.le)
  have h3 : exp (-δ / ε) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) he.le)
  rw [profile, add_sub_cancel_left, abs_mul, abs_of_nonneg (div_nonneg (sub_nonneg.mpr h1) h.le)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [div_le_iff₀ h, mul_sub, mul_one]
  exact sub_le_sub h2 (mul_le_of_le_one_left (exp_pos _).le h3)

private lemma decay {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε => exp (-δ / ε)) (𝓝[>] 0) (𝓝 0) := by
  simpa [Function.comp_def, div_eq_mul_inv] using
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop hδ))

private lemma outer (a b δ : ℝ) (hδ : 0 < δ) :
    TendstoUniformlyOn (profile a b) (fun _ => b) (𝓝[>] 0) (Icc δ 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  have ht := (decay hδ).const_mul |a-b|
  rw [mul_zero] at ht
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hη)] with ε he h
  intro x hx
  rw [dist_comm, Real.dist_eq]
  exact (outer_bound a b he hδ hx).trans_lt h

private lemma inner (a b r : ℝ) :
    Tendsto (fun ε => profile a b ε (ε*r)) (𝓝[>] 0) (𝓝 (b + (a-b) * exp (-r))) := by
  have ht := decay zero_lt_one
  have hc (x : ℝ) : Tendsto (fun _ : ℝ => x) (𝓝[>] 0) (𝓝 x) := tendsto_const_nhds
  have hl := (hc b).add ((((hc (exp (-r))).sub ht).div ((hc 1).sub ht)
    (by norm_num)).const_mul (a-b))
  simp only [sub_zero, div_one] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  have hp : 0 < ε := he
  have eq : -(ε*r) / ε = -r := by field_simp
  simp [profile, eq]

private lemma obstruction (a b : ℝ) (f : ℝ → ℝ)
    (hf : TendstoUniformlyOn (profile a b) f (𝓝[>] 0) (Icc 0 1)) : a = b := by
  have hc : ContinuousOn f (Icc 0 1) := hf.continuousOn (Eventually.frequently (by
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact (solves_profile a b he).1))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have ha : f 0 = a := by
    apply tendsto_nhds_unique (hf.tendsto_at h0)
    apply (tendsto_const_nhds (x := a)).congr'
    filter_upwards [self_mem_nhdsWithin] with ε he
    exact (solves_profile a b he).2.1.symm
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝[Icc 0 1] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds ?_, ?_⟩
    · exact tendsto_id
    · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with x hx hx'
      exact ⟨(show 0 < x from hx).le, (show x < 1 from hx').le⟩
  have ht : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := (hc 0 h0).tendsto.comp hi
  rw [ha] at ht
  apply tendsto_nhds_unique ht
  apply (tendsto_const_nhds (x := b)).congr'
  filter_upwards [self_mem_nhdsWithin, hi.eventually self_mem_nhdsWithin] with x hx hx'
  have xm : x ∈ Icc (0 : ℝ) 1 := hx'
  exact tendsto_nhds_unique ((outer a b x hx).tendsto_at (left_mem_Icc.mpr xm.2))
    (hf.tendsto_at xm)

theorem endpoint : endpointStatement := by
  intro a b
  refine ⟨?_, outer a b, fun r _ => inner a b r, obstruction a b⟩
  intro ε he
  exact ⟨profile_ode a b he, solves_profile a b he, fun _ hu => unique he hu (solves_profile a b he),
    fun _ hx => approx_bound a b he hx.1, fun _ hδ _ hx => outer_bound a b he hδ hx⟩

end FourVolumes.EQ01.D03_11
