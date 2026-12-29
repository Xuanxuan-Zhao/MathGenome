import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.C04_SINGULAR_LIMIT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Set Filter Real
open scoped Topology
namespace JointExpansions.AN15.SingularLimit

private lemma denom {ε : ℝ} (h : 0 < ε) : 0 < 1 - exp (-1 / ε) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) h))

private noncomputable def slopeFn (a b ε x : ℝ) :=
  (a - b) * ((exp (-x / ε) * (-1 / ε)) / (1 - exp (-1 / ε)))

private lemma dProfile (a b ε x : ℝ) :
    HasDerivAt (profile a b ε) (slopeFn a b ε x) x := by
  exact ((((((hasDerivAt_id' x).neg.div_const ε).exp.sub_const
    (exp (-1 / ε))).div_const (1 - exp (-1 / ε))).const_mul (a - b)).const_add b)

private lemma dSlope (a b ε x : ℝ) :
    HasDerivAt (slopeFn a b ε) (slopeFn a b ε x * (-1 / ε)) x := by
  unfold slopeFn
  convert (((((hasDerivAt_id' x).neg.div_const ε).exp.mul_const
    (-1 / ε)).div_const (1 - exp (-1 / ε))).const_mul (a - b)) using 1
  simp only [Pi.neg_apply]
  ring

private lemma solution (a b : ℝ) {ε : ℝ} (h : 0 < ε) :
    Solves a b ε (profile a b ε) := by
  refine ⟨(show Continuous (profile a b ε) from continuous_iff_continuousAt.mpr
    fun x => (dProfile a b ε x).continuousAt).continuousOn, ?_, ?_, ?_⟩
  · simp [profile, div_self (denom h).ne']
  · simp [profile]
  · intro x _
    refine ⟨(dProfile a b ε x).differentiableAt, ?_⟩
    rw [show deriv (profile a b ε) = slopeFn a b ε from
      funext fun t => (dProfile a b ε t).deriv]
    refine ⟨(dSlope a b ε x).differentiableAt, ?_⟩
    rw [(dSlope a b ε x).deriv]
    field_simp
    ring

private lemma flat {f : ℝ → ℝ} {u v : ℝ} (hu : u ≤ v)
    (hc : ContinuousOn f (Icc u v))
    (hd : ∀ x ∈ Ioo u v, HasDerivAt f 0 x) : f u = f v := by
  rcases hu.eq_or_lt with rfl | h
  · rfl
  obtain ⟨x, _, hx⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) h hc hd
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp hx.symm).resolve_right
    (sub_pos.mpr h).ne')).symm

private lemma weighted {a b ε : ℝ} {y : ℝ → ℝ} (h : 0 < ε) (hy : Solves a b ε y)
    {x t : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv y x * exp (x / ε) = deriv y t * exp (t / ε) := by
  let f := fun z => deriv y z * exp (z / ε)
  have hd : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt f 0 z := by
    intro z hz
    obtain ⟨_, hp, he⟩ := hy.2.2.2 z hz
    convert hp.hasDerivAt.mul ((hasDerivAt_id' z).div_const ε).exp using 1
    field_simp
    linear_combination -exp (z / ε) * he
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (f := f) (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) hx ht


private lemma unique {a b ε : ℝ} {y z : ℝ → ℝ} (h : 0 < ε)
    (hy : Solves a b ε y) (hz : Solves a b ε z) : EqOn y z (Icc 0 1) := by
  have hc := hy.1.sub hz.1
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (y - z) (deriv y x - deriv z x) x :=
    fun x hx => (hy.2.2.2 x hx).1.hasDerivAt.sub (hz.2.2.2 x hx).1.hasDerivAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_zero (f' := fun x => deriv y x - deriv z x)
    zero_lt_one hc (by simp [hy.2.1, hz.2.1, hy.2.2.1, hz.2.2.1]) hd
  intro x hx
  have hh := flat hx.1 (hc.mono (Icc_subset_Icc le_rfl hx.2)) (by
    intro u hu
    have hu' : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, hu.2.trans_le hx.2⟩
    have eq := weighted h hy hu' ht
    rw [sub_eq_zero.mp he, ← weighted h hz hu' ht] at eq
    simpa [mul_right_cancel₀ (exp_pos _).ne' eq] using hd u hu')
  simpa [hy.2.1, hz.2.1, sub_eq_zero] using hh.symm

private lemma decay {δ : ℝ} (h : 0 < δ) :
    Tendsto (fun ε => exp (-δ / ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa only [Function.comp_def, div_eq_mul_inv, neg_mul] using
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_inv_nhdsGT_zero.const_mul_atTop h))

private lemma estimate (a b : ℝ) {δ ε x : ℝ} (h : 0 < ε) (hx : x ∈ Icc δ 1) :
    |profile a b ε x - b| ≤ |a - b| * (exp (-δ / ε) / (1 - exp (-1 / ε))) := by
  have hn : 0 ≤ exp (-x / ε) - exp (-1 / ε) :=
    sub_nonneg.mpr (exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hx.2) h.le))
  rw [profile, add_sub_cancel_left, abs_mul, abs_of_nonneg (div_nonneg hn (denom h).le)]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    ((sub_le_self _ (exp_pos _).le).trans
      (exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hx.1) h.le)))
    (denom h).le) (abs_nonneg _)

private lemma scaled (a b : ℝ) {ε : ℝ} (h : 0 < ε) :
    ε * deriv (profile a b ε) 0 = (b - a) / (1 - exp (-1 / ε)) := by
  rw [(dProfile a b ε 0).deriv, slopeFn, neg_zero, zero_div, exp_zero]
  have hn := (denom h).ne'
  field_simp
  ring

theorem singularLimit : statement := by
  intro a b
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hd : Tendsto (fun ε => 1 - exp (-1 / ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using (decay zero_lt_one).const_sub 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ε h
    have sol := solution a b h.1
    refine ⟨sol, fun _ hy => unique h.1 hy sol, ?_, by rw [sol.2.1], scaled a b h.1⟩
    intro eq x
    simp [profile, eq]
  · refine ⟨⟨continuousOn_const, rfl, fun x _ => hasDerivAt_const x b⟩, ?_⟩
    intro y hy x hx
    exact (flat hx.2 (hy.1.mono fun _ hz => ⟨hx.1.trans_le hz.1, hz.2⟩)
      fun z hz => hy.2.2 z ⟨hx.1.trans hz.1, hz.2⟩).trans hy.2.1
  · intro δ hδ
    refine ⟨fun _ h _ hx => estimate a b h.1 hx, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
    have lim : Tendsto (fun ε => |a - b| * (exp (-δ / ε) / (1 - exp (-1 / ε))))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using ((decay hδ.1).div hd one_ne_zero).const_mul |a - b|
    intro r hr
    filter_upwards [hp, lim.eventually (gt_mem_nhds hr)] with ε hε he
    intro x hx
    rw [dist_comm, Real.dist_eq]
    exact (estimate a b hε hx).trans_lt he
  · intro hab hu
    obtain ⟨ε, he, ht⟩ := (hp.and (Metric.tendstoUniformlyOn_iff.mp hu
      |a - b| (abs_pos.mpr (sub_ne_zero.mpr hab)))).exists
    have bad := ht 0 (left_mem_Icc.mpr zero_le_one)
    rw [dist_comm, Real.dist_eq, (solution a b he).2.1] at bad
    exact lt_irrefl _ bad
  · have lim : Tendsto (fun ε => (b - a) / (1 - exp (-1 / ε))) (𝓝[>] (0 : ℝ))
        (𝓝 (b - a)) := by
      have ht := (tendsto_const_nhds (x := b - a)).div hd one_ne_zero
      rw [div_one] at ht
      exact ht
    exact lim.congr' (hp.mono fun ε he => (scaled a b he).symm)
  · intro s _
    have lim := ((((decay zero_lt_one).const_sub (exp (-s))).div hd
      one_ne_zero).const_mul (a - b)).const_add b
    simp only [sub_zero, div_one] at lim
    apply lim.congr'
    filter_upwards [hp] with ε he
    rw [profile, neg_div, mul_div_cancel_left₀ _ he.ne']
    rfl

end JointExpansions.AN15.SingularLimit
