import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.VectorInvariance
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.VectorRightInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section

open Filter Set Function MeasureTheory Bornology
open scoped Topology

namespace YeChenExp

open Specs.YeChenExp.VectorRightInverse
open Specs.YeChenExp.Base (planeArea)
open private weak_dbar_sub_univ weak_dbar_ae_rhs from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.VectorRightInverse

private theorem mark_ne_zero : normalizationMark ≠ 0 := by
  change ((2 * Real.pi : ℝ) : ℂ) * Complex.I ≠ 0
  exact mul_ne_zero (by exact_mod_cast (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0)
    Real.pi_ne_zero)) Complex.I_ne_zero

private theorem exp_mark_periodic (c : ℂ) : Periodic (f c) normalizationMark := by
  intro z
  change c * Complex.exp (z + ((2 * Real.pi : ℝ) : ℂ) * Complex.I) = c * Complex.exp z
  rw [Complex.exp_add]
  push_cast
  rw [Complex.exp_two_pi_mul_I, mul_one]

theorem invariant_coefficient_periodic :
    Specs.YeChenExp.VectorInvariance.invariant_coefficient_periodic_type := by
  intro param ν hν
  change (fun z => ν (z + normalizationMark)) =ᵐ[planeArea] (ν : ℂ → ℂ)
  have hν' : (fun z => Specs.YeChenExp.Field.pullback (f param) ν z) =ᵐ[planeArea] ν := hν
  have hshift : ∀ᵐ z ∂planeArea,
      Specs.YeChenExp.Field.pullback (f param) ν (z + normalizationMark) =
        ν (z + normalizationMark) :=
    (measurePreserving_add_right planeArea normalizationMark).quasiMeasurePreserving.ae hν'
  filter_upwards [hν', hshift] with z hz hz'
  simp only [Specs.YeChenExp.Field.pullback, (hasDerivAt_f _ _).deriv,
    exp_mark_periodic _ z] at hz hz'
  exact hz'.symm.trans hz

private theorem entire_of_equal_dbar {u v μ ν : ℂ → ℂ}
    (hu : Continuous u) (hv : Continuous v)
    (h₁ : HasWeakDbarOn univ u μ) (h₂ : HasWeakDbarOn univ v ν)
    (hμν : μ =ᵐ[planeArea] ν) : Differentiable ℂ (u - v) := by
  apply fun z => (Weyl.holomorphic_of_continuous (hu.sub hv).continuousOn
    (weak_dbar_ae_rhs (weak_dbar_sub_univ h₁ h₂) ?_)).2 z (mem_univ z)
  filter_upwards [hμν] with z hz
  simp [hz]

/-- Twice taking the divided difference at the origin reduces the subquadratic
growth case to Liouville's theorem. -/
private theorem affine_of_subquadratic {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hsmall : Tendsto (fun z => F z / z ^ 2) (cobounded ℂ) (𝓝 0)) :
    ∀ z : ℂ, F z = F 0 + dslope F 0 0 * z := by
  let d := dslope F 0
  let g := dslope d 0
  have hd : Differentiable ℂ d := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope univ_mem).mpr hF.differentiableOn)
  have hg : Differentiable ℂ g := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope univ_mem).mpr hd.differentiableOn)
  have hpoly (z : ℂ) : F z = F 0 + d 0 * z + g z * z ^ 2 := by
    have h₁ : z * d z = F z - F 0 := by
      simpa [d, smul_eq_mul] using sub_smul_dslope F 0 z
    have h₂ : z * g z = d z - d 0 := by
      simpa [g, smul_eq_mul] using sub_smul_dslope d 0 z
    linear_combination -h₁ - z * h₂
  have hi : Tendsto (fun z : ℂ => z⁻¹) (cobounded ℂ) (𝓝 0) := tendsto_inv₀_cobounded
  have hg₀ : Tendsto g (cobounded ℂ) (𝓝 0) := by
    have h := (hsmall.sub ((hi.pow 2).const_mul (F 0))).sub (hi.const_mul (d 0))
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
    rw [hpoly]
    field_simp
    ring
  intro z
  have hz := hg.apply_eq_of_tendsto_cocompact z
    (Metric.cobounded_eq_cocompact (α := ℂ) ▸ hg₀)
  simpa [hz, d] using hpoly z

private theorem quotient_bound_near_zero {G : ℂ → ℂ} {A δ : ℝ}
    (hG : G 0 = 0)
    (h : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ ≤ δ →
      ‖G w - G 0‖ ≤ A * (‖w‖ * (1 + |Real.log ‖w‖|))) :
    ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ δ → ‖G w / w‖ ≤ A * (1 + |Real.log ‖w‖|) := by
  intro w hw hwδ
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hw)]
  simpa [hG, mul_left_comm, mul_comm, mul_assoc] using h w (norm_pos_iff.mpr hw) hwδ

/-- Normalization makes the quotient estimates at the origin and at infinity
identical after inversion. The intervening closed annulus is compact. -/
private theorem vector_quotient_bound {R : BoundedCoefficient →ₗ[ℂ] VectorCoordinates}
    (hR : IsVectorRightInverse R) (ν : BoundedCoefficient)
    (hn : NormalizedVectorField (asVectorField (R ν))) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ w : ℂ, w ≠ 0 →
      ‖(R ν).1 w / w‖ ≤ A * (1 + |Real.log ‖w‖|) := by
  let V := asVectorField (R ν)
  let W := vectorInChart .reciprocal V
  have hf : Continuous V.finite := (hR.1 ν).1 .finite
  have hn₀ : V.finite 0 = 0 := hn.1
  have hW₀ : W 0 = 0 := by simpa [W, vectorInChart,
    Specs.YeChenExp.WeakData.vectorInChart] using hn.2.2
  have small (c : SphereChart) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ ≤ δ →
        ‖vectorInChart c V w - vectorInChart c V 0‖ ≤
          C * (‖w‖ * (1 + |Real.log ‖w‖|)) := by
    obtain ⟨C, δ, hC, hδ, h⟩ := hR.2 c (Metric.closedBall 0 1) (isCompact_closedBall ..)
    refine ⟨C * ‖ν‖, min δ 1, by positivity, lt_min hδ zero_lt_one, min_le_right .., ?_⟩
    intro w hw hwδ
    have hwK : w ∈ Metric.closedBall (0 : ℂ) 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hwδ.trans (min_le_right δ 1)
    simpa only [dist_zero_right] using h ν w 0 hwK
      (Metric.mem_closedBall_self zero_le_one) (by simpa using hw)
      (by simpa using hwδ.trans (min_le_left δ 1))
  obtain ⟨C, δ, hC, hδ, hδ₁, hsmall⟩ := small .finite
  obtain ⟨D, ε, hD, hε, hε₁, hlarge⟩ := small .reciprocal
  let K := Metric.closedBall (0 : ℂ) ε⁻¹ ∩ (Metric.ball 0 δ)ᶜ
  have hK : IsCompact K := (isCompact_closedBall ..).inter_right Metric.isOpen_ball.isClosed_compl
  have hcont : ContinuousOn (fun w => V.finite w / w) K := hf.continuousOn.div
    continuous_id.continuousOn (fun w hw he => hw.2 (he ▸ Metric.mem_ball_self hδ))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont
  let A := max (max C D) B
  have hA : 0 ≤ A := hC.trans ((le_max_left C D).trans (le_max_left _ _))
  refine ⟨A, hA, ?_⟩
  intro w hw
  change ‖V.finite w / w‖ ≤ _
  have ht : 0 ≤ 1 + |Real.log ‖w‖| := by positivity
  rcases le_or_gt ‖w‖ δ with h | h
  · exact (quotient_bound_near_zero hn₀ hsmall w hw h).trans
      (mul_le_mul_of_nonneg_right ((le_max_left C D).trans (le_max_left _ _)) ht)
  rcases le_or_gt ‖w‖ ε⁻¹ with h' | h'
  · have hwK : w ∈ K := by
      simp [K, Metric.mem_closedBall, Metric.mem_ball, dist_zero_right, h', h.le.not_gt]
    exact (hB w hwK).trans ((le_max_right _ _).trans
      (le_mul_of_one_le_right hA (by linarith [abs_nonneg (Real.log ‖w‖)])))
  · have hwe : ‖w⁻¹‖ ≤ ε := by
      rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr hw) hε]
      exact h'.le
    have heq : W w⁻¹ / w⁻¹ = -(V.finite w / w) := by
      simp only [W, Specs.YeChenExp.WeakData.vectorInChart, inv_eq_zero,
        ite_eq_right hw, inv_inv]
      field_simp
    have he := quotient_bound_near_zero hW₀ hlarge w⁻¹ (inv_ne_zero hw) hwe
    rw [heq, norm_neg, norm_inv, Real.log_inv, abs_neg] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      ((le_max_right C D).trans (le_max_left _ _)) ht)

private theorem subquadratic_of_quotient_bound {V : ℂ → ℂ} {A : ℝ}
    (h : ∀ w : ℂ, w ≠ 0 → ‖V w / w‖ ≤ A * (1 + |Real.log ‖w‖|)) :
    Tendsto (fun z => V z / z ^ 2) (cobounded ℂ) (𝓝 0) := by
  have hl : Tendsto (fun r : ℝ => Real.log r / r) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hr : Tendsto (fun r : ℝ => A * (r⁻¹ + Real.log r / r)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.add hl).const_mul A
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (hr.comp tendsto_norm_cobounded_atTop)
  filter_upwards [eventually_cobounded_le_norm (E := ℂ) 1,
    eventually_ne_cobounded (0 : ℂ)] with z hz hz₀
  change ‖V z / z ^ 2‖ ≤ A * (‖z‖⁻¹ + Real.log ‖z‖ / ‖z‖)
  have he := h z hz₀
  rw [abs_of_nonneg (Real.log_nonneg hz)] at he
  convert div_le_div_of_nonneg_right he (norm_nonneg z) using 1
  · rw [norm_div, norm_div, norm_pow, pow_two, div_div]
  · ring

private theorem subquadratic_translate {V : ℂ → ℂ} (a : ℂ)
    (h : Tendsto (fun z => V z / z ^ 2) (cobounded ℂ) (𝓝 0)) :
    Tendsto (fun z => V (z + a) / z ^ 2) (cobounded ℂ) (𝓝 0) := by
  have ht : Tendsto (fun z : ℂ => z + a) (cobounded ℂ) (cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    refine tendsto_atTop.2 fun r => ?_
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) (r + ‖a‖)] with z hz
    have hle : ‖z‖ ≤ ‖z + a‖ + ‖a‖ := by
      simpa using norm_sub_le (z + a) a
    linarith
  have hi : Tendsto (fun z : ℂ => 1 + a * z⁻¹) (cobounded ℂ) (𝓝 1) := by
    simpa using (tendsto_inv₀_cobounded.const_mul a).const_add (1 : ℂ)
  have hprod := (h.comp ht).mul (hi.pow 2)
  simp only [one_pow, zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ne_cobounded (0 : ℂ), ht.eventually
    (eventually_ne_cobounded (0 : ℂ))] with z hz hza
  change V (z + a) / (z + a) ^ 2 * (1 + a * z⁻¹) ^ 2 = V (z + a) / z ^ 2
  field_simp

/-- An affine translation difference with zero constant term would give quadratic
growth along positive integer multiples of the period unless its slope vanishes. -/
private theorem periodic_of_affine_difference {V : ℂ → ℂ} {a : ℂ}
    (ha : a ≠ 0) (h₀ : V 0 = 0)
    (hsmall : Tendsto (fun z => V z / z ^ 2) (cobounded ℂ) (𝓝 0))
    {b : ℂ} (hb : ∀ z, V (z + a) - V z = b * z) : Periodic V a := by
  let c := b / (2 * a)
  let P : ℂ → ℂ := fun z => c * z * (z - a)
  have hP z : P (z + a) - P z = b * z := by
    dsimp [P, c]
    field_simp
    ring
  have hnat (n : ℕ) : V (n * a) = P (n * a) := by
    induction n with
    | zero => simpa [P] using h₀
    | succ n ih =>
      push_cast
      rw [add_mul, one_mul]
      exact sub_eq_zero.mp (by linear_combination hb (n * a) - hP (n * a) + ih)
  let s : ℕ → ℂ := fun n => n * a
  have hs : Tendsto s atTop (cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    simpa [s, norm_mul] using
      (tendsto_mul_const_atTop_of_pos (norm_pos_iff.mpr ha)).mpr
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hi : Tendsto (fun z : ℂ => c * (1 - a * z⁻¹)) (cobounded ℂ) (𝓝 c) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℂ))).sub (tendsto_inv₀_cobounded.const_mul a)).const_mul c
  have hv := (hsmall.comp hs)
  have hp : Tendsto (fun n => V (s n) / s n ^ 2) atTop (𝓝 c) := by
    refine (hi.comp hs).congr' ?_
    filter_upwards [hs.eventually (eventually_ne_cobounded (0 : ℂ))] with n hn
    change c * (1 - a * (s n)⁻¹) = V (s n) / s n ^ 2
    rw [show V (s n) = P (s n) from hnat n]
    dsimp only [P]
    field_simp
  have hc : c = 0 := tendsto_nhds_unique hp hv
  have hb₀ : b = 0 := (div_eq_zero_iff.mp hc).resolve_right (mul_ne_zero (by norm_num) ha)
  intro z
  exact sub_eq_zero.mp (by simpa [hb₀] using hb z)

private theorem exponential_quotient_subquadratic {V : ℂ → ℂ} {A : ℝ} {c : ℂ}
    (hc : c ≠ 0) (h : ∀ w : ℂ, w ≠ 0 →
      ‖V w / w‖ ≤ A * (1 + |Real.log ‖w‖|)) (hA : 0 ≤ A) :
    Tendsto (fun z => (V (f c z) / f c z) / z ^ 2) (cobounded ℂ) (𝓝 0) := by
  have hl (z : ℂ) : |Real.log ‖f c z‖| ≤ |Real.log ‖c‖| + ‖z‖ := by
    change |Real.log ‖c * Complex.exp z‖| ≤ _
    rw [norm_mul, Complex.norm_exp, Real.log_mul (norm_pos_iff.mpr hc).ne'
      (Real.exp_pos _).ne', Real.log_exp]
    exact (abs_add_le _ _).trans (add_le_add_right (Complex.abs_re_le_norm z) _)
  have hr : Tendsto (fun r : ℝ =>
      A * ((1 + |Real.log ‖c‖|) * r⁻¹ ^ 2 + r⁻¹)) atTop (𝓝 0) := by
    have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa using (((hi.pow 2).const_mul (1 + |Real.log ‖c‖|)).add hi).const_mul A
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (hr.comp tendsto_norm_cobounded_atTop)
  filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz
  change ‖(V (f c z) / f c z) / z ^ 2‖ ≤ _
  rw [norm_div, norm_pow]
  refine (div_le_div_of_nonneg_right ((h _ (f_ne_zero hc z)).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right (hl z) 1) hA)) (by positivity)).trans_eq ?_
  change _ = A * ((1 + |Real.log ‖c‖|) * ‖z‖⁻¹ ^ 2 + ‖z‖⁻¹)
  field_simp [norm_ne_zero_iff.mpr hz]
  ring

theorem normalized_vector_invariance :
    Specs.YeChenExp.VectorInvariance.normalized_vector_invariance_type := by
  intro param R hR hnorm
  let C : BoundedCoefficient →ₗ[ℂ] ℂ :=
    { toFun := fun ν => (R ν).1 param / (param : ℂ)
      map_add' := fun ν μ => by rw [map_add]; exact add_div _ _ _
      map_smul' := fun t ν => by
        rw [map_smul]
        change (t * (R ν).1 param) / (param : ℂ) = t * ((R ν).1 param / (param : ℂ))
        simp [div_eq_mul_inv, mul_assoc] }
  refine ⟨C, fun _ => rfl, ?_⟩
  intro ν hν
  let V := (R ν).1
  have hV : Continuous V := (hR.1 ν).1 .finite
  have hweak : HasWeakDbarOn univ V ν := (hR.1 ν).2.2 .finite
  obtain ⟨A, hA, hbound⟩ := vector_quotient_bound hR ν (hnorm ν)
  have hsmall := subquadratic_of_quotient_bound hbound
  let T : ℂ → ℂ := fun z => z + normalizationMark
  have hdT (z : ℂ) : HasDerivAt T 1 z := (hasDerivAt_id z).add_const _
  have hvT : HasWeakDbarOn univ (V ∘ T) (ν ∘ T) := by
    simpa only [(hdT _).deriv, map_one, mul_one, Function.comp_def] using
      (WeakCoordinates.weak_dbar_pullback
        (U := univ) (V := univ) (g := T) ⟨isOpen_univ, fun z _ => (hdT z).differentiableAt⟩
        (mapsTo_univ _ _) (fun z _ => (hdT z).deriv ▸ one_ne_zero)
        hV.continuousOn hweak)
  have hp := invariant_coefficient_periodic param ν hν
  have hT : Continuous T := continuous_id.add continuous_const
  have hdiff : Differentiable ℂ (V ∘ T - V) := entire_of_equal_dbar (hV.comp hT)
    hV hvT hweak hp
  have hdelta := (subquadratic_translate normalizationMark hsmall).sub hsmall
  have haff := affine_of_subquadratic hdiff (by simpa only [T, Function.comp_apply, Pi.sub_apply, sub_div, sub_zero]
    using hdelta)
  have hv₀ : V 0 = 0 := (hnorm ν).1
  have hva : V normalizationMark = 0 := (hnorm ν).2.1
  have hperiod : Periodic V normalizationMark :=
    periodic_of_affine_difference mark_ne_zero hv₀ hsmall fun z => by
      simpa only [Pi.sub_apply, Function.comp_apply, T, zero_add, hva, hv₀, sub_self]
        using haff z
  refine ⟨hperiod, ?_⟩
  let F := f (param : ℂ)
  have hFz := f_ne_zero param.property
  have hdF (z : ℂ) : HasDerivAt F (F z) z := hasDerivAt_f _ _
  let Q : ℂ → ℂ := fun z => V (F z) / F z
  have hFc : Continuous F := continuous_iff_continuousAt.mpr fun z => (hdF z).continuousAt
  have hQ : Continuous Q := (hV.comp hFc).div hFc hFz
  have hweakQ : HasWeakDbarOn univ Q (Specs.YeChenExp.Field.pullback F ν) := by
    convert WeakCoordinates.weak_vector_transition
      (U := univ) (V := univ) (g := F) ⟨isOpen_univ, fun z _ => (hdF z).differentiableAt⟩
      (mapsTo_univ _ _) (fun z _ => (hdF z).deriv ▸ hFz z)
      hV.continuousOn hweak using 1
    funext z
    simp [Q, (hdF z).deriv]
  have hD := entire_of_equal_dbar hQ hV hweakQ hweak hν
  have hqsmall := (exponential_quotient_subquadratic param.property hbound hA).sub hsmall
  have haffQ := affine_of_subquadratic hD
    (by simpa only [Q, Pi.sub_apply, sub_div, sub_zero] using hqsmall)
  have hperQ : Periodic (Q - V) normalizationMark := by
    intro z
    simp only [Pi.sub_apply, Q, F, exp_mark_periodic _ z, hperiod z]
  have hb₀ : dslope (Q - V) 0 0 = 0 := by
    have hb := haffQ normalizationMark
    rw [← zero_add normalizationMark, hperQ 0, zero_add] at hb
    exact (mul_eq_zero.mp (by linear_combination -hb)).resolve_right mark_ne_zero
  intro z
  have hz := haffQ z
  have hF₀ : F 0 = param := by simp [F, f]
  simp only [hb₀, zero_mul, add_zero, Pi.sub_apply, Q, hv₀, hF₀, sub_zero] at hz
  change V (F z) = deriv F z * V z + C ν * F z
  rw [(hdF z).deriv]
  have hz' := (div_eq_iff (hFz z)).mp (sub_eq_iff_eq_add.mp hz)
  change V (F z) = F z * V z + (V param / param) * F z
  linear_combination hz'

end YeChenExp
