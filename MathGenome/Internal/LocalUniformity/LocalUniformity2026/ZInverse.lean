import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZInverse
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin

open Filter Set
open scoped Topology Matrix.Norms.Elementwise

namespace LocalUniformity

noncomputable section

universe u v

private theorem analyticAt_pencil {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (K : H →L[ℂ] H) (w : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => 1 - z • K) w :=
  analyticAt_const.sub (analyticAt_id.smul analyticAt_const)

private theorem analyticAt_inverse_of_unit {H : Type u}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (K : H →L[ℂ] H) (w : ℂ) (hw : IsUnit (1 - w • K)) :
    AnalyticAt ℂ (fun z : ℂ => Ring.inverse (1 - z • K)) w :=
  (analyticOnNhd_inverse (𝕜 := ℂ) _ hw).comp (f := fun z : ℂ => 1 - z • K) (analyticAt_pencil K w)

private theorem analyticAt_clm_comp
    {E : Type*} {F : Type*} {G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : ℂ → F →L[ℂ] G} {g : ℂ → E →L[ℂ] F} {w : ℂ}
    (hf : AnalyticAt ℂ f w) (hg : AnalyticAt ℂ g w) :
    AnalyticAt ℂ (fun z => (f z).comp (g z)) w :=
  ((ContinuousLinearMap.compL ℂ E F G).analyticAt_bilinear (f w, g w)).comp₂ hf hg

private theorem analyticAt_clm_smul_const {H : Type u} {E : Type v}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (W : H →L[ℂ] E) (z : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => w • W) z := by
  exact ((ContinuousLinearMap.id ℂ ℂ).smulRight W).analyticAt z

private theorem analyticAt_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℂ → Matrix ι ι ℂ} {w : ℂ}
    (hM : ∀ i j, AnalyticAt ℂ (fun z => M z i j) w) :
    AnalyticAt ℂ (fun z => (M z).det) w := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => hM (σ i) i)

private theorem analyticAt_adjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℂ → Matrix ι ι ℂ} {w : ℂ}
    (hM : ∀ i j, AnalyticAt ℂ (fun z => M z i j) w) :
    AnalyticAt ℂ (fun z => (M z).adjugate) w := by
  change AnalyticAt ℂ (fun z => fun i j => (M z).adjugate i j) w
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  simp only [Matrix.adjugate_apply]
  apply analyticAt_det
  intro k l
  simp only [Matrix.updateRow_apply]
  split
  · exact analyticAt_const
  · exact hM k l

/-- Determinant and adjugate of an analytic family on a finite-dimensional normed space. -/
private theorem analytic_adjugate_family {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {D : Set ℂ} {B : ℂ → E →L[ℂ] E} (hB : AnalyticOnNhd ℂ B D) :
    ∃ (d : ℂ → ℂ) (T : ℂ → E →L[ℂ] E),
      AnalyticOnNhd ℂ d D ∧ AnalyticOnNhd ℂ T D ∧
      (∀ z, B z = 1 → d z = 1) ∧
      (∀ z, B z * T z = d z • 1 ∧ T z * B z = d z • 1) := by
  classical
  let b := Module.finBasis ℂ E
  let e := (Module.End.toContinuousLinearMap (𝕜 := ℂ) E).symm.trans
    (LinearMap.toMatrixAlgEquiv b)
  let L := e.toLinearEquiv.toLinearMap.toContinuousLinearMap
  let L' := e.symm.toLinearEquiv.toLinearMap.toContinuousLinearMap
  let M := fun z => e (B z)
  have hM (z) (hz : z ∈ D) : AnalyticAt ℂ M z :=
    (L.analyticAt (B z)).comp (hB z hz)
  have hEntry (z) (hz : z ∈ D) (i j) : AnalyticAt ℂ (fun w => M w i j) z :=
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (hM z hz) i) j
  refine ⟨fun z => (M z).det, fun z => e.symm (M z).adjugate, ?_, ?_, ?_, ?_⟩
  · exact fun z hz => analyticAt_det (hEntry z hz)
  · exact fun z hz => (L'.analyticAt _).comp (analyticAt_adjugate (hEntry z hz))
  · intro z hz
    simp [M, hz]
  · intro z
    constructor <;> apply e.injective
    · simpa [M] using Matrix.mul_adjugate (M z)
    · simpa [M] using Matrix.adjugate_mul (M z)

/-- The two-sided inverse on the small space gives an inverse on the whole space. -/
private theorem lift_inverse {H : Type u} {E : Type v}
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : E →L[ℂ] H) (V : H →L[ℂ] E) (S : E →L[ℂ] E)
    (hleft : (1 - V.comp U) * S = 1) (hright : S * (1 - V.comp U) = 1) :
    let J : H →L[ℂ] H := 1 + U.comp (S.comp V)
    (1 - U.comp V) * J = 1 ∧ J * (1 - U.comp V) = 1 := by
  have hl (y : E) : S y - V (U (S y)) = y :=
    DFunLike.congr_fun hleft y
  have hr (y : E) : S y - S (V (U y)) = y := by
    simpa only [mul_apply_eq_comp, sub_apply,
      one_apply_eq_self, ContinuousLinearMap.comp_apply, map_sub] using
      DFunLike.congr_fun hright y
  dsimp only
  constructor
  · ext x
    simp only [mul_apply_eq_comp, sub_apply,
      one_apply_eq_self, ContinuousLinearMap.comp_apply,
      add_apply, map_add]
    have h := congrArg U (hl (V x))
    rw [map_sub] at h
    calc
      _ = x + ((U (S (V x)) - U (V (U (S (V x))))) - U (V x)) := by abel
      _ = x := by rw [h, sub_self, add_zero]
  · ext x
    simp only [mul_apply_eq_comp, sub_apply,
      one_apply_eq_self, ContinuousLinearMap.comp_apply,
      add_apply, map_sub]
    have h := congrArg U (hr (V x))
    rw [map_sub] at h
    calc
      _ = x + ((U (S (V x)) - U (S (V (U (V x))))) - U (V x)) := by abel
      _ = x := by rw [h, sub_self, add_zero]

/-- On a disk the inverse is an analytic numerator divided by an analytic
determinant normalized to one at zero. -/
private theorem inverse_on_disk {H : Type u}
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (K : H →L[ℂ] H) (hK : ZInverseSpec.Approximable K) (A : ℝ) (hA : 0 < A) :
    let D := Metric.ball (0 : ℂ) A
    ∃ (d : ℂ → ℂ) (N : ℂ → H →L[ℂ] H),
      AnalyticOnNhd ℂ d D ∧ AnalyticOnNhd ℂ N D ∧ d 0 = 1 ∧
      ∀ z ∈ D, d z ≠ 0 → IsUnit (1 - z • K) ∧
        Ring.inverse (1 - z • K) = (d z)⁻¹ • N z := by
  classical
  dsimp only
  let D := Metric.ball (0 : ℂ) A
  obtain ⟨K₀, hfinite, hclose⟩ := hK ((1 / 2) / A) (by positivity)
  let K₁ := K - K₀
  have hsmall : A * ‖K₁‖ < 1 / 2 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hA).mp hclose
  -- The inverse of the small-norm factor is the Neumann series.
  have hunit (z : ℂ) (hz : z ∈ D) : IsUnit (1 - z • K₁) := by
    apply (Units.oneSub (z • K₁) _).isUnit
    rw [norm_smul]
    calc
      ‖z‖ * ‖K₁‖ ≤ A * ‖K₁‖ :=
        mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hz).le (norm_nonneg _)
      _ < 1 := hsmall.trans (by norm_num)
  let R : ℂ → H →L[ℂ] H := fun z => Ring.inverse (1 - z • K₁)
  have hR : AnalyticOnNhd ℂ R D := fun z hz => analyticAt_inverse_of_unit K₁ z (hunit z hz)
  let E := LinearMap.range K₀.toLinearMap
  let : FiniteDimensional ℂ E := hfinite
  let U : E →L[ℂ] H := Submodule.subtypeL E
  let W : H →L[ℂ] E := K₀.codRestrict E (fun x => ⟨x, rfl⟩)
  let V : ℂ → H →L[ℂ] E := fun z => (z • W).comp (R z)
  have hV : AnalyticOnNhd ℂ V D := fun z hz =>
    analyticAt_clm_comp (analyticAt_clm_smul_const W z) (hR z hz)
  let B : ℂ → E →L[ℂ] E := fun z => 1 - (V z).comp U
  have hB : AnalyticOnNhd ℂ B D := fun z hz =>
    analyticAt_const.sub (analyticAt_clm_comp (hV z hz) analyticAt_const)
  obtain ⟨d, T, hd, hT, hd1, hadj⟩ := analytic_adjugate_family hB
  let N : ℂ → H →L[ℂ] H := fun z => R z * (d z • 1 + U.comp ((T z).comp (V z)))
  have hN : AnalyticOnNhd ℂ N D := fun z hz =>
    (hR z hz).mul (((hd z hz).smul analyticAt_const).add
      (analyticAt_clm_comp analyticAt_const (analyticAt_clm_comp (hT z hz) (hV z hz))))
  refine ⟨d, N, hd, hN, hd1 0 (by simp [B, V]), ?_⟩
  intro z hz hdz
  let S := (d z)⁻¹ • T z
  have hBS : B z * S = 1 := by
    change (B z).comp ((d z)⁻¹ • T z) = 1
    rw [ContinuousLinearMap.comp_smul]
    change (d z)⁻¹ • (B z * T z) = 1
    rw [(hadj z).1, smul_smul, inv_mul_cancel₀ hdz, one_smul]
  have hSB : S * B z = 1 := by
    change ((d z)⁻¹ • T z).comp (B z) = 1
    rw [ContinuousLinearMap.smul_comp]
    change (d z)⁻¹ • (T z * B z) = 1
    rw [(hadj z).2, smul_smul, inv_mul_cancel₀ hdz, one_smul]
  let J : H →L[ℂ] H := 1 + U.comp (S.comp (V z))
  obtain ⟨hleft, hright⟩ := lift_inverse U (V z) S hBS hSB
  change (1 - U.comp (V z)) * J = 1 at hleft
  change J * (1 - U.comp (V z)) = 1 at hright
  -- The inclusion U lifts the finite-dimensional inverse to the original space.
  have hUV : U.comp (V z) = (z • K₀) * R z := by
    ext x
    rfl
  have hfactor : 1 - z • K = (1 - U.comp (V z)) * (1 - z • K₁) := by
    rw [hUV, sub_mul, one_mul, mul_assoc,
      show R z * (1 - z • K₁) = 1 from Ring.inverse_mul_cancel _ (hunit z hz), mul_one]
    rw [show K = K₁ + K₀ by simp [K₁], smul_add, sub_sub]
  have hprod : (1 - z • K) * (R z * J) = 1 := by
    rw [hfactor, mul_assoc, ← mul_assoc (1 - z • K₁),
      show (1 - z • K₁) * R z = 1 from Ring.mul_inverse_cancel _ (hunit z hz),
      one_mul, hleft]
  have hprod' : (R z * J) * (1 - z • K) = 1 := by
    rw [hfactor, mul_assoc (R z), ← mul_assoc J, hright, one_mul]
    exact Ring.inverse_mul_cancel _ (hunit z hz)
  have hKunit : IsUnit (1 - z • K) := isUnit_iff_exists.mpr ⟨_, hprod, hprod'⟩
  refine ⟨hKunit, ?_⟩
  calc
    Ring.inverse (1 - z • K) = R z * J := by
      calc
        Ring.inverse (1 - z • K) = Ring.inverse (1 - z • K) * ((1 - z • K) * (R z * J)) := by
          rw [hprod, mul_one]
        _ = R z * J := Ring.inverse_mul_cancel_left _ _ hKunit
    _ = (d z)⁻¹ • N z := by
      simp only [N, J, S, ← mul_smul_comm, smul_add, smul_smul, inv_mul_cancel₀ hdz,
        one_smul, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp]

/-- Conditional helper for the meromorphic inverse of the pencil associated
with an operator-norm limit of finite-rank operators. -/
theorem meromorphic_inverse_conditional : ZInverseSpec.meromorphicInverseStatement.{u} := by
  intro H _ _ _ K hK
  have hlocal (w : ℂ) :
      MeromorphicAt (fun z : ℂ => Ring.inverse (1 - z • K)) w ∧
        ∀ᶠ z in 𝓝[≠] w, IsUnit (1 - z • K) := by
    let A : ℝ := ‖w‖ + 1
    have hA : 0 < A := by dsimp [A]; positivity
    obtain ⟨d, N, hd, hN, hd0, hformula⟩ := inverse_on_disk K hK A hA
    let D := Metric.ball (0 : ℂ) A
    have hw : w ∈ D := mem_ball_zero_iff.mpr (by simp [A])
    have h0 : (0 : ℂ) ∈ D := Metric.mem_ball_self hA
    have hdne : ∀ᶠ z in 𝓝[≠] w, d z ≠ 0 := by
      by_contra h
      have hfreq : ∃ᶠ z in 𝓝[≠] w, d z = 0 := by
        simpa only [Filter.Frequently, not_not] using h
      have hz := hd.eqOn_zero_of_preconnected_of_frequently_eq_zero
        (convex_ball (0 : ℂ) A).isPreconnected hw hfreq h0
      simp [hd0] at hz
    have hnear : ∀ᶠ z in 𝓝[≠] w, z ∈ D :=
      nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hw)
    have hresult : ∀ᶠ z in 𝓝[≠] w,
        IsUnit (1 - z • K) ∧ Ring.inverse (1 - z • K) = (d z)⁻¹ • N z := by
      filter_upwards [hnear, hdne] with z hz hdz
      exact hformula z hz hdz
    -- Every disk formula agrees with the same inverse on its punctured germ.
    constructor
    · apply (((hd w hw).meromorphicAt.inv).smul ((hN w hw).meromorphicAt)).congr
      exact hresult.mono fun _ h => h.2.symm
    · exact hresult.mono fun _ h => h.1
  exact ⟨fun w => (hlocal w).1, fun w => (hlocal w).2, fun w hw =>
    ⟨analyticAt_inverse_of_unit K w hw, Ring.inverse_mul_cancel _ hw,
      Ring.mul_inverse_cancel _ hw⟩⟩

end

end LocalUniformity

universe v8_closure_ef2b5d4533c08e15_u0
theorem _root_.«LocalUniformity».«meromorphic_inverse» : _root_.«LocalUniformity».«ZInverseSpec».«meromorphicInverseStatement».{v8_closure_ef2b5d4533c08e15_u0} :=
  @_root_.«LocalUniformity».«meromorphic_inverse_conditional».{v8_closure_ef2b5d4533c08e15_u0}
