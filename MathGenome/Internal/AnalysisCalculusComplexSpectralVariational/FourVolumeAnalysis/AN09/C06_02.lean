import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.C06_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.GeneratorLaws
import Mathlib.Analysis.Normed.Ring.Units

noncomputable section
open Filter Topology ExpandedFA.Semigroups Set
open scoped NNReal

namespace FourVolumeAnalysis.AN09
open UniformSpec

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

local instance UniformGenerator.realSpace : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
local instance UniformGenerator.realTower : IsScalarTower ℝ 𝕜 X := IsScalarTower.restrictScalars ℝ 𝕜 X

def orbitAverage (T : C0Semigroup 𝕜 X) (t : ℝ) : X →L[𝕜] X :=
  t⁻¹ • T.integratedOperator t.toNNReal

theorem orbitAverage_tendsto (T : C0Semigroup 𝕜 X) (h : normContinuous T) :
    Tendsto (orbitAverage T) (𝓝[>] 0) (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (Metric.tendsto_nhds.mp h (ε / 2) (half_pos hε))
  refine mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨δ, hδ, ?_⟩
  intro t ht
  have ht0 : 0 < t := ht.1
  change dist (orbitAverage T t) 1 < ε
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le ?_)
    (half_lt_self hε)
  intro x
  have hi : (orbitAverage T t - 1) x =
      t⁻¹ • ∫ s in (0 : ℝ)..t, (T.operators s.toNNReal x - x) := by
    rw [intervalIntegral.integral_sub ((T.continuous_real_orbit x).intervalIntegrable _ _)
      (intervalIntegrable_const), intervalIntegral.integral_const, sub_zero, smul_sub,
      inv_smul_smul₀ ht0.ne']
    simp only [orbitAverage, sub_apply, smul_apply,
      one_apply_eq_self, T.integratedOperator_apply, Real.coe_toNNReal _ ht0.le]
  rw [hi, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
  calc
    _ ≤ t⁻¹ * ((ε / 2 * ‖x‖) * |t - 0|) := by
      refine mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
        fun s hs => ?_) (inv_nonneg.mpr ht0.le)
      rw [uIoc_of_le ht0.le] at hs
      have hs' : dist (T.operators s.toNNReal) 1 < ε / 2 :=
        hb (show s ∈ Ioc 0 δ from ⟨hs.1, hs.2.trans ht.2⟩)
      rw [dist_eq_norm] at hs'
      exact ((T.operators s.toNNReal - 1).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right hs'.le (norm_nonneg _))
    _ = _ := by rw [sub_zero, abs_of_pos ht0, mul_comm _ t, inv_mul_cancel_left₀ ht0.ne']

theorem bounded_of_normContinuous (T : C0Semigroup 𝕜 X) (h : normContinuous T) :
    ∃ A, represents T A := by
  have hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), IsUnit (orbitAverage T t) :=
    (orbitAverage_tendsto T h).eventually (Units.isOpen.eventually_mem isUnit_one)
  obtain ⟨t, u, he⟩ := hu.exists
  refine ⟨(algebraMap ℝ 𝕜 t⁻¹) • ((T.operators t.toNNReal - 1).comp
    (↑u⁻¹ : X →L[𝕜] X)), fun x => ?_⟩
  let y := (↑u⁻¹ : X →L[𝕜] X) x
  have hx : (algebraMap ℝ 𝕜 t⁻¹) • T.integratedOperator t.toNNReal y = x := by
    change orbitAverage T t ((↑u⁻¹ : X →L[𝕜] X) x) = x
    rw [← he]
    change ((↑u * ↑u⁻¹ : X →L[𝕜] X) x) = x
    rw [Units.mul_inv]
    rfl
  obtain ⟨hm, hv⟩ := generator_integrated_orbit T t.toNNReal y
  let z : (generator T).domain := ⟨_, hm⟩
  let w := algebraMap ℝ 𝕜 t⁻¹ • z
  refine ⟨hx ▸ (show (w : X) ∈ (generator T).domain from w.property), ?_⟩
  have ew : (⟨x, by rw [← hx]; exact w.property⟩ : (generator T).domain) = w :=
    Subtype.ext hx.symm
  change generator T _ = _
  refine (congrArg (generator T).toFun ew).trans ?_
  exact (map_smul (generator T).toFun _ z).trans (congrArg (algebraMap ℝ 𝕜 t⁻¹ • ·) hv)

local instance UniformGenerator.realOperatorAlgebra : NormedAlgebra ℝ (X →L[𝕜] X) :=
  { (inferInstance : NormedSpace ℝ (X →L[𝕜] X)),
    (inferInstance : Algebra ℝ (X →L[𝕜] X)) with }
local instance UniformGenerator.rationalOperatorAlgebra : NormedAlgebra ℚ (X →L[𝕜] X) := NormedAlgebra.restrictScalars ℚ 𝕜 _

private theorem exp_deriv (A : X →L[𝕜] X) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (algebraMap ℝ 𝕜 t • A)) A 0 := by
  simpa only [algebraMap_smul 𝕜, zero_smul, NormedSpace.exp_zero, one_mul] using
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0)

private theorem exp_family (A : X →L[𝕜] X) :
    ∃ S : C0Semigroup 𝕜 X, normContinuous S ∧
      (∀ x, HasGeneratorLimit S x (A x)) ∧
      ∀ t : ℝ≥0, S.operators t = NormedSpace.exp (algebraMap ℝ 𝕜 (t : ℝ) • A) := by
  let F := fun t : ℝ≥0 => NormedSpace.exp (algebraMap ℝ 𝕜 (t : ℝ) • A)
  have hc : Tendsto (fun t : ℝ => F t.toNNReal) (𝓝[>] 0) (𝓝 1) := by
    have h := (exp_deriv A).continuousAt.continuousWithinAt (s := Ioi 0) |>.tendsto
    simp only [map_zero, zero_smul, NormedSpace.exp_zero] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [F, Real.coe_toNNReal _ (le_of_lt ht)]
  have h0 : F 0 = ContinuousLinearMap.id 𝕜 X := by
    simp only [F, NNReal.coe_zero, map_zero, zero_smul, NormedSpace.exp_zero]
    rfl
  have ha : ∀ t s, F (t + s) = (F t).comp (F s) := by
    intro t s
    simp only [F, NNReal.coe_add, map_add, add_smul]
    exact NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left _).smul_right _)
  let S : C0Semigroup 𝕜 X := ⟨F, h0, ha, fun x => ((ContinuousLinearMap.apply 𝕜 X x).continuous.tendsto 1).comp hc⟩
  refine ⟨S, hc, ?_, fun _ => rfl⟩
  intro x
  let L := (ContinuousLinearMap.apply 𝕜 X x).restrictScalars ℝ
  have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (algebraMap ℝ 𝕜 t • A) x)
      (A x) 0 := L.hasFDerivAt.comp_hasDerivAt 0 (exp_deriv A)
  have h := hd.tendsto_slope_zero_right
  simp only [zero_add, map_zero, zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at h
  change Tendsto (fun t => differenceQuotient S t x) _ _
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [S.differenceQuotient_real]
  simp only [S, F, Real.coe_toNNReal _ (le_of_lt ht)]

private theorem graph_of_limits (T : C0Semigroup 𝕜 X) (A : X →L[𝕜] X)
    (h : ∀ x, HasGeneratorLimit T x (A x)) (x y : X) :
    (x, y) ∈ (C0SemigroupSpec.generatorValue T).graph ↔ y = A x := by
  rw [mem_generator_graph_iff]
  exact ⟨fun hy => generator_limit_unique T x y _ hy (h x), fun hy => hy.symm ▸ h x⟩

theorem normContinuous_and_exp (T : C0Semigroup 𝕜 X) (A : X →L[𝕜] X)
    (h : represents T A) : normContinuous T ∧
      ∀ t : ℝ≥0, T.operators t = NormedSpace.exp (algebraMap ℝ 𝕜 (t : ℝ) • A) := by
  obtain ⟨S, hc, hs, he⟩ := exp_family A
  have ht : ∀ x, HasGeneratorLimit T x (A x) := by
    intro x
    obtain ⟨hx, hx'⟩ := h x
    rw [← hx']
    exact generator_has_limit T ⟨x, hx⟩
  have eq : T = S := by
    apply semigroup_eq_of_generator_graph_eq
    ext ⟨x, y⟩
    exact (graph_of_limits T A ht x y).trans (graph_of_limits S A hs x y).symm
  exact eq.symm ▸ And.intro hc he

theorem normContinuous_iff_bounded_generator : UniformSpec.characterization := by
  intro 𝕜 X _ _ _ _ T
  exact ⟨⟨bounded_of_normContinuous T, fun ⟨A, h⟩ => (normContinuous_and_exp T A h).1⟩,
    fun A h => (normContinuous_and_exp T A h).2⟩

end FourVolumeAnalysis.AN09
