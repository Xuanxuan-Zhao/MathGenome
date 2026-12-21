import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.CirclePeriod
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.LocalInverse
import Mathlib.LinearAlgebra.Matrix.Unique

open scoped ContDiff Manifold Topology
open Function Set Filter Metric
open Specs.GeoEleven.CirclePeriod

namespace GeoEleven.CirclePeriod

noncomputable section

private theorem unitary_iff_norm (A : Matrix (Fin 1) (Fin 1) ℂ) :
    A ∈ Matrix.unitaryGroup (Fin 1) ℂ ↔ ‖A 0 0‖ = 1 := by
  let e : Matrix (Fin 1) (Fin 1) ℂ ≃+* ℂ := Matrix.uniqueRingEquiv
  rw [Matrix.mem_unitaryGroup_iff, ← e.injective.eq_iff, map_mul, map_one]
  change A 0 0 * star (A 0 0) = 1 ↔ _
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_one, Complex.ofReal_inj]
  simpa only [one_pow] using (sq_eq_sq₀ (norm_nonneg (A 0 0)) (zero_le_one : (0 : ℝ) ≤ 1))

/-- Evaluate the sole entry of a one-by-one unitary matrix. -/
def unitaryOneEquiv : UnitaryOne ≃* Circle := by
  let e : Matrix (Fin 1) (Fin 1) ℂ ≃+* ℂ := Matrix.uniqueRingEquiv
  exact {
    toFun := fun A => ⟨e A.val, mem_sphere_zero_iff_norm.mpr ((unitary_iff_norm _).mp A.prop)⟩
    invFun := fun z => ⟨e.symm z, (unitary_iff_norm _).mpr (by change ‖(z : ℂ)‖ = 1; exact z.norm_coe)⟩
    left_inv := fun A => Subtype.ext (e.symm_apply_apply A.val)
    right_inv := fun z => Circle.coe_injective (e.apply_symm_apply (z : ℂ))
    map_mul' := fun A B => Circle.coe_injective (e.map_mul A.val B.val)
  }

private def unitaryOneHomeomorph : UnitaryOne ≃ₜ Circle where
  toEquiv := unitaryOneEquiv.toEquiv
  continuous_toFun := by
    have hv : Continuous (fun A : UnitaryOne => A.val) := continuous_subtype_val
    have h : Continuous (fun A : UnitaryOne => A.val 0 0) :=
      (continuous_apply_apply (0 : Fin 1) (0 : Fin 1)).comp hv
    exact h.subtype_mk _
  continuous_invFun := by
    have h : Continuous (fun z : Circle => (Matrix.of fun _ _ => (z : ℂ) : Matrix (Fin 1) (Fin 1) ℂ)) :=
      continuous_matrix (fun _ _ => continuous_subtype_val)
    exact h.subtype_mk _

noncomputable def periodMap : periodMapType := periodMapValue

private theorem period_apply (x : ℝ) :
    (periodMap x).toMul = Circle.exp (2 * Real.pi * x) := rfl

theorem angleDerivative : angleDerivativeType := by
  intro t
  have h : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
    change HasDerivAt Complex.ofRealCLM (1 : ℂ) t
    exact Complex.ofRealCLM.hasDerivAt
  simpa [Circle.coe_exp, mul_comm] using (h.mul_const Complex.I).cexp

private theorem period_smooth :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun s => (periodMap s).toMul) :=
  contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff

attribute [local instance] finrank_real_complex_fact'

private theorem period_local :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (fun s => (periodMap s).toMul) := by
  intro t
  let f : ℝ → Circle := fun s => (periodMap s).toMul
  have hd := (angleDerivative (2 * Real.pi * t)).scomp t
    (hasDerivAt_const_mul (2 * Real.pi))
  have hne : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) f t) (1 : ℝ) ≠ 0 := by
    intro h
    let coeCircle : Circle → ℂ := (↑)
    have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ coeCircle := contMDiff_coe_sphere
    have hchain := mvfderiv_comp_apply t (hcoe.mdifferentiableAt (by simp) (x := f t))
      (period_smooth.mdifferentiableAt (by simp) (x := t)) (1 : ℝ)
    rw [h, map_zero] at hchain
    change (mvfderiv 𝓘(ℝ, ℝ) (fun s => (f s : ℂ)) t) (1 : ℝ) = 0 at hchain
    rw [mvfderiv_eq_fderiv] at hchain
    change fderiv ℝ ((fun s : ℝ => (Circle.exp s : ℂ)) ∘ (fun s => 2 * Real.pi * s)) t 1 = 0
      at hchain
    rw [hd.hasFDerivAt.fderiv] at hchain
    simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hchain
    exact smul_ne_zero (by positivity : 2 * Real.pi ≠ 0)
      (mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)) hchain
  let D := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) f t
  have hinj : Injective D := by
    intro x y h
    change ℝ at x y
    have hx : D x = x • D (1 : ℝ) := by
      have heq := D.map_smul x (1 : ℝ)
      change D (x * (1 : ℝ)) = _ at heq
      rwa [mul_one] at heq
    have hy : D y = y • D (1 : ℝ) := by
      have heq := D.map_smul y (1 : ℝ)
      change D (y * (1 : ℝ)) = _ at heq
      rwa [mul_one] at heq
    exact smul_left_injective ℝ hne (hx.symm.trans (h.trans hy))
  have hrank : Module.finrank ℝ ℝ = Module.finrank ℝ (TangentSpace (𝓡 1) (f t)) := by
    rw [(tangentSpaceCastModel (𝓡 1) (f t)).toLinearEquiv.finrank_eq]
    simp
  exact (GeoEleven.localInverse period_smooth
    (LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap hinj hrank).bijective).choose

theorem periodMapProperties : periodMapPropertiesType := by
  change Surjective periodMap ∧ periodMap.ker = _ ∧ _ ∧ _
  have hn : 2 * Real.pi ≠ 0 := by positivity
  refine ⟨?_, ?_, period_smooth, period_local⟩
  · intro z
    obtain ⟨t, ht⟩ := Circle.exp_surjective z.toMul
    refine ⟨t / (2 * Real.pi), ?_⟩
    apply Additive.toMul.injective
    rw [period_apply, ← mul_div_assoc, mul_comm (2 * Real.pi) t, mul_div_cancel_right₀ t hn]
    exact ht
  · ext x
    change Circle.exp (2 * Real.pi * x) = 1 ↔ x ∈ AddSubgroup.zmultiples (1 : ℝ)
    rw [Circle.exp_eq_one, AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨n, h⟩
      refine ⟨n, ?_⟩
      rw [zsmul_eq_mul, mul_one]
      exact (mul_right_cancel₀ hn (by simpa only [mul_comm (2 * Real.pi) x] using h)).symm
    · rintro ⟨n, rfl⟩
      exact ⟨n, by simp [zsmul_eq_mul, mul_comm]⟩

/-- The canonical topological identification via the period-one exponential. -/
def quotientHomeomorph : UnitAddCircle ≃ₜ Circle :=
  AddCircle.homeomorphCircle one_ne_zero

theorem quotientHomeomorph_mk (x : ℝ) :
    quotientHomeomorph (x : UnitAddCircle) = (periodMap x).toMul := by
  rw [quotientHomeomorph, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  rfl

theorem quotientHomeomorph_add (x y : UnitAddCircle) :
    quotientHomeomorph (x + y) = quotientHomeomorph x * quotientHomeomorph y := by
  simpa only [quotientHomeomorph, AddCircle.homeomorphCircle_apply] using AddCircle.toCircle_add x y

local notation "E" => EuclideanSpace ℝ (Fin 1)

/-- Pull back the standard sphere charts along the quotient identification. -/
@[instance_reducible]
private def circlePullbackChartedSpace {M : Type*} [TopologicalSpace M]
    (e : M ≃ₜ Circle) : ChartedSpace E M where
  atlas := e.transOpenPartialHomeomorph '' atlas E Circle
  chartAt x := e.transOpenPartialHomeomorph (chartAt E (e x))
  mem_chart_source x := by simp
  chart_mem_atlas x := ⟨chartAt E (e x), chart_mem_atlas E _, rfl⟩

private theorem circlePullbackIsManifold {M : Type*} [TopologicalSpace M]
    (e : M ≃ₜ Circle) :
    letI := circlePullbackChartedSpace e
    IsManifold (𝓡 1) ∞ M := by
  let := circlePullbackChartedSpace e
  refine { compatible := ?_ }
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
  rw [Homeomorph.transOpenPartialHomeomorph_symm_trans]
  exact (contDiffGroupoid ∞ (𝓡 1)).compatible ha hb

private theorem circlePullback_smooth {M : Type*} [TopologicalSpace M]
    (e : M ≃ₜ Circle) :
    letI := circlePullbackChartedSpace e
    ContMDiff (𝓡 1) (𝓡 1) ∞ e := by
  let := circlePullbackChartedSpace e
  intro x
  rw [contMDiffAt_iff]
  refine ⟨e.continuous.continuousAt, ?_⟩
  let a := chartAt E (e x)
  change ContDiffWithinAt ℝ ∞ (fun z => a (e (e.symm (a.symm z))))
    (range (𝓡 1)) (a (e x))
  apply contDiff_id.contDiffWithinAt.congr_of_eventuallyEq_of_mem
  · have hmem : a.target ∈ 𝓝 (a (e x)) :=
      a.open_target.mem_nhds (a.map_source (mem_chart_source E _))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hmem] with z hz
    rw [e.apply_symm_apply, a.right_inv hz]
    rfl
  · exact ⟨_, rfl⟩

private theorem circlePullback_symm_smooth {M : Type*} [TopologicalSpace M]
    (e : M ≃ₜ Circle) :
    letI := circlePullbackChartedSpace e
    ContMDiff (𝓡 1) (𝓡 1) ∞ e.symm := by
  let := circlePullbackChartedSpace e
  intro y
  rw [contMDiffAt_iff]
  refine ⟨e.symm.continuous.continuousAt, ?_⟩
  let a := chartAt E y
  change ContDiffWithinAt ℝ ∞
    (fun z => chartAt E (e (e.symm y))
      (e (e.symm (a.symm z))))
    (range (𝓡 1)) (a y)
  simp only [e.apply_symm_apply]
  apply contDiff_id.contDiffWithinAt.congr_of_eventuallyEq_of_mem
  · have hmem : a.target ∈ 𝓝 (a y) :=
      a.open_target.mem_nhds (a.map_source (mem_chart_source E y))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hmem] with z hz
    exact a.right_inv hz
  · exact ⟨_, rfl⟩

private def circlePullbackDiffeomorph {M : Type*} [TopologicalSpace M]
    (e : M ≃ₜ Circle) :
    letI := circlePullbackChartedSpace e
    Diffeomorph (𝓡 1) (𝓡 1) M Circle ∞ := by
  letI := circlePullbackChartedSpace e
  exact ⟨e.toEquiv, circlePullback_smooth e, circlePullback_symm_smooth e⟩

theorem unitaryOne : unitaryOneType := by
  let e := unitaryOneHomeomorph
  let := circlePullbackChartedSpace e
  let d := circlePullbackDiffeomorph e
  have hmul (A B : UnitaryOne) : e (A * B) = e A * e B := unitaryOneEquiv.map_mul A B
  have hinv (A : UnitaryOne) : e A⁻¹ = (e A)⁻¹ := unitaryOneEquiv.map_inv A
  refine ⟨circlePullbackChartedSpace e, ?_, d, fun A => rfl, hmul⟩
  refine {
    compatible := (circlePullbackIsManifold e).compatible
    contMDiff_mul := ?_
    contMDiff_inv := ?_
  }
  · have h : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞
        (fun p : UnitaryOne × UnitaryOne => e.symm (e p.1 * e p.2)) :=
      (circlePullback_symm_smooth e).comp
        (((circlePullback_smooth e).comp contMDiff_fst).mul
          ((circlePullback_smooth e).comp contMDiff_snd))
    simpa only [← hmul, Homeomorph.symm_apply_apply] using h
  · have h : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun A : UnitaryOne => e.symm (e A)⁻¹) :=
      (circlePullback_symm_smooth e).comp (circlePullback_smooth e).inv
    simpa only [← hinv, Homeomorph.symm_apply_apply] using h

/-- Pull back the standard sphere charts along the quotient identification. -/
@[instance_reducible]
def quotientChartedSpace : ChartedSpace E UnitAddCircle :=
  circlePullbackChartedSpace quotientHomeomorph

attribute [local instance] quotientChartedSpace

theorem quotientIsManifold : IsManifold (𝓡 1) ∞ UnitAddCircle :=
  circlePullbackIsManifold quotientHomeomorph

/-- The descended exponential with the transported smooth structure. -/
def quotientDiffeomorph : Diffeomorph (𝓡 1) (𝓡 1) UnitAddCircle Circle ∞ :=
  circlePullbackDiffeomorph quotientHomeomorph

theorem quotientLieAddGroup : LieAddGroup (𝓡 1) ∞ UnitAddCircle where
  compatible := quotientIsManifold.compatible
  contMDiff_add := by
    have h : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞
        (fun p : UnitAddCircle × UnitAddCircle =>
          quotientHomeomorph.symm (quotientHomeomorph p.1 * quotientHomeomorph p.2)) :=
      quotientDiffeomorph.symm.contMDiff.comp
        ((quotientDiffeomorph.contMDiff.comp contMDiff_fst).mul (quotientDiffeomorph.contMDiff.comp contMDiff_snd))
    simpa only [← quotientHomeomorph_add, Homeomorph.symm_apply_apply] using h
  contMDiff_neg := by
    have h : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun x => quotientHomeomorph.symm (quotientHomeomorph x)⁻¹) :=
      quotientDiffeomorph.symm.contMDiff.comp quotientDiffeomorph.contMDiff.inv
    have hneg (x : UnitAddCircle) : quotientHomeomorph (-x) = (quotientHomeomorph x)⁻¹ := by
      simpa only [quotientHomeomorph, AddCircle.homeomorphCircle_apply] using AddCircle.toCircle_neg x
    simpa only [← hneg, Homeomorph.symm_apply_apply] using h

theorem circleQuotient : circleQuotientType := by
  refine ⟨quotientChartedSpace, quotientIsManifold, quotientLieAddGroup, ?_,
    quotientDiffeomorph, quotientHomeomorph_mk, quotientHomeomorph_add⟩
  have heq : (fun x : ℝ => (x : UnitAddCircle)) =
      quotientDiffeomorph.symm ∘ (fun x => (periodMap x).toMul) := by
    funext x
    change (x : UnitAddCircle) = quotientHomeomorph.symm (periodMap x).toMul
    rw [← quotientHomeomorph_mk, Homeomorph.symm_apply_apply]
  rw [heq]
  exact fun x => IsLocalDiffeomorphAt.comp _ _ (period_local x)
    (quotientDiffeomorph.symm.isLocalDiffeomorph _)

end
end GeoEleven.CirclePeriod
