import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ConformalMetric
import Mathlib.Tactic.Ring

namespace Geo0701.ConformalMetric

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.PartitionData (ScalarContDiffAt)
open P202.ConnectionData (scalarDerivative scalarGerm)
open PseudoMetricData.Specs (PseudoMetric conformalForm differential sharp metricTrace)
open LinearMap (BilinForm)
open scoped Topology

universe u

noncomputable def expTwo_conditional : Specs.expTwoType.{u} := @Specs.expTwo.{u}

noncomputable def rescale_conditional : Specs.rescaleType.{u} := @Specs.rescale.{u}

theorem rescale_form_conditional : Specs.rescale_formType.{u} := by
  intro n M _ S g f p
  rfl

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

local instance tangentFiniteDimensional (p : M) : FiniteDimensional ℝ (TangentSpace S p) :=
  (SmoothManifolds.tangent_dimension S p).1

private theorem sharp_smul {V : Type u} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (B : BilinForm ℝ V) (hB : B.Nondegenerate)
    (c : ℝ) (hc : (c • B).Nondegenerate) (hc0 : c ≠ 0) (α : Module.Dual ℝ V) :
    MetricTensorAlgebra.Specs.sharp (c • B) hc α =
      c⁻¹ • MetricTensorAlgebra.Specs.sharp B hB α := by
  unfold MetricTensorAlgebra.Specs.sharp
  apply ((c • B).toDual hc).injective
  rw [LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro y
  rw [LinearMap.BilinForm.toDual_def]
  simp only [LinearMap.smul_apply, map_smul, smul_eq_mul,
    LinearMap.BilinForm.apply_toDual_symm_apply]
  rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]

theorem rescale_sharp_conditional : Specs.rescale_sharpType.{u} := by
  intro n M _ S g f p α
  let c : ℝ := Real.exp (2 * f.val p)
  have hc : (c • g.form p).Nondegenerate := (Specs.rescale g f).nondegenerate p
  have hc0 : c ≠ 0 := Real.exp_ne_zero _
  have h := @sharp_smul (TangentSpace S p) _ _
    (SmoothManifolds.tangent_dimension S p).1 (g.form p) (g.nondegenerate p) c hc hc0 α
  change sharp (Specs.rescale g f) p α = Real.exp (-(2 * f.val p)) • sharp g p α
  rw [Real.exp_neg]
  exact h

theorem rescale_inversePairing_conditional : Specs.rescale_inversePairingType.{u} := by
  intro n M _ S g f p α β
  rw [rescale_sharp_conditional g f p β, map_smul, smul_eq_mul]

theorem rescale_metricTrace_conditional : Specs.rescale_metricTraceType.{u} := by
  intro n M _ S g f p B
  change LinearMap.trace ℝ (TangentSpace S p) ((sharp (Specs.rescale g f) p).toLinearMap.comp B) =
    Real.exp (-(2 * f.val p)) *
      LinearMap.trace ℝ (TangentSpace S p) ((sharp g p).toLinearMap.comp B)
  have hsharp : (sharp (Specs.rescale g f) p).toLinearMap =
      Real.exp (-(2 * f.val p)) • (sharp g p).toLinearMap :=
    LinearMap.ext fun α => rescale_sharp_conditional g f p α
  rw [hsharp, LinearMap.smul_comp, map_smul, smul_eq_mul]

private theorem scalarGerm_of_smooth {a : M → ℝ} {p : M}
    (ha : ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val a p) :
    (scalarGerm S a p).val = Filter.Germ.ofFun a := by
  simp only [scalarGerm, dite_eq_left ha]

theorem differential_expTwo_conditional : Specs.differential_expTwoType.{u} := by
  intro n M _ S f p
  ext v
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 p
  have hf := (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp f.property p
  have hg := (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp
    (Specs.expTwo f).property p
  obtain ⟨U, hU, hpU, F, hF, heq⟩ :=
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hf).2 e he hp
  let G : _ → ℝ := fun z => Real.exp (2 * F z)
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G U := (contDiffOn_const.mul hF).exp
  have heqG : (fun q => G (e q).val) =ᶠ[𝓝 p] (Specs.expTwo f).val :=
    heq.mono fun q hq => congrArg (fun r : ℝ => Real.exp (2 * r)) hq
  have hExtF : GermChartExtension S p e (scalarGerm S f.val p) F :=
    ⟨⟨U, hU, hpU, hF⟩, (Filter.Germ.coe_eq.mpr heq).trans (scalarGerm_of_smooth hf).symm⟩
  have hExtG : GermChartExtension S p e (scalarGerm S (Specs.expTwo f).val p) G :=
    ⟨⟨U, hU, hpU, hG⟩, (Filter.Germ.coe_eq.mpr heqG).trans (scalarGerm_of_smooth hg).symm⟩
  have hdiff := (hF.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)
  have hderiv : fderiv ℝ G (e p).val =
      (2 * Real.exp (2 * f.val p)) • fderiv ℝ F (e p).val := by
    have h := (hdiff.hasFDerivAt.const_mul (2 : ℝ)).exp.fderiv
    change fderiv ℝ G (e p).val =
      Real.exp (2 * F (e p).val) • ((2 : ℝ) • fderiv ℝ F (e p).val) at h
    rw [h, heq.eq_of_nhds, smul_smul, mul_comm (Real.exp _)]
  change v.val (scalarGerm S (Specs.expTwo f).val p) =
    (2 * Real.exp (2 * f.val p)) * v.val (scalarGerm S f.val p)
  rw [SmoothManifolds.derivation_coordinate_formula S p e he hp v _ G hExtG,
    SmoothManifolds.derivation_coordinate_formula S p e he hp v _ F hExtF,
    hderiv, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [smul_apply, smul_eq_mul]
  ring

end Geo0701.ConformalMetric

universe v8_closure_6fefca1e5a159373_u0
theorem _root_.«Geo0701».«ConformalMetric».«differential_expTwo» : _root_.«Geo0701».«ConformalMetric».«Specs».«differential_expTwoType».{v8_closure_6fefca1e5a159373_u0} :=
  @_root_.«Geo0701».«ConformalMetric».«differential_expTwo_conditional».{v8_closure_6fefca1e5a159373_u0}
noncomputable def _root_.«Geo0701».«ConformalMetric».«expTwo» : _root_.«Geo0701».«ConformalMetric».«Specs».«expTwoType».{v8_closure_6fefca1e5a159373_u0} :=
  @_root_.«Geo0701».«ConformalMetric».«expTwo_conditional».{v8_closure_6fefca1e5a159373_u0}
noncomputable def _root_.«Geo0701».«ConformalMetric».«rescale» : _root_.«Geo0701».«ConformalMetric».«Specs».«rescaleType».{v8_closure_6fefca1e5a159373_u0} :=
  @_root_.«Geo0701».«ConformalMetric».«rescale_conditional».{v8_closure_6fefca1e5a159373_u0}
theorem _root_.«Geo0701».«ConformalMetric».«rescale_form» : _root_.«Geo0701».«ConformalMetric».«Specs».«rescale_formType».{v8_closure_6fefca1e5a159373_u0} :=
  @_root_.«Geo0701».«ConformalMetric».«rescale_form_conditional».{v8_closure_6fefca1e5a159373_u0}
theorem _root_.«Geo0701».«ConformalMetric».«rescale_inversePairing» : _root_.«Geo0701».«ConformalMetric».«Specs».«rescale_inversePairingType».{v8_closure_6fefca1e5a159373_u0} :=
  @_root_.«Geo0701».«ConformalMetric».«rescale_inversePairing_conditional».{v8_closure_6fefca1e5a159373_u0}
theorem _root_.«Geo0701».«ConformalMetric».«rescale_metricTrace» : _root_.«Geo0701».«ConformalMetric».«Specs».«rescale_metricTraceType».{v8_closure_6fefca1e5a159373_u0} :=
  @_root_.«Geo0701».«ConformalMetric».«rescale_metricTrace_conditional».{v8_closure_6fefca1e5a159373_u0}
theorem _root_.«Geo0701».«ConformalMetric».«rescale_sharp» : _root_.«Geo0701».«ConformalMetric».«Specs».«rescale_sharpType».{v8_closure_6fefca1e5a159373_u0} :=
  @_root_.«Geo0701».«ConformalMetric».«rescale_sharp_conditional».{v8_closure_6fefca1e5a159373_u0}
