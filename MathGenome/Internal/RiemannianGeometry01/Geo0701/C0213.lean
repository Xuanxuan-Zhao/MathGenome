import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0213
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ConformalCurvature
import MathGenome.Internal.RiemannianGeometry01.Geo0701.GaussianTraceTwo
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PseudoCurvature
import MathGenome.Internal.RiemannianGeometry01.Geo0701.RicciDecomposition
import MathGenome.Internal.RiemannianGeometry01.Geo0701.TraceFreeThree
import Mathlib.Tactic.Ring

import MathGenome.Internal.RiemannianGeometry01.Geo0701.ConformalTraces
import MathGenome.Internal.RiemannianGeometry01.Geo0701.CottonChange
import MathGenome.Internal.RiemannianGeometry01.Geo0701.WeylDivergence
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace Geo0701.C0213

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData
open PseudoMetricData.Specs
open ConformalMetric.Specs (rescale)
open PseudoCovariantForms.Specs (cotton)

universe u

theorem kulkarniNomizu_symmetries_conditional : Specs.kulkarniNomizu_symmetriesType.{u} :=
  KulkarniContractions.isAlgebraicCurvature_kulkarniNomizu

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

local instance tangentFiniteDimensional (p : M) : FiniteDimensional ℝ (TangentSpace S p) :=
  (SmoothManifolds.tangent_dimension S p).1

private theorem metric_isSymm (g : PseudoMetric S) (p : M) : (g.form p).IsSymm :=
  ⟨g.symmetric p⟩

private theorem curvature_decomposition (g : PseudoMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (hn : 3 ≤ n) (p : M) : Specs.Decomposition g C hn p := by
  have hdim : Module.finrank ℝ (TangentSpace S p) = n :=
    (SmoothManifolds.tangent_dimension S p).2
  have hrank : 3 ≤ Module.finrank ℝ (TangentSpace S p) := hdim.symm ▸ hn
  have hR := PseudoCurvature.curvatureForm_algebraic g C hC p
  have hP : schouten g C hn p = ((n : ℝ) - 2)⁻¹ •
      (ricci g C p - (scalarCurvature g C p / (2 * ((n : ℝ) - 1))) • g.form p) := by
    unfold schouten MetricTensorAlgebra.Specs.schouten ricci scalarCurvature
    rw [hdim]
  have hdecomp := RicciDecomposition.weyl_decomposition (V := TangentSpace S p)
    (g.form p) (g.nondegenerate p) (metric_isSymm g p) hrank (curvatureForm g C p) hR
  have hunique := RicciDecomposition.existsUnique_ricciDecomposition (V := TangentSpace S p)
    (g.form p) (g.nondegenerate p) (metric_isSymm g p) hrank (curvatureForm g C p) hR
  exact ⟨hP, hdecomp, hunique⟩

private theorem weyl_zero_of_dimension_three (g : PseudoMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (hn : 3 ≤ n) (hdim : n = 3) (p : M) : weyl g C hn p = 0 := by
  have hdecomp := curvature_decomposition g C hC hn p
  unfold Specs.Decomposition at hdecomp
  have hW := hdecomp.2.1.1
  have htrace := hdecomp.2.1.2.1
  unfold weyl at hW htrace ⊢
  have hd : Module.finrank ℝ (TangentSpace S p) = 3 :=
    (SmoothManifolds.tangent_dimension S p).2.trans hdim
  apply TraceFreeThree.eq_zero_of_totallyTraceFree (V := TangentSpace S p)
    (g.form p) (g.nondegenerate p) (metric_isSymm g p) hd
  · exact hW
  · exact htrace

private theorem scalar_eq_two_mul_gaussian (g : PseudoMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (p : M) (b : Module.Basis (Fin 2) ℝ (TangentSpace S p)) :
    scalarCurvature g C p = 2 * gaussianCurvature g C p b := by
  have hR := @PseudoCurvature.curvatureForm_algebraic.{u} n M _ S g C hC p
  have h := @GaussianTraceTwo.scalarCurvature_eq_two_mul_gaussianCurvature (TangentSpace S p)
    inferInstance inferInstance (SmoothManifolds.tangent_dimension S p).1
    (g.form p) (g.nondegenerate p) (metric_isSymm g p) (curvatureForm g C p) hR b
  unfold scalarCurvature gaussianCurvature
  exact h

private theorem gaussian_rescale (scalChange : ConformalTraces.Specs.scalarCurvature_rescaleType.{u})
    (g : PseudoMetric S) (f : GlobalSmooth S) (C Ĉ : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (hĈ : IsLeviCivita (rescale g f) Ĉ)
    (hdim : n = 2) (p : M) (b : Module.Basis (Fin 2) ℝ (TangentSpace S p)) :
    gaussianCurvature (rescale g f) Ĉ p b =
      Real.exp (-(2 * f.val p)) * (gaussianCurvature g C p b - laplacian g C f p) := by
  have hn : 2 ≤ n := hdim.ge
  have hScal := scalChange g f C Ĉ hC hĈ hn p
  have hdimR : (n : ℝ) = 2 := by exact_mod_cast hdim
  have hTrace : metricTrace g p (conformalCorrection g C f p) = laplacian g C f p := by
    simpa only [hdimR, sub_self, zero_mul, zero_div, add_zero] using
      PseudoScalarCalculus.metricTrace_conformalCorrection g C f p
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  calc
    2 * gaussianCurvature (rescale g f) Ĉ p b = scalarCurvature (rescale g f) Ĉ p :=
      (scalar_eq_two_mul_gaussian (rescale g f) Ĉ hĈ p b).symm
    _ = _ := by
      rw [hScal, hTrace, scalar_eq_two_mul_gaussian g C hC p b, hdimR]
      ring

/-- C02.13 assembled from the frozen trace, divergence, and Cotton laws. -/
theorem conformal_curvature_conditional
    (ricChange : ConformalTraces.Specs.ricci_rescaleType.{u})
    (scalChange : ConformalTraces.Specs.scalarCurvature_rescaleType.{u})
    (schoutenChange : ConformalTraces.Specs.schouten_rescaleType.{u})
    (weylChange : ConformalTraces.Specs.weyl_rescaleType.{u})
    (weylDiv : WeylDivergence.Specs.weyl_divergenceType.{u})
    (cottonChange : CottonChange.Specs.cotton_rescaleType.{u}) :
    Specs.conformal_curvatureType.{u} := by
  intro n M _ S hn g f
  refine ⟨PseudoLeviCivita.exists_unique g, PseudoLeviCivita.exists_unique (rescale g f), ?_⟩
  intro C Ĉ hC hĈ
  refine
    { curvature := ConformalCurvature.curvatureForm_rescale g f C Ĉ hC hĈ
      ricci := ricChange g f C Ĉ hC hĈ hn
      scalar := scalChange g f C Ĉ hC hĈ hn
      correctionTrace := PseudoScalarCalculus.metricTrace_conformalCorrection g C f
      gaussian := gaussian_rescale scalChange g f C Ĉ hC hĈ
      decomposition := curvature_decomposition g C hC
      schouten := schoutenChange g f C Ĉ hC hĈ
      weyl := weylChange g f C Ĉ hC hĈ
      weyl_divergence := weylDiv g C hC
      cotton_rescale := cottonChange g f C Ĉ hC hĈ
      dimensionThree := ?_ }
  intro hn₃ hdim
  have hW := weyl_zero_of_dimension_three g C hC hn₃ hdim
  refine ⟨hW, ?_⟩
  intro p x y t
  rw [cottonChange g f C Ĉ hC hĈ hn₃ p x y t, hW p, zero_apply, sub_zero]

end Geo0701.C0213

universe v8_closure_ea8b6b0b99178339_u0
theorem _root_.«Geo0701».«C0213».«conformal_curvature» : _root_.«Geo0701».«C0213».«Specs».«conformal_curvatureType».{v8_closure_ea8b6b0b99178339_u0} :=
  @_root_.«Geo0701».«C0213».«conformal_curvature_conditional».{v8_closure_ea8b6b0b99178339_u0} (@_root_.«Geo0701».«ConformalTraces».«ricci_rescale».{v8_closure_ea8b6b0b99178339_u0}) (@_root_.«Geo0701».«ConformalTraces».«scalarCurvature_rescale».{v8_closure_ea8b6b0b99178339_u0}) (@_root_.«Geo0701».«ConformalTraces».«schouten_rescale».{v8_closure_ea8b6b0b99178339_u0}) (@_root_.«Geo0701».«ConformalTraces».«weyl_rescale».{v8_closure_ea8b6b0b99178339_u0}) (@_root_.«Geo0701».«WeylDivergence».«weyl_divergence».{v8_closure_ea8b6b0b99178339_u0}) (@_root_.«Geo0701».«CottonChange».«cotton_rescale».{v8_closure_ea8b6b0b99178339_u0})
theorem _root_.«Geo0701».«C0213».«kulkarniNomizu_symmetries» : _root_.«Geo0701».«C0213».«Specs».«kulkarniNomizu_symmetriesType».{v8_closure_ea8b6b0b99178339_u0} :=
  @_root_.«Geo0701».«C0213».«kulkarniNomizu_symmetries_conditional».{v8_closure_ea8b6b0b99178339_u0}
