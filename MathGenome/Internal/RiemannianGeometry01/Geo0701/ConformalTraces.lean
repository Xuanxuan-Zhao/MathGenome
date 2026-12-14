import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ConformalTraces
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ConformalCurvature
import MathGenome.Internal.RiemannianGeometry01.Geo0701.KulkarniContractions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option backward.isDefEq.respectTransparency false

namespace Geo0701.ConformalTraces

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData
open Geo0701.PseudoMetricData.Specs
open Geo0701.ConformalMetric.Specs (rescale)
open LinearMap (BilinForm)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

local instance tangentFiniteDimensional (p : M) : FiniteDimensional ℝ (TangentSpace S p) :=
  (SmoothManifolds.tangent_dimension S p).1

private theorem exp_neg_mul_exp (a : ℝ) : Real.exp (-a) * Real.exp a = 1 := by
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

private theorem ricci_rescale_eq_sub (g : PseudoMetric S) (f : GlobalSmooth S)
    (C Ĉ : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (hĈ : IsLeviCivita (rescale g f) Ĉ) (p : M) :
    ricci (rescale g f) Ĉ p = ricci g C p -
      MetricTensorAlgebra.ricci (g.form p) (g.nondegenerate p)
        (MetricTensorAlgebra.kulkarniNomizu (V := TangentSpace S p)
          (conformalCorrection g C f p) (g.form p)) := by
  let a := 2 * f.val p
  let L := curvatureForm g C p
  let K := MetricTensorAlgebra.kulkarniNomizu (V := TangentSpace S p)
    (conformalCorrection g C f p) (g.form p)
  have hcurv : curvatureForm (rescale g f) Ĉ p = Real.exp a • (L - K) :=
    ConformalCurvature.curvatureForm_rescale g f C Ĉ hC hĈ p
  let slice (F : MetricTensorAlgebra.CovariantFour (TangentSpace S p))
      (y t : TangentSpace S p) :=
    MetricTensorAlgebra.contractionSlices MetricTensorAlgebra.ricciSlots F ![y, t]
  ext y t
  change MetricTensorAlgebra.contract ((rescale g f).form p)
    ((rescale g f).nondegenerate p) MetricTensorAlgebra.ricciSlots
    (curvatureForm (rescale g f) Ĉ p) y t = _
  rw [hcurv]
  have hslice : slice (Real.exp a • (L - K)) y t = Real.exp a • (slice L y t - slice K y t) := by
    ext x z
    simp only [slice, MetricTensorAlgebra.ricciSlice_apply, smul_apply,
      sub_apply, LinearMap.smul_apply, LinearMap.sub_apply]
  simp only [ricci, MetricTensorAlgebra.Specs.ricci, LinearMap.sub_apply,
    MetricTensorAlgebra.contract_apply]
  change metricTrace (rescale g f) p (slice (Real.exp a • (L - K)) y t) =
    metricTrace g p (slice L y t) - metricTrace g p (slice K y t)
  rw [hslice, ConformalMetric.rescale_metricTrace, (metricTrace g p).map_smul,
    (metricTrace g p).map_sub (slice L y t) (slice K y t), smul_eq_mul, ← mul_assoc, exp_neg_mul_exp, one_mul]

theorem ricci_rescale : Specs.ricci_rescaleType.{u} := by
  intro n M _ S g f C Ĉ hC hĈ hn p
  have hd : Module.finrank ℝ (TangentSpace S p) = n :=
    (SmoothManifolds.tangent_dimension S p).2
  have hn' : 2 ≤ Module.finrank ℝ (TangentSpace S p) := by simpa only [hd] using hn
  rw [ricci_rescale_eq_sub g f C Ĉ hC hĈ p,
    KulkarniContractions.ricci_kulkarniNomizu _ _ ⟨g.symmetric p⟩ hn' _
      (PseudoScalarCalculus.conformalCorrection_symmetric g C hC f p),
    hd]
  exact sub_add_eq_sub_sub (ricci g C p) (((n : ℝ) - 2) • conformalCorrection g C f p)
    ((metricTrace g p (conformalCorrection g C f p)) • g.form p)

theorem scalarCurvature_rescale : Specs.scalarCurvature_rescaleType.{u} := by
  intro n M _ S g f C Ĉ hC hĈ hn p
  have hd : Module.finrank ℝ (TangentSpace S p) = n :=
    (SmoothManifolds.tangent_dimension S p).2
  have hn' : 2 ≤ Module.finrank ℝ (TangentSpace S p) := by simpa only [hd] using hn
  let K := MetricTensorAlgebra.kulkarniNomizu (V := TangentSpace S p)
    (conformalCorrection g C f p) (g.form p)
  change metricTrace (rescale g f) p (ricci (rescale g f) Ĉ p) = _
  rw [ConformalMetric.rescale_metricTrace, ricci_rescale_eq_sub g f C Ĉ hC hĈ p,
    (metricTrace g p).map_sub (ricci g C p)
      (MetricTensorAlgebra.ricci (g.form p) (g.nondegenerate p) K)]
  change Real.exp (-(2 * f.val p)) *
    (scalarCurvature g C p - MetricTensorAlgebra.scalarCurvature (g.form p) (g.nondegenerate p) K) = _
  dsimp only [K]
  rw [KulkarniContractions.scalarCurvature_kulkarniNomizu _ _ ⟨g.symmetric p⟩ hn' _
      (PseudoScalarCalculus.conformalCorrection_symmetric g C hC f p), hd]
  rfl

theorem schouten_rescale : Specs.schouten_rescaleType.{u} := by
  intro n M _ S g f C Ĉ hC hĈ hn p
  have hn₂ : 2 ≤ n := le_trans (by decide) hn
  have hd := (SmoothManifolds.tangent_dimension S p).2
  have hdim : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  change ((Module.finrank ℝ (TangentSpace S p) : ℝ) - 2)⁻¹ •
    (ricci (rescale g f) Ĉ p -
      (scalarCurvature (rescale g f) Ĉ p /
        (2 * ((Module.finrank ℝ (TangentSpace S p) : ℝ) - 1))) • (rescale g f).form p) =
    ((Module.finrank ℝ (TangentSpace S p) : ℝ) - 2)⁻¹ •
    (ricci g C p -
      (scalarCurvature g C p / (2 * ((Module.finrank ℝ (TangentSpace S p) : ℝ) - 1))) • g.form p) -
      conformalCorrection g C f p
  rw [hd, ricci_rescale g f C Ĉ hC hĈ hn₂ p, scalarCurvature_rescale g f C Ĉ hC hĈ hn₂ p,
    ConformalMetric.rescale_form]
  let a := 2 * f.val p
  let d := 2 * ((n : ℝ) - 1)
  let b := scalarCurvature g C p
  let q := metricTrace g p (conformalCorrection g C f p)
  have hd0 : d ≠ 0 := mul_ne_zero (by norm_num) hn1
  have hcoeff : (Real.exp (-a) * (b - d * q) / d) * Real.exp a = b / d - q := by
    calc
      _ = (Real.exp (-a) * Real.exp a) * ((b - d * q) / d) := by ring
      _ = b / d - q := by
        rw [exp_neg_mul_exp, one_mul]
        field_simp
  rw [conformalForm, smul_smul, hcoeff]
  ext y t
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  field_simp
  ring

private theorem weyl_rescale_algebra {V : Type u} [AddCommGroup V] [Module ℝ V]
    (L : MetricTensorAlgebra.CovariantFour V) (P Q g : BilinForm ℝ V) (c : ℝ) :
    c • (L - MetricTensorAlgebra.kulkarniNomizu Q g) -
      MetricTensorAlgebra.kulkarniNomizu (P - Q) (c • g) =
    c • (L - MetricTensorAlgebra.kulkarniNomizu P g) := by
  apply MultilinearMap.ext
  intro v
  have hv : ![v 0, v 1, v 2, v 3] = v := by
    funext i
    fin_cases i <;> rfl
  rw [← hv]
  simp only [sub_apply, smul_apply, smul_eq_mul, MetricTensorAlgebra.kulkarniNomizu_apply,
    LinearMap.sub_apply, LinearMap.smul_apply]
  ring

theorem weyl_rescale : Specs.weyl_rescaleType.{u} := by
  intro n M _ S g f C Ĉ hC hĈ hn p
  change curvatureForm (rescale g f) Ĉ p -
    MetricTensorAlgebra.kulkarniNomizu (V := TangentSpace S p)
      (schouten (rescale g f) Ĉ hn p) ((rescale g f).form p) =
    Real.exp (2 * f.val p) •
      (curvatureForm g C p - MetricTensorAlgebra.kulkarniNomizu (V := TangentSpace S p)
        (schouten g C hn p) (g.form p))
  rw [ConformalCurvature.curvatureForm_rescale g f C Ĉ hC hĈ p,
    schouten_rescale g f C Ĉ hC hĈ hn p, ConformalMetric.rescale_form]
  exact weyl_rescale_algebra (curvatureForm g C p) (schouten g C hn p)
    (conformalCorrection g C f p) (g.form p) (Real.exp (2 * f.val p))

end Geo0701.ConformalTraces
