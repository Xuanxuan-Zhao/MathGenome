import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoMetricData
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Conformal rescaling on the fixed tangent bundle of C02.13. -/

namespace Geo0701.ConformalMetric.Specs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.BundleData
open SmoothManifolds.FrameData (VectorSmoothAt)
open PseudoMetricData.Specs (PseudoMetric conformalForm differential sharp metricTrace)
open LinearMap (BilinForm)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem expTwo_smoothAt (f : GlobalSmooth S) (p : M) :
    VectorSmoothAt S.smoothStructure.val (fun q => Real.exp (2 * f.val q)) p := by
  have hf := (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp f.property p
  have hv := (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hf
  exact (show VectorSmoothAt S.smoothStructure.val f.val p from hv).postcomp
    ((contDiff_const.mul contDiff_id).exp :
      ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ => Real.exp (2 * r)))

/-- The globally smooth conformal scale (e^{2f}). -/
noncomputable def expTwo (f : GlobalSmooth S) : GlobalSmooth S :=
  ⟨fun p => Real.exp (2 * f.val p),
    (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr fun p =>
      (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr (expTwo_smoothAt f p)⟩

/-- Multiply the original fiber pairing by the positive conformal scale. -/
noncomputable def rescale (g : PseudoMetric S) (f : GlobalSmooth S) : PseudoMetric S where
  form := conformalForm g f
  symmetric p x y := by
    simp only [conformalForm, LinearMap.smul_apply, smul_eq_mul, g.symmetric p x y]
  nondegenerate p := by
    have hne := Real.exp_ne_zero (2 * f.val p)
    constructor
    · intro x hx
      apply (g.nondegenerate p).1 x
      intro y
      have hxy := hx y
      simp only [conformalForm, LinearMap.smul_apply, smul_eq_mul] at hxy
      exact (mul_eq_zero.mp hxy).resolve_left hne
    · intro y hy
      apply (g.nondegenerate p).2 y
      intro x
      have hxy := hy x
      simp only [conformalForm, LinearMap.smul_apply, smul_eq_mul] at hxy
      exact (mul_eq_zero.mp hxy).resolve_left hne
  smooth i j k := by
    intro p hp
    exact ((expTwo_smoothAt f p).prod (g.smooth i j k p hp)).postcomp
      (contDiff_fst.mul contDiff_snd)

abbrev expTwoType := type_of% (@expTwo.{u})
abbrev rescaleType := type_of% (@rescale.{u})

/-- The fiber pairing of the rescaled metric is the conformal form. -/
def rescale_formType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S) (p : M),
    (rescale g f).form p = conformalForm g f p

/-- Raising a covector with the new metric scales its raised vector by (e^{-2f}). -/
def rescale_sharpType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S) (p : M)
    (α : Module.Dual ℝ (TangentSpace S p)),
    sharp (rescale g f) p α = Real.exp (-(2 * f.val p)) • sharp g p α

/-- The inverse pairing on two covectors has scale (e^{-2f}). -/
def rescale_inversePairingType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S) (p : M)
    (α β : Module.Dual ℝ (TangentSpace S p)),
    α (sharp (rescale g f) p β) = Real.exp (-(2 * f.val p)) * α (sharp g p β)

/-- Every metric trace on the tangent fiber has scale (e^{-2f}). -/
def rescale_metricTraceType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S) (p : M) (B : BilinForm ℝ (TangentSpace S p)),
    metricTrace (rescale g f) p B = Real.exp (-(2 * f.val p)) * metricTrace g p B

/-- The intrinsic scalar differential satisfies the exponential chain rule. -/
def differential_expTwoType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (f : GlobalSmooth S) (p : M),
    differential (expTwo f) p = (2 * Real.exp (2 * f.val p)) • differential f p

end Geo0701.ConformalMetric.Specs
