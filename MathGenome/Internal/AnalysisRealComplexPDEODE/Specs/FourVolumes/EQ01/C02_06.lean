import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Triple
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace FourVolumes.EQ01.C02_06
open MeasureTheory Triple.Spec Forms.Spec Set Filter
open scoped ContDiff Topology
universe a b c
variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t})
  (A : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜)
  (f : Lp (Antidual 𝕜 V) 2 (Time.timeMeasure T)) (g : H)
  (u : Lp V 2 (Time.timeMeasure T))

def identityAt (φ ψ : ℝ → V) : Prop :=
  (∫ t, -(J i (u t) (ψ t)) + A t (u t) (φ t) ∂Time.timeMeasure T) =
    (∫ t, f t (φ t) ∂Time.timeMeasure T) + j i g (φ 0)

def fullTests [NormedSpace ℝ V] : Prop :=
  ∀ φ : ℝ → V, ContDiffOn ℝ 1 φ (Icc 0 T.val) → φ T.val = 0 →
    identityAt i T A f g u φ (derivWithin φ (Icc 0 T.val))

def scalarTests [NormedSpace ℝ V] : Prop :=
  ∀ (η : ℝ → ℝ), ContDiff ℝ ∞ η → η =ᶠ[𝓝 T.val] 0 → ∀ v : V,
    identityAt i T A f g u (fun t => η t • v) (fun t => deriv η t • v)

def solution (M : ℝ) : Prop :=
  ∃ d : Lp (Antidual 𝕜 V) 2 (Time.timeMeasure T),
    IsEnergySolution i T (action A M) f g (WithLp.toLp 2 (u,d))

def statement : Prop :=
  ∀ {𝕜 : Type a} {V : Type b} {H : Type c} [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (i : HilbertTriple 𝕜 V H) (T : {t : ℝ // 0 < t})
    (A : ℝ → V →ₗ[𝕜] V →ₗ⋆[𝕜] 𝕜) (M : ℝ),
    MeasurableFamily T A M →
    ∀ (f : Lp (Antidual 𝕜 V) 2 (Time.timeMeasure T)) (g : H)
      (u : Lp V 2 (Time.timeMeasure T)),
    letI := NormedSpace.restrictScalars ℝ 𝕜 V
    (fullTests i T A f g u ↔ solution i T A f g u M) ∧
    (scalarTests i T A f g u ↔ solution i T A f g u M)
end FourVolumes.EQ01.C02_06
