import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Triple
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace FourVolumes.EQ01.D02_10.Spec
open Triple.Spec Forms.Spec MeasureTheory Set
universe v w

def regularity : Prop :=
  ∀ {V : Type v} {H : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (i : HilbertTriple ℝ V H) (T : {t : ℝ // 0 < t})
    (a : ℝ → V →ₗ[ℝ] V →ₗ⋆[ℝ] ℝ) (M α : ℝ),
    0 ≤ M → MeasurableFamily T a M → ShiftedCoercive i T a 0 α →
    ∀ (x : H) (f : Lp (Antidual ℝ V) 2 (Time.timeMeasure T)),
    (∃! p, IsEnergySolution i T (action a M) f x p) ∧
    ∀ p, IsEnergySolution i T (action a M) f x p →
    ∃ g : Lp (Antidual ℝ V) 2 (Time.timeMeasure T),
      (∀ᵐ t ∂Time.timeMeasure T, ∀ y, g t y = a t (p.ofLp.1 t) y) ∧
      ‖g‖ ≤ M * ‖p.ofLp.1‖ ∧
      HasEnergyDeriv i T p.ofLp.1 p.ofLp.2 ∧ p.ofLp.2 = f - g

noncomputable def mult (s h : ℝ) := Real.exp (-h - s*h - h^2/2)

def scalar : Prop :=
  ∀ T : {t : ℝ // 0 < t},
    ∃ a : ℝ → ℝ →ₗ[ℝ] ℝ →ₗ⋆[ℝ] ℝ,
      (∀ t v w, a t v w = (1+t)*v*w) ∧ MeasurableFamily T a (1+T.val) ∧
      (∀ t ∈ Icc 0 T.val, ∀ v, ‖v‖^2 ≤ a t v v) ∧
      (∀ s ∈ Icc 0 T.val, ∀ x : ℝ,
        mult s 0 * x = x ∧
        (∀ h ∈ Icc 0 (T.val-s), HasDerivAt (fun r => mult s r * x)
          (-(1+(s+h)) * (mult s h * x)) h) ∧
        (∀ u : ℝ → ℝ, u 0 = x →
          (∀ h ∈ Icc 0 (T.val-s), HasDerivAt u (-(1+(s+h)) * u h) h) →
          ∀ h ∈ Icc 0 (T.val-s), u h = mult s h * x)) ∧
      ∃ s h : ℝ, 0 < s ∧ 0 < h ∧ s+h ≤ T.val ∧ mult s h ≠ mult 0 h
end FourVolumes.EQ01.D02_10.Spec
