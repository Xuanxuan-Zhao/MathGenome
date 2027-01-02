import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletSpectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
namespace IndexGeometry.GEO12.DirichletKernels.Galerkin

def WeakEvolutionPrinciple : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    {J : H →L[ℝ] L} {a b : ℝ} {c β γ : ℝ} (_ : Dirichlet.Expansion J c)
    (_ : a ≤ b) (_ : 0 < β) (_ : 0 ≤ γ)
    (B : ℝ → H →L[ℝ] H →L[ℝ] ℝ) (_ : ContinuousOn B (Icc a b))
    (_ : ∀ t ∈ Icc a b, ∀ y, β * ‖y‖^2 ≤ B t y y + γ * ‖J y‖^2) (x : L),
    ∃ z : ℝ → H, MemLp z 2 (volume.restrict (Icc a b)) ∧
      ∀ φ ψ : ℝ → ℝ, ContinuousOn ψ (Icc a b) →
      (∀ t ∈ Icc a b, HasDerivWithinAt φ (ψ t) (Icc a b) t) → φ b = 0 →
      ∀ y, (∫ t in a..b, φ t * B t (z t) y - ψ t * inner ℝ (J y) (J (z t))) =
        φ a * inner ℝ (J y) x

def energyTraceType : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    {J : H →L[ℝ] L} {a b c : ℝ}, Dirichlet.Expansion J c → a ≤ b →
    ∀ (x : L) (z : ℝ → H) (F : ℝ → H →L[ℝ] ℝ),
    MemLp z 2 (volume.restrict (Icc a b)) →
    MemLp F 2 (volume.restrict (Icc a b)) →
    (∀ φ ψ : ℝ → ℝ, ContinuousOn ψ (Icc a b) →
      (∀ t ∈ Icc a b, HasDerivWithinAt φ (ψ t) (Icc a b) t) → φ b = 0 →
      ∀ y, (∫ t in a..b, φ t * F t y - ψ t * inner ℝ (J y) (J (z t))) =
        φ a * inner ℝ (J y) x) →
    ∃ U : ℝ → L, ContinuousOn U (Icc a b) ∧
      U =ᵐ[volume.restrict (Icc a b)] (fun t => J (z t)) ∧ U a = x ∧
      (∀ y, ∀ t ∈ Icc a b, inner ℝ (J y) (U t) =
        inner ℝ (J y) x - ∫ r in a..t, F r y) ∧
      ∀ t ∈ Icc a b, ‖U t‖^2 = ‖x‖^2 - 2 * ∫ r in a..t, F r (z r)

end IndexGeometry.GEO12.DirichletKernels.Galerkin
