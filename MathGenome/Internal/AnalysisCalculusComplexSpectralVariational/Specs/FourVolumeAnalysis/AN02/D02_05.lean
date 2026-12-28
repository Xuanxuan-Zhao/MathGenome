import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.DerivativeTails
import Mathlib.Analysis.Calculus.ContDiff.Defs

namespace Specs.FourVolumeAnalysis.AN02
open Specs.D04.C06.DarbouxIntegral.Model Specs.D04.C06.ImproperExhaustions.Model
open FiniteIntegral Filter Topology Metric Set

def improperDifferentiationType : Prop :=
  ∀ {n : ℕ} {Ω : Set (E n)} {K : ℕ → Set (E n)}
    {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ V)
    (p₀ : P) (r : ℝ) (f : E n → P → V) (Φ : ℕ → P → V),
  let B := closedBall p₀ r
  let D := fun j => fderiv ℝ (Φ j)
  IsOpen Ω → RegularExhaustion Ω K → 0 < r →
  (∀ j, ∃ U, IsOpen U ∧ B ⊆ U ∧ ContDiffOn ℝ 1 (Φ j) U) →
  (∀ j p, p ∈ B → CoordIntegrableValue b (fun x : K j => f x p) ∧
    Φ j p = coordIntegralValue b (fun x : K j => f x p) ∧
    ∀ v, CoordIntegrableValue b (fun x : K j => fderiv ℝ (f x) p v) ∧
      D j p v = coordIntegralValue b (fun x : K j => fderiv ℝ (f x) p v)) →
  (∀ L, (∃ a, Tendsto (fun j => Φ j p₀) atTop (𝓝 a)) →
    TendstoUniformlyOn D L atTop B →
    ∃ F, TendstoUniformlyOn Φ F atTop B ∧ ContinuousOn L B ∧
      ContDiffOn ℝ 1 F (interior B) ∧ ∀ p ∈ interior B, HasFDerivAt F (L p) p) ∧
  (∀ M : E n → ℝ, AbsolutelyConvergent Ω M → (∀ x ∈ Ω, 0 ≤ M x) →
    (∀ x ∈ Ω, ∀ p ∈ B, ‖fderiv ℝ (f x) p‖ ≤ M x) →
    UniformCauchySeqOn D atTop B ∧ ∃ L, TendstoUniformlyOn D L atTop B)

end Specs.FourVolumeAnalysis.AN02
