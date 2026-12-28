import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.FiniteIntegral
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C06.ImproperExhaustions

noncomputable section
namespace Specs.FourVolumeAnalysis.AN02.DerivativeTails
open Specs.D04.C06.DarbouxIntegral.Model Specs.D04.C06.JordanRegions.Model
open Specs.D04.C06.ImproperExhaustions.Model FiniteIntegral Filter

/-- A represents the parameter derivative of the integrand and D the derivatives
of the truncations. Only their evaluation formulas on B are needed. -/
def derivativeTailsType : Prop :=
  ∀ {n : ℕ} {Ω : Set (E n)} {K : ℕ → Set (E n)}
    {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ V)
    (B : Set P) (A : E n → P → P →L[ℝ] V) (D : ℕ → P → P →L[ℝ] V) (M : E n → ℝ),
  IsOpen Ω → RegularExhaustion Ω K →
  (∀ j p, p ∈ B → ∀ v, CoordIntegrableValue b (fun x : K j => A x p v) ∧
    D j p v = coordIntegralValue b (fun x : K j => A x p v)) →
  AbsolutelyConvergent Ω M → (∀ x ∈ Ω, 0 ≤ M x) →
  (∀ x ∈ Ω, ∀ p ∈ B, ‖A x p‖ ≤ M x) →
  (∀ j k : ℕ, j ≤ k → ∀ p ∈ B, ‖D k p - D j p‖ ≤
    regionIntegral (fun x : (K k \ K j : Set (E n)) => M x)) ∧
  (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ j,
    regionIntegral (fun x : (K k \ K j : Set (E n)) => M x) < ε) ∧
  UniformCauchySeqOn D atTop B ∧ ∃ L, TendstoUniformlyOn D L atTop B

end Specs.FourVolumeAnalysis.AN02.DerivativeTails
