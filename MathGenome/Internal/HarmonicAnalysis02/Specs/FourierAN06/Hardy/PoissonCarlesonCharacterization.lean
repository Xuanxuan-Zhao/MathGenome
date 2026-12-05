import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.PoissonCarlesonData
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.CubeBMO

/-! The complete Poisson–Carleson characterization in AN-06, Theorem 14.4. -/

open MeasureTheory
open scoped ENNReal

namespace Specs.FourierAN06.Hardy

open Specs.AN06.Fourier (Euclidean)
open Specs.AN06.Hardy (BMO BMOFunction classOf)
open Specs.FourierAN06.Testing (cubeBMOENormValue)

/-- The weighted condition is automatic for BMO. On the weighted domain,
the full box supremum is finite exactly on BMO and its square root is
uniformly comparable with the cube seminorm. -/
def PoissonCarlesonCharacterization : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
    ∀ b : Euclidean d → ℂ, LocallyIntegrable b volume →
      (cubeBMOENormValue b < ∞ → PoissonWeightedIntegrable b) ∧
      (PoissonWeightedIntegrable b →
        (cubeBMOENormValue b < ∞ ↔ poissonCarlesonSq b < ∞) ∧
        poissonCarlesonENorm b ≤ ENNReal.ofReal C₁ * cubeBMOENormValue b ∧
        cubeBMOENormValue b ≤ ENNReal.ofReal C₂ * poissonCarlesonENorm b)

/-- Constants belong to the weighted domain and have both seminorms zero. -/
def PoissonCarlesonConstants : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ c : ℂ,
    PoissonWeightedIntegrable (fun _ : Euclidean d => c) ∧
    cubeBMOENormValue (fun _ : Euclidean d => c) = 0 ∧
    poissonCarlesonENorm (fun _ : Euclidean d => c) = 0

/-- The weighted domain and the two seminorms on that domain respect
almost-everywhere equality up to a constant. -/
def PoissonCarlesonRepresentativeInvariant : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ b g : Euclidean d → ℂ,
    (∃ c : ℂ, ∀ᵐ x ∂volume, b x - g x = c) →
    (PoissonWeightedIntegrable b ↔ PoissonWeightedIntegrable g) ∧
    (PoissonWeightedIntegrable g →
      cubeBMOENormValue b = cubeBMOENormValue g ∧
      poissonCarlesonENorm b = poissonCarlesonENorm g)

/-- Both quantities are well defined on the canonical BMO quotient. -/
def PoissonCarlesonQuotient : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ N B : BMO d → ℝ≥0∞, ∀ b : BMOFunction d,
    N (classOf b) = cubeBMOENormValue b.val ∧
    B (classOf b) = poissonCarlesonENorm b.val

end Specs.FourierAN06.Hardy
