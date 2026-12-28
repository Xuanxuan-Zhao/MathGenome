import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C04_01
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C06.DiscontinuityCriterion

namespace Specs.FourVolumeAnalysis.AN02.Integration
open Specs.D04.C06.DarbouxIntegral.Model
open Specs.D04.C06.NullCovers.Model
open Specs.D04.C06.DiscontinuityCriterion.Model

/-- The mesh threshold in HasTaggedIntegral is uniform over grids and tags. -/
def darbouxTaggedCriteriaType : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (f : E n → ℝ) (Q : Box n), Bounded f Q → Nondegenerate Q →
    (Integrable f Q ↔ GapCriterion f Q) ∧
    (Integrable f Q ↔ ∃ I, HasTaggedIntegral f Q I) ∧
    ∀ I, HasTaggedIntegral f Q I → ∃ h : Integrable f Q, I = integral f Q h

def discontinuityCriterionType : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (f : E n → ℝ) (Q : Box n), Bounded f Q →
    (Integrable f Q ↔ Null (discontinuitySet f Q))

def integrableOfContinuousOnType : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (f : E n → ℝ) (Q : Box n),
    ContinuousOn f (carrier Q) → Integrable f Q

end Specs.FourVolumeAnalysis.AN02.Integration
