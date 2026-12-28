import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C04_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C04_01
import MathGenome.Internal.MultivariableAnalysis.D04.C06.ExceptionalSets

namespace FourVolumeAnalysis.AN02.Integration
open D04

variable {n : ℕ}

theorem darbouxTaggedCriteria (_hn : 0 < n) (f : E n → ℝ) (Q : Box n)
    (hb : Bounded f Q) (hq : Nondegenerate Q) :
    (Integrable f Q ↔ Darboux.GapCriterion f Q) ∧
    (Integrable f Q ↔ ∃ I, Darboux.HasTaggedIntegral f Q I) ∧
    ∀ I, Darboux.HasTaggedIntegral f Q I → ∃ h : Integrable f Q, I = integral f Q h :=
  Darboux.equivalent_criteria f Q hb hq

theorem discontinuityCriterion (hn : 0 < n) (f : E n → ℝ) (Q : Box n)
    (hb : Bounded f Q) :
    Integrable f Q ↔ Null (DiscontinuityCriterion.discontinuitySet f Q) :=
  DiscontinuityCriterion.integrable_iff_null_discontinuitySet hn f Q hb

/-- Compactness gives boundedness and relative continuity makes the
discontinuity set empty, including when a side has length zero. -/
theorem integrableOfContinuousOn (hn : 0 < n) (f : E n → ℝ) (Q : Box n)
    (hf : ContinuousOn f (carrier Q)) : Integrable f Q :=
  ExceptionalSets.integrable_continuous hn Q f hf

end FourVolumeAnalysis.AN02.Integration
