import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C04_04

namespace Specs.FourVolumeAnalysis.AN02.Integration
open Specs.D04.C06.DarbouxIntegral.Model Specs.D04.C06.DarbouxFubini.Model

/-- AN02-C04-05. Only values on A matter. The Boolean selector has no
regularity restriction and can choose the upper endpoint independently. -/
def fillExceptionalSlicesType : Prop :=
  ∀ {p q : ℕ}, 0 < p → 0 < q → ∀ (A : Box p) (B : Box q),
    Nondegenerate A → Nondegenerate B →
    ∀ (f : E (p + q) → ℝ) (hf : Integrable f (productBox A B)),
    (∀ k : E p → ℝ, (∀ x ∈ carrier A, lowerSlice f B x ≤ k x ∧ k x ≤ upperSlice f B x) →
      ∃ hk : Integrable k A, integral k A hk = integral f (productBox A B) hf) ∧
    (∀ takeUpper : E p → Bool, ∃ (k : E p → ℝ) (hk : Integrable k A),
      (∀ x ∈ carrier A, k x = if takeUpper x then upperSlice f B x else lowerSlice f B x) ∧
      (∀ x ∈ carrier A, ∀ hs : Integrable (fun y => f (productPoint x y)) B,
        k x = integral _ B hs) ∧
      integral k A hk = integral f (productBox A B) hf)

end Specs.FourVolumeAnalysis.AN02.Integration
