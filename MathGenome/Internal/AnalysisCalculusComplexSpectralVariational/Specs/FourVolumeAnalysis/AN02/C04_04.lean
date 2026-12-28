import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C04_01
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C06.DarbouxFubini

namespace Specs.FourVolumeAnalysis.AN02.Integration
open Specs.D04.C06.DarbouxIntegral.Model Specs.D04.C06.DarbouxFubini.Model
open Specs.D04.C06.NullCovers.Model

/-- AN02-C04-04. Integrability includes boundedness. The ordinary outer
functions are specified only on the corresponding closed box. -/
def darbouxFubiniType : Prop :=
  ∀ {p q : ℕ}, 0 < p → 0 < q → ∀ (A : Box p) (B : Box q),
    Nondegenerate A → Nondegenerate B →
    ∀ (f : E (p + q) → ℝ) (hf : Integrable f (productBox A B)),
    (∃ (hl : Integrable (lowerSlice f B) A) (hu : Integrable (upperSlice f B) A),
      integral (lowerSlice f B) A hl = integral f (productBox A B) hf ∧
      integral (upperSlice f B) A hu = integral f (productBox A B) hf) ∧
    (∃ (hl : Integrable (lowerSliceReverse f A) B) (hu : Integrable (upperSliceReverse f A) B),
      integral (lowerSliceReverse f A) B hl = integral f (productBox A B) hf ∧
      integral (upperSliceReverse f A) B hu = integral f (productBox A B) hf) ∧
    Null {x | x ∈ carrier A ∧ lowerSlice f B x < upperSlice f B x} ∧
    Null {y | y ∈ carrier B ∧ lowerSliceReverse f A y < upperSliceReverse f A y} ∧
    (∀ hs : ∀ x ∈ carrier A, Integrable (fun y => f (productPoint x y)) B,
      ∃ (g : E p → ℝ) (hg : Integrable g A),
        (∀ x (hx : x ∈ carrier A), g x = integral _ B (hs x hx)) ∧
        integral g A hg = integral f (productBox A B) hf) ∧
    (∀ hs : ∀ y ∈ carrier B, Integrable (fun x => f (productPoint x y)) A,
      ∃ (g : E q → ℝ) (hg : Integrable g B),
        (∀ y (hy : y ∈ carrier B), g y = integral _ A (hs y hy)) ∧
        integral g B hg = integral f (productBox A B) hf)

end Specs.FourVolumeAnalysis.AN02.Integration
