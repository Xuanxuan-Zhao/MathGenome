import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTGibbsData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTMoments
import Mathlib.Analysis.Convex.Function

open MeasureTheory
open scoped ENNReal
namespace A056.OT.Spec

def confinement : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {K : ℝ}, 0 < K → ∀ {V : E d → ℝ}, Continuous V →
    ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2) →
    (∃ C : ℝ, ∀ x, K / 4 * ‖x‖ ^ 2 - C ≤ V x) ∧
    ∃ (h₀ : 0 < gibbsMass V) (hfin : gibbsMass V < ∞),
      HasFiniteMoment 2 (gibbsLaw V h₀ hfin) ∧
      Integrable V (gibbsLaw V h₀ hfin : Measure (E d))

end A056.OT.Spec
