import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTGibbsData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTInterpolation
import Mathlib.Analysis.Convex.Function

open scoped ENNReal
namespace A056.OT.Spec

def confiningConvexity : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {K : ℝ}, 0 < K → ∀ {V : E d → ℝ}, Continuous V →
    ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2) →
    ∀ (h₀ : 0 < gibbsMass V) (hfin : gibbsMass V < ∞)
      (μ ν : Pp (E d) 2 (by norm_num)) (γ : unitInterval → Pp (E d) 2 (by norm_num)),
      relativeEntropy μ.law (gibbsLaw V h₀ hfin) < ⊤ →
      relativeEntropy ν.law (gibbsLaw V h₀ hfin) < ⊤ →
      IsWpGeodesicFrom μ ν γ →
      KConvexAlong K (fun ξ => relativeEntropy ξ.law (gibbsLaw V h₀ hfin)) μ ν γ

end A056.OT.Spec
