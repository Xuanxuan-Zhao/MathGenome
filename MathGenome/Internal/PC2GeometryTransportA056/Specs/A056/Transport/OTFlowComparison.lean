import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTMixtureEstimates
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTVelocityFlow

open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
namespace A056.OT.Mixture

def pushSpec : Prop :=
  ∀ {n : ℕ} {μ : ProbabilityMeasure (E n)}, BoundedLaw μ → ∀ {κ : ℝ}, 0 ≤ κ →
    ∀ {a b s : ℝ}, 0 < a → s ∈ Icc a b →
    ∀ F : ℝ → E n → E n, (∀ x, F s x = x) →
    (∀ x r, r ∈ Icc a b → HasDerivWithinAt (fun u => F u x)
      (velocity μ κ r (F r x)) (Icc a b) r) →
    ∀ t ∈ Icc a b, IsTransportMap (ouFlow κ s μ) (ouFlow κ t μ) (F t)

/-- Eventual upper bounds by every strict majorant express the upper
right Dini derivative inequality even for extended limsups. -/
def comparisonSpec : Prop :=
  ∀ {n : ℕ} {μ : ProbabilityMeasure (E n)}, BoundedLaw μ → ∀ {κ : ℝ}, 0 ≤ κ →
    ∃ m : ℝ → Pp (E n) 2 (by norm_num),
      (∀ t, 0 < t → (m t).law = ouFlow κ t μ) ∧
      ∀ t, 0 < t → ∀ ν : Pp (E n) 2 (by norm_num), ∀ π, IsPowerOptimal (m t) ν π →
        let f := fun z : E n × E n => ⟪z.1 - z.2, velocity μ κ t z.1⟫
        Integrable f (π : Measure (E n × E n)) ∧
        ∀ c : ℝ, (∫ z, f z ∂(π : Measure (E n × E n))) < c →
        ∀ᶠ h : ℝ in 𝓝[>] 0, (Wp (m (t+h)) ν ^ 2 / 2 - Wp (m t) ν ^ 2 / 2) / h < c

end A056.OT.Mixture
