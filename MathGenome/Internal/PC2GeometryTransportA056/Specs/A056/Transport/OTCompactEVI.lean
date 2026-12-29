import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTFlowComparison
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D02_07
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C06_05

open MeasureTheory Set A056.Transport
namespace A056.OT.Mixture

def compactEVISpec : Prop :=
  ∀ {n : ℕ} {μ : ProbabilityMeasure (E n)}, BoundedLaw μ → ∀ {κ : ℝ}, 0 ≤ κ →
  ∃ m : ℝ → Pp (E n) 2 one_le_two,
    (∀ t, 0 < t → (m t).law = ouFlow κ t μ) ∧
    let F := fun ξ : Pp (E n) 2 one_le_two => freeEnergy (ouPotential κ) ξ.law
    (∀ t, 0 < t → F (m t) ≠ ⊤ ∧ F (m t) ≠ ⊥) ∧
    (∀ [d : MetricSpace (Pp (E n) 2 one_le_two)], d.dist = Wp →
      ∀ a b : ℝ, 0 < a → a ≤ b → AC2 m a b) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → IntervalIntegrable (fun t => (F (m t)).toReal) volume a b) ∧
    ∀ ν, F ν ≠ ⊤ →
      (∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∃ v : ℝ,
        HasDerivAt (fun r => Wp (m r) ν ^ 2) v t ∧
        v / 2 + κ / 2 * Wp (m t) ν ^ 2 ≤ (F ν).toReal - (F (m t)).toReal) ∧
      ∀ a b : ℝ, 0 < a → a ≤ b →
        (Wp (m b) ν ^ 2 - Wp (m a) ν ^ 2) / 2 +
          (∫ t in a..b, κ / 2 * Wp (m t) ν ^ 2 + (F (m t)).toReal) ≤
            (b - a) * (F ν).toReal

end A056.OT.Mixture
