import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTCompactEVI
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTOUCouplings

open MeasureTheory Set A056.Transport
namespace A056.OT.Mixture

def limitEVISpec : Prop :=
  ∀ {n : ℕ} {κ : ℝ}, 0 ≤ κ →
  ∀ (μ : Pp (E n) 2 one_le_two) (m : ℝ → Pp (E n) 2 one_le_two),
    (∀ t, 0 ≤ t → (m t).law = ouFlow κ t μ.law) →
    ∀ [d : MetricSpace (Pp (E n) 2 one_le_two)], d.dist = Wp →
    let F := fun ξ : Pp (E n) 2 one_le_two => freeEnergy (ouPotential κ) ξ.law
    EVI F κ m ∧
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → AC m a b) ∧
    (∀ t, 0 < t → F (m t) ≠ ⊤ ∧ F (m t) ≠ ⊥) ∧
    (∀ a b : ℝ, 0 < a → a ≤ b → ∃ C : ℝ, ∀ t ∈ Icc a b, |(F (m t)).toReal| ≤ C) ∧
    ∀ ν, F ν ≠ ⊤ → ∀ a b : ℝ, 0 < a → a ≤ b →
      (Wp (m b) ν ^ 2 - Wp (m a) ν ^ 2) / 2 +
        (∫ t in a..b, κ / 2 * Wp (m t) ν ^ 2 + (F (m t)).toReal) ≤
          (b - a) * (F ν).toReal

end A056.OT.Mixture
