import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PlaneData

namespace A056.AffineTubeNetSpec

/-- The affine plane is b + V. Its distance function is the norm of
the normal component relative to b. The net lies in the intersection. -/
def affineTubeNet : Prop :=
  ∀ {N k : ℕ} (A : Set (E N)) (a b : E N) (V : G N k) {r η : ℝ},
    0 < r → 0 < η → η < 1 / 16 →
    (∀ x ∈ A ∩ Metric.ball a r, ‖perpProj V (x - b)‖ < η * r) →
    ∃ s : Finset (E N), (↑s : Set (E N)) ⊆ A ∩ Metric.ball a r ∧
      (s.card : ℝ) ≤ 16 ^ N / (4 * η) ^ k ∧
      (k = 0 → s.card ≤ 1) ∧
      ∀ x ∈ A ∩ Metric.ball a r, ∃ y ∈ s, dist x y < 4 * η * r

end A056.AffineTubeNetSpec
