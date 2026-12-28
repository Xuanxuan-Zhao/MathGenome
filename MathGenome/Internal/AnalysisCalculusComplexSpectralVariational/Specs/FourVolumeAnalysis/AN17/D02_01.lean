import MathGenome.Internal.VariationalMethods.VariationalNotes.Existence.HilbertProjection

open VariationalNotes.Existence
universe u

namespace Specs.FourVolumeAnalysis.AN17

def projectionClosedConvex : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : Set H) (hne : K.Nonempty) (hc : IsClosed K) (hv : Convex ℝ K),
    let P := realProjection K hne hc hv
    (∀ x : H, ∃! p : H, p ∈ K ∧ ∀ v ∈ K, ‖x - p‖ ≤ ‖x - v‖) ∧
    (∀ x : H, P x ∈ K ∧ ∀ v ∈ K, ‖x - P x‖ ≤ ‖x - v‖) ∧
    (∀ x p : H, p = P x ↔ p ∈ K ∧ ∀ v ∈ K, inner ℝ (x - p) (v - p) ≤ 0) ∧
    (∀ x y : H, ‖P x - P y‖ ^ 2 ≤ inner ℝ (x - y) (P x - P y)) ∧
    LipschitzWith 1 P

end Specs.FourVolumeAnalysis.AN17
