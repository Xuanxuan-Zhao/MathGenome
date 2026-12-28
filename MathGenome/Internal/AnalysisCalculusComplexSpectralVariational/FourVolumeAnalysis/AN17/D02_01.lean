import MathGenome.Internal.VariationalMethods.VariationalNotes.Existence.HilbertProjection

open VariationalNotes.Existence
universe u

namespace FourVolumeAnalysis.AN17

theorem projectionClosedConvex :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : Set H) (hne : K.Nonempty) (hc : IsClosed K) (hv : Convex ℝ K),
    let P := realProjection K hne hc hv
    (∀ x : H, ∃! p : H, p ∈ K ∧ ∀ v ∈ K, ‖x - p‖ ≤ ‖x - v‖) ∧
    (∀ x : H, P x ∈ K ∧ ∀ v ∈ K, ‖x - P x‖ ≤ ‖x - v‖) ∧
    (∀ x p : H, p = P x ↔ p ∈ K ∧ ∀ v ∈ K, inner ℝ (x - p) (v - p) ≤ 0) ∧
    (∀ x y : H, ‖P x - P y‖ ^ 2 ≤ inner ℝ (x - y) (P x - P y)) ∧
    LipschitzWith 1 P := by
  intro H _ _ _ K hne hc hv
  refine ⟨realProjection_existsUnique K hne hc hv,
    realProjection_nearest K hne hc hv,
    realProjection_variational K hne hc hv, ?_,
    realProjection_nonexpansive K hne hc hv⟩
  intro x y
  rw [real_inner_comm]
  exact realProjection_firm K hne hc hv x y

end FourVolumeAnalysis.AN17
