import MathGenome.Internal.VariationalMethods.VariationalNotes.Existence.Stampacchia

universe u
namespace FourVolumeAnalysis.AN17

/-- AN17-D02-02. Stampacchia's coercive-form inequality. -/
theorem stampacchia {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : Set H) (hne : K.Nonempty) (hcl : IsClosed K) (hcv : Convex ℝ K)
    (a : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (M α : ℝ)
    (hb : ∀ x y, |a x y| ≤ M * ‖x‖ * ‖y‖)
    (hα : 0 < α) (hc : ∀ x, α * ‖x‖ ^ 2 ≤ a x x) (ℓ : H →L[ℝ] ℝ) :
    (∃! u : H, u ∈ K ∧ ∀ v ∈ K, ℓ (v - u) ≤ a u (v - u)) ∧
    ((∀ x y, a x y = a y x) → ∀ u ∈ K,
      ((∀ v ∈ K, ℓ (v - u) ≤ a u (v - u)) ↔
        ∀ v ∈ K, a u u / 2 - ℓ u ≤ a v v / 2 - ℓ v)) := by
  constructor
  · exact VariationalNotes.Existence.stampacchia_existsUnique K hne hcl hcv a M α hb hα hc ℓ
  · intro hsym u hu
    exact VariationalNotes.Existence.stampacchia_minimization_iff
      K hne hcl hcv a M α hb hα hc hsym ℓ u hu

end FourVolumeAnalysis.AN17
