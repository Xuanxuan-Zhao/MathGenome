import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.ProjectedIteration

universe u
namespace Specs.FourVolumeAnalysis.AN17

def solutionStability : Prop :=
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (K : Set H), K.Nonempty → IsClosed K → Convex ℝ K →
    ∀ (a c : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) (M α N β : ℝ),
    (∀ x y, |a x y| ≤ M * ‖x‖ * ‖y‖) →
    0 < α → (∀ x, α * ‖x‖ ^ 2 ≤ a x x) →
    (∀ x y, |c x y| ≤ N * ‖x‖ * ‖y‖) →
    0 < β → (∀ x, β * ‖x‖ ^ 2 ≤ c x x) →
    ∀ (f g : H →L[ℝ] ℝ) (w z : H), w ∈ K → z ∈ K →
    (∀ v ∈ K, f (v - w) ≤ a w (v - w)) →
    (∀ v ∈ K, g (v - z) ≤ c z (v - z)) →
    let D := sSup {t : ℝ | ∃ x y : H, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ t = |a x y - c x y|}
    ‖w - z‖ ≤ α⁻¹ * (‖f - g‖ + D * ‖z‖) ∧
    (a = c → ‖w - z‖ ≤ α⁻¹ * ‖f - g‖)

def projectionIterationErrors : Prop :=
  projectedIteration.{u} ∧
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [Subsingleton H] (T : H → H) (x w : H) (j : ℕ), ‖T^[j] x - w‖ = 0

end Specs.FourVolumeAnalysis.AN17
