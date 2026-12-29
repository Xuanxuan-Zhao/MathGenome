import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Barrier

open Set FourVolumes.EQ02
open scoped RealInnerProductSpace
namespace Specs.FourVolumes.EQ02.C06

local notation "V" n:max => EuclideanSpace ℝ (Fin n)

/-- It suffices to impose the local one-sided Lipschitz estimate around
points of K. Nearby times are taken relative to the time interval T. -/
def exteriorInvariance : Prop :=
  ∀ {n : ℕ} (T : Set ℝ) (U : Set (ℝ × V n)) (f : ℝ → V n → V n) (K : Set (V n)),
    K.Nonempty → IsClosed K → BarrierField T U f → T ×ˢ K ⊆ U →
    (∀ a ∈ T, ∀ w ∈ K, ∃ r : ℝ, 0 < r ∧ ∃ L : ℝ,
      ∀ t ∈ T, dist t a < r → ∀ y z : V n, dist y w < r → dist z w < r →
      (t,y) ∈ U → (t,z) ∈ U →
      ⟪y - z, f t y - f t z⟫ ≤ L * ‖y - z‖ ^ 2) →
    (∀ t ∈ T, ∀ z p, ExteriorBallAt K z p → ⟪p - z, f t z⟫ ≤ 0) →
    ∀ (I : Set ℝ) (x : ℝ → V n), ClassicalSolution U f I x →
    ∀ s ∈ I, x s ∈ K → ∀ b ∈ I, s ≤ b → x b ∈ K

end Specs.FourVolumes.EQ02.C06
