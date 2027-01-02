import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.HopfCoverFiltration

namespace IndexGeometry.TOP05.HopfSeries
open HopfRestrictionSpec

def coverTransgressionSpec : Prop :=
  ∀ (p : ℕ), Nat.Prime p → ∀ (I : Type) [Fintype I] [DecidableEq I]
    (A : Tables p I), Hopf A → ∀ U V, Extension A U V → ∀ G : Generator A U V,
      (∃ z, Principal G z (l G) ∧ differential A z ∈ Forms A U (l G + 1)) ∧
      ∀ b : ℕ, ∃ k ≥ b, 0 < k ∧ l G ∣ k ∧
        ∃ z, Principal G z k ∧ differential A z ∈ Forms A U (k + 1)

end IndexGeometry.TOP05.HopfSeries
