import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PascalOrbits

open scoped Polynomial

namespace ShiftLimits.Classical.ClPascalSpec

open OrdinaryV89.PascalOrbitsSpec (Torus step observable)

/-- The step defines a continuous map on the nonempty compact torus. -/
def continuousStep : Prop :=
  ∀ D : ℕ, Continuous (step D)

/-- The first coordinate character is a continuous complex observable. -/
def continuousObservable : Prop :=
  ∀ D : ℕ, Continuous (observable D)

/-- One initial point gives the polynomial phase at every nonnegative time. -/
def realizesPolynomial : Prop :=
  ∀ (D : ℕ) (P : ℝ[X]), P.natDegree ≤ D →
    ∃ x : Torus D, ∀ j : ℕ, observable D ((step D)^[j] x) =
      Complex.exp ((2 * Real.pi * P.eval (j : ℝ) : ℝ) * Complex.I)

/-- The finite product uses the maximum of the coordinate distances. -/
def iterateDistanceBound : Prop :=
  ∀ (D j : ℕ) (x y : Torus D),
    dist ((step D)^[j] x) ((step D)^[j] y) ≤ (1 + (j : ℝ)) ^ D * dist x y

/-- For each fixed degree and accuracy, the cardinality bound is uniform in
the orbit length. The orbit balls use the times `0 ≤ j < m`. -/
def orbitNetBound : Prop :=
  ∀ (D : ℕ) (δ : ℝ), 0 < δ →
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, ∃ s : Finset (Torus D),
      (Set.univ : Set (Torus D)) ⊆ ⋃ x ∈ s, LocalUniformity.orbitBall (step D) m δ x ∧
      s.card ≤ C * (1 + m) ^ (D * (D + 1))

/-- Zero topological entropy in the paper's orbit-net convention. -/
def zeroEntropy : Prop :=
  ∀ D : ℕ, LocalUniformity.HasZeroOrbitBallEntropy (step D)

end ShiftLimits.Classical.ClPascalSpec
