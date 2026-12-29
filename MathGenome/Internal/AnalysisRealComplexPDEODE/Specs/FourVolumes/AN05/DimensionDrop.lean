import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_NULLSTELLENSATZ
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C01_IMPLICIT

open Filter Topology Metric Module
namespace FourVolumes.AN05.Expected

/-- A maximal rank point admits product coordinates. In these coordinates the
map is a graph over the first factor, so every nonempty fiber in the chart
is a copy of the second ball (an equal-radius polydisc in the Pi norm). -/
def holomorphicConstantRank : Prop :=
  ∀ {n m r : ℕ} {U : Set (Cn n)} {f : Cn n → Cn m} {a : Cn n},
    HolomorphicMapOn f U → a ∈ U →
    finrank ℂ (fderiv ℂ f a).range = r →
    (∀ x ∈ U, finrank ℂ (fderiv ℂ f x).range ≤ r) →
    ∃ (p : Cn m →L[ℂ] Cn r) (q : Cn n →L[ℂ] Cn (n-r))
      (V : Set (Cn n)) (ε : ℝ) (g : Cn r × Cn (n-r) → Cn n) (h : Cn r → Cn m),
      let F := fun x => (p (f x), q x)
      let B := ball (p (f a)) ε
      let D := ball (q a) ε
      0 < ε ∧ IsOpen V ∧ a ∈ V ∧ V ⊆ U ∧
      DifferentiableOn ℂ F V ∧ DifferentiableOn ℂ g (B ×ˢ D) ∧
      Set.MapsTo F V (B ×ˢ D) ∧ Set.MapsTo g (B ×ˢ D) V ∧
      Set.LeftInvOn g F V ∧ Set.LeftInvOn F g (B ×ˢ D) ∧
      HolomorphicMapOn h B ∧ Set.LeftInvOn p h B ∧
      ∀ y ∈ B, ∀ z ∈ D, f (g (y,z)) = h y

def dimensionDrop : Prop :=
  ∀ {n : ℕ} {a : Cn n} (S T : AnalyticSetGerm a), IrreducibleGerm S → T < S →
    ∀ d, GermDimension S d → ∀ k ∈ NearbyRegularDimensions T, k < d

end FourVolumes.AN05.Expected
