import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Evolution
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Semigroups.SemigroupGrowthAndGenerator
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.Semigroups.LaplaceResolvent

open ExpandedFA ExpandedFA.Semigroups MeasureTheory Set
open Unbounded.OperatorDomainsSpec LaplaceResolventSpec
open scoped NNReal

namespace FourVolumes.EQ01.SemigroupFacts.Expected

-- The growth library uses C0SemigroupSpec.generatorValue, definitionally
universe u v
-- Evolution.Expected.GeneratorValue on the entire derivative domain.
def strong_continuity : Prop := SemigroupGrowthSpec.StrongContinuityExpected.{u,v}
def exponential_growth : Prop := SemigroupGrowthSpec.ExponentialGrowthExpected.{u,v}
def generator_closed : Prop := SemigroupGrowthSpec.GeneratorClosedExpected.{u,v}
def generator_dense : Prop := SemigroupGrowthSpec.GeneratorDenseExpected.{u,v}
def domain_invariant : Prop := SemigroupGrowthSpec.DomainInvariantExpected.{u,v}
def generator_commutes : Prop := SemigroupGrowthSpec.GeneratorCommutesExpected.{u,v}
def orbit_derivative : Prop := SemigroupGrowthSpec.OrbitDerivativeExpected.{u,v}

def bounded_on_interval : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (T : C0Semigroup 𝕜 X) (b : ℝ≥0),
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ≥0, t ≤ b → ‖T.operators t‖ ≤ C

/-- The orbit integrand is exp(-t • ζ) • T(t)x. ResolventInverse
provides range membership and both inverse identities. -/
def laplace_resolvent : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (T : C0Semigroup 𝕜 X) (M ω lam : ℝ),
    (∀ t : ℝ≥0, ‖T.operators t‖ ≤ M * Real.exp (ω * (t : ℝ))) → ω < lam →
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    let G := Evolution.Expected.GeneratorValue T
    let ζ := (lam : 𝕜)
    let R := resolventValue ζ G
    ζ ∈ resolventSetValue G ∧
    (∃ B : Unbounded.ResolventInverse G ζ, B.inverse = R) ∧
    (∀ x : X, IntegrableOn (orbit T ζ x) (Ioi 0)) ∧
    (∀ x : X, R x = ∫ t : ℝ in Ioi 0, orbit T ζ x t) ∧
    ‖R‖ ≤ M / (lam - ω) ∧
    ∀ (s : ℝ≥0) (x : X), R (T.operators s x) = T.operators s (R x)

end FourVolumes.EQ01.SemigroupFacts.Expected
