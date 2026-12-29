import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.SemigroupFacts
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Evolution
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C06_03

open ExpandedFA ExpandedFA.Semigroups MeasureTheory Set
open Unbounded.OperatorDomainsSpec LaplaceResolventSpec
open scoped NNReal

namespace FourVolumes.EQ01.SemigroupFacts

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

theorem strong_continuity : SemigroupGrowthSpec.StrongContinuity (𝕜 := 𝕜) (X := X) :=
  SemigroupGrowthAndGenerator.strong_continuity

theorem exponential_growth : SemigroupGrowthSpec.ExponentialGrowth (𝕜 := 𝕜) (X := X) :=
  SemigroupGrowthAndGenerator.exponential_growth

theorem generator_closed : SemigroupGrowthSpec.GeneratorClosed (𝕜 := 𝕜) (X := X) :=
  SemigroupGrowthAndGenerator.generator_closed

theorem generator_dense : SemigroupGrowthSpec.GeneratorDense (𝕜 := 𝕜) (X := X) :=
  SemigroupGrowthAndGenerator.generator_dense

theorem domain_invariant : SemigroupGrowthSpec.DomainInvariant (𝕜 := 𝕜) (X := X) :=
  SemigroupGrowthAndGenerator.domain_invariant

theorem generator_commutes : SemigroupGrowthSpec.GeneratorCommutes (𝕜 := 𝕜) (X := X) :=
  SemigroupGrowthAndGenerator.generator_commutes

theorem orbit_derivative : SemigroupGrowthSpec.OrbitDerivative (𝕜 := 𝕜) (X := X) :=
  SemigroupGrowthAndGenerator.orbit_derivative

theorem bounded_on_interval (T : C0Semigroup 𝕜 X) (b : ℝ≥0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ≥0, t ≤ b → ‖T.operators t‖ ≤ C :=
  T.bounded_on_interval b

theorem laplace_resolvent :
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (T : C0Semigroup 𝕜 X) (M ω lam : ℝ),
    (∀ t : ℝ≥0, ‖T.operators t‖ ≤ M * Real.exp (ω * (t : ℝ))) → ω < lam →
    letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    let G := Evolution.Generator T
    let ζ := (lam : 𝕜)
    let R := resolventValue ζ G
    ζ ∈ resolventSetValue G ∧
    (∃ B : Unbounded.ResolventInverse G ζ, B.inverse = R) ∧
    (∀ x : X, IntegrableOn (orbit T ζ x) (Ioi 0)) ∧
    (∀ x : X, R x = ∫ t : ℝ in Ioi 0, orbit T ζ x t) ∧
    ‖R‖ ≤ M / (lam - ω) ∧
    ∀ (s : ℝ≥0) (x : X), R (T.operators s x) = T.operators s (R x) := by
  intro 𝕜 X _ _ _ _ T M ω lam hbound hlt
  letI : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
  have hz : ω < RCLike.re (lam : 𝕜) := by simpa using hlt
  obtain ⟨hρ, ⟨B, hB⟩, hp⟩ :=
    FourVolumeAnalysis.AN09.laplace_resolvent_powers T M ω (lam : 𝕜) hbound hz
  obtain ⟨hi, hf, hn⟩ := hp 0
  refine ⟨hρ, ⟨B, hB⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    simpa using hi x
  · intro x
    simpa [moment] using hf x
  · simpa using hn
  · intro s x
    rw [← hB]
    have hm := domain_invariant T s _ (B.mem_domain x)
    have hc := generator_commutes T s ⟨_, B.mem_domain x⟩ hm
    have he := B.left_inverse ⟨_, hm⟩
    rw [hc] at he
    change B.inverse ((lam : 𝕜) • T.operators s (B.inverse x) -
      T.operators s (Evolution.Generator T ⟨_, B.mem_domain x⟩)) = _ at he
    rw [← map_smul, ← map_sub, B.right_inverse] at he
    exact he

end FourVolumes.EQ01.SemigroupFacts
