import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C06_05

namespace JointAnalysis.AN08.C01_02.Spec

open Filter ExpandedFA.P1.EberleinSmulian.Spec
open scoped Topology
universe u v

/-- The relative criteria allow witnesses anywhere in X. For closed A,
every subsequential limit and every cluster point lies in A. -/
def eberleinSmulian : Prop :=
  ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [CompleteSpace X] (A : Set X),
    letI : TopologicalSpace X := weakTopology 𝕜 X
    (IsCompact (closure A) ↔ HasWeaklyConvergentSubsequences 𝕜 X A) ∧
    (HasWeaklyConvergentSubsequences 𝕜 X A ↔
      ∀ s : ℕ → X, (∀ n, s n ∈ A) → ∃ x : X, ∀ U ∈ 𝓝 x, ∃ᶠ n in atTop, s n ∈ U) ∧
    (IsClosed A → ∀ s : ℕ → X, (∀ n, s n ∈ A) → ∀ x : X,
      (∀ r : ℕ → ℕ, StrictMono r → Tendsto (s ∘ r) atTop (𝓝 x) → x ∈ A) ∧
      ((∀ U ∈ 𝓝 x, ∃ᶠ n in atTop, s n ∈ U) → x ∈ A))

end JointAnalysis.AN08.C01_02.Spec
