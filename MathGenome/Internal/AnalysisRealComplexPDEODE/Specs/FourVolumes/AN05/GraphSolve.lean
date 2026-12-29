import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Unbounded.HilbertAdjoint

open ExpandedFA.Unbounded

/-- The chapter's pairing (v,f), linear in v, is Lean's inner 𝕜 f v. -/
def FourVolumes.AN05.GraphSolveSpec : Prop :=
  ∀ {𝕜 H K L : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    [NormedAddCommGroup L] [InnerProductSpace 𝕜 L] [CompleteSpace L]
    (T : Operator 𝕜 H K) (S : Operator 𝕜 K L),
    DenselyDefined T → T.IsClosed → DenselyDefined S → S.IsClosed →
    range T ≤ kernel S → ∀ (f : K), f ∈ kernel S → ∀ (C : ℝ), 0 ≤ C →
    (∀ v : (hilbertAdjoint T).domain, (v : K) ∈ kernel S →
      ‖inner 𝕜 f (v : K)‖ ≤ C * ‖hilbertAdjoint T v‖) →
    ∃ u : T.domain, T u = f ∧ ‖(u : H)‖ ≤ C
