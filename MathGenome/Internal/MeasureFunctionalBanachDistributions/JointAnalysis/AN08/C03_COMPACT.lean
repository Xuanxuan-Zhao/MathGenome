import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_PROJECTIONS
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_COMPACT
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C15CompactApproximation

/-! AN08-C03-COMPACT, paper.tex 7493–7507. -/
open ExpandedFA.P1
namespace JointAnalysis.AN08.Bases
universe u v

theorem uniformCompact : C15CompactApproximation.Spec.RawUniformCompactConvergence.{u,v} :=
  C15CompactApproximation.raw_basis_uniform_compact_convergence

theorem compactApproximants : Spec.compactApproximantsType.{u,v} := by
  intro 𝕜 E _ _ _ _ e h
  obtain ⟨P, H, _, _⟩ := projectionBounds h
  obtain ⟨b, he, _, hp⟩ := continuousBasis h
  -- Both families realize the unique ordered expansion of each vector.
  have hP (N : ℕ) : P N = b.proj N :=
    ContinuousLinearMap.ext fun x => (H.agrees N x).trans (hp N x).symm
  have hr (N : ℕ) :
      (P N).toLinearMap.range = Submodule.span 𝕜 (e '' ↑(Finset.range N)) := by
    rw [hP, b.range_proj_eq_span, ← he]
  refine ⟨P, H.agrees, fun N => le_ciSup H.bounded N, hr, ?_, ?_, ?_⟩
  · intro N
    rw [hr]
    exact FiniteDimensional.span_of_finite 𝕜 ((Finset.range N).finite_toSet.image e)
  · intro N
    rw [hP, b.finrank_range_proj]
  · intro A hA ε hε
    obtain ⟨N₀, hN₀⟩ := uniformCompact h A hA ε hε
    refine ⟨N₀, fun N hN x hx => ?_⟩
    rw [H.agrees]
    exact hN₀ N hN x hx

end JointAnalysis.AN08.Bases
