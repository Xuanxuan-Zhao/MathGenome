import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_BASIS
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_PROJECTIONS
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C15BasisCriterion
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.EquivalentBases

/-! Coordinate continuity and the initial-sum test, paper.tex 7461–7491. -/
open Filter Topology ExpandedFA.P1 EquivalentBases.Spec
namespace JointAnalysis.AN08.Bases
universe u v

theorem projectionBounds : C15PartialSums.Spec.RawBounds.{u,v} :=
  C15PartialSums.raw_partial_sum_bounds

theorem continuousBasis : C15CoordinateContinuity.Spec.RawNativeBasis.{u,v} :=
  C15CoordinateContinuity.raw_native_basis

theorem basicOfPrefixBound {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] (e : ℕ → E) (he : ∀ i, e i ≠ 0) (K : ℝ)
    (hK : ∀ (a : ℕ → 𝕜) (m N : ℕ), m ≤ N →
      ‖C15Basis.orderedPartialSum e a m‖ ≤ K * ‖C15Basis.orderedPartialSum e a N‖) :
    ∃ h : IsBasicSequence (𝕜 := 𝕜) e, ∀ m x, ‖initialSum h m x‖ ≤ K * ‖x‖ := by
  let v := spanVector (𝕜 := 𝕜) e
  have hv : ∀ i, v i ≠ 0 := fun i hi => he i (congrArg Subtype.val hi)
  have hd : Dense (Submodule.span 𝕜 (Set.range v) : Set (closedSpan (𝕜 := 𝕜) e)) := by
    rw [← Finsupp.range_linearCombination]
    exact EquivalentBases.synthesis_dense e
  have hn (a : ℕ → 𝕜) (m : ℕ) :
      ‖C15Basis.orderedPartialSum v a m‖ = ‖C15Basis.orderedPartialSum e a m‖ := by
    change ‖(↑(∑ i ∈ Finset.range m, a i • v i) : E)‖ = _
    rw [Submodule.coe_sum]
    rfl
  have bound (a : ℕ → 𝕜) (m N : ℕ) (hm : m ≤ N) :
      ‖C15Basis.orderedPartialSum v a m‖ ≤ K * ‖C15Basis.orderedPartialSum v a N‖ := by
    rw [hn, hn]
    exact hK a m N hm
  have h := (C15BasisCriterion.schauder_basis_criterion v hv hd).mpr ⟨K, bound⟩
  refine ⟨h, ?_⟩
  intro m x
  apply ge_of_tendsto ((C15Basis.rawPartialSum_tendsto h x).norm.const_mul K)
  exact (eventually_ge_atTop m).mono fun N hm => bound (coordinates h x) m N hm

end JointAnalysis.AN08.Bases
