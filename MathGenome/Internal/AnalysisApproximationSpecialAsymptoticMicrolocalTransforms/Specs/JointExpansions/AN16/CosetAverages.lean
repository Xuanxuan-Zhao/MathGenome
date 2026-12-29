import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.CosetGeometry
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.CompactHaar
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory AN06.Groups.Haar
open scoped ContDiff Manifold

namespace Specs.JointExpansions.AN16

/-- Apply to the ordered pairs (H,K) and (K,H) for T and its dual.
The same operator represents the integral for every Borel representative. -/
def cosetAverages : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [CompactSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (H K : Subgroup G) (hK : IsClosed (K : Set G))
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    [MeasurableSpace (G ⧸ K)] [BorelSpace (G ⧸ K)]
    (X : CosetModel E H) (Y : CosetModel E K),
    letI := X.charts
    letI := Y.charts
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    let μ := (compactHaar G).map (QuotientGroup.mk : G → G ⧸ H)
    let ν := (compactHaar G).map (QuotientGroup.mk : G → G ⧸ K)
    ∃ (A : (G ⧸ H → ℂ) → G ⧸ K → ℂ)
      (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν), ‖T‖ ≤ 1 ∧
      (∀ f (g : G), A f (g : G ⧸ K) = ∫ k : K, f ((g * (k : G) : G) : G ⧸ H) ∂compactHaar K) ∧
      (∀ f, Measurable f → Measurable (A f)) ∧
      (∀ f, Measurable f → ∀ hf : MemLp f 2 μ,
        (∀ᵐ g ∂compactHaar G, Integrable (fun k : K => f ((g * (k : G) : G) : G ⧸ H)) (compactHaar K)) ∧
        T (hf.toLp f) =ᵐ[ν] A f) ∧
      ∀ f, ContMDiff 𝓘(ℝ, X.model) 𝓘(ℝ, ℂ) ∞ f →
        ContMDiff 𝓘(ℝ, Y.model) 𝓘(ℝ, ℂ) ∞ (A f)

end Specs.JointExpansions.AN16
