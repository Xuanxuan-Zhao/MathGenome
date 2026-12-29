import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.IncidenceEmbedding
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.CosetAverages

open MeasureTheory AN06.Groups.Haar GeoEleven
open scoped ContDiff Manifold ComplexConjugate

namespace Specs.JointExpansions.AN16

universe u v

def FiberOperator {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    {H K : Subgroup G} [CompactSpace K] [T2Space G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (G ⧸ H)] [MeasurableSpace (G ⧸ K)]
    (X : CosetModel E H) (Y : CosetModel E K)
    {μ : Measure (G ⧸ H)} {ν : Measure (G ⧸ K)}
    (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) [CompactSpace G] : Prop :=
    letI := X.charts
    letI := Y.charts
    ∃ (A : (G ⧸ H → ℂ) → G ⧸ K → ℂ), ‖T‖ ≤ 1 ∧
      (∀ f (g : G), A f (g : G ⧸ K) = ∫ k : K, f ((g * (k : G) : G) : G ⧸ H) ∂compactHaar K) ∧
      (∀ f, Measurable f → Measurable (A f)) ∧
      (∀ f, Measurable f → ∀ hf : MemLp f 2 μ,
        (∀ᵐ g ∂compactHaar G, Integrable (fun k : K => f ((g * (k : G) : G) : G ⧸ H)) (compactHaar K)) ∧
        T (hf.toLp f) =ᵐ[ν] A f) ∧
      ∀ f, ContMDiff 𝓘(ℝ, X.model) 𝓘(ℝ, ℂ) ∞ f →
        ContMDiff 𝓘(ℝ, Y.model) 𝓘(ℝ, ℂ) ∞ (A f)

/-- Mathlib pairs linearly in the second slot. -/
def doubleFibration : Prop :=
  ∀ {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [CompactSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (H K : Subgroup G)
    [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)]
    [MeasurableSpace (G ⧸ K)] [BorelSpace (G ⧸ K)],
    ∀ (hH : IsClosed (H : Set G)) (hK : IsClosed (K : Set G)),
    letI : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK.isCompact
    let μ := (compactHaar G).map (QuotientGroup.mk : G → G ⧸ H)
    let ν := (compactHaar G).map (QuotientGroup.mk : G → G ⧸ K)
    IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
    ∃ (X : CosetModel E H) (Y : CosetModel E K) (Z : CosetModel E (H ⊓ K)),
      CosetProjection Z X inf_le_left ∧ CosetProjection Z Y inf_le_right ∧
      letI := X.charts
      letI := Y.charts
      letI := Z.charts
      SmoothEmbedding 𝓘(ℝ, Z.model) (𝓘(ℝ, X.model).prod 𝓘(ℝ, Y.model))
        (fun z : G ⧸ (H ⊓ K) =>
          (Subgroup.quotientMapOfLE (show H ⊓ K ≤ H from inf_le_left) z,
           Subgroup.quotientMapOfLE (show H ⊓ K ≤ K from inf_le_right) z)) ∧
      ∃ (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν) (S : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ),
        FiberOperator X Y T ∧ FiberOperator Y X S ∧
        (∀ (f : Lp ℂ 2 μ) (b : Lp ℂ 2 ν), Integrable (fun g : G => f (g : G ⧸ H) * conj (b (g : G ⧸ K))) (compactHaar G) ∧
          inner ℂ b (T f) = (∫ g : G, f (g : G ⧸ H) * conj (b (g : G ⧸ K)) ∂compactHaar G) ∧
          inner ℂ (S b) f = inner ℂ b (T f)) ∧
        ∀ a : G, ∃ (hx : MeasurePreserving (fun x : G ⧸ H => a⁻¹ • x) μ μ)
          (hy : MeasurePreserving (fun y : G ⧸ K => a⁻¹ • y) ν ν),
          (∀ f, T (Lp.compMeasurePreserving _ hx f) = Lp.compMeasurePreserving _ hy (T f)) ∧
          (∀ b, S (Lp.compMeasurePreserving _ hy b) = Lp.compMeasurePreserving _ hx (S b))

end Specs.JointExpansions.AN16
