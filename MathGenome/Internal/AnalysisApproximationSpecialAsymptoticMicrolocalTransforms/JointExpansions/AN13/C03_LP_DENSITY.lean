import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C03_LP_DENSITY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.ContinuousLp
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C03_STONE_REAL
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C03_STONE_COMPLEX

open MeasureTheory Set
open scoped ENNReal

namespace JointExpansions.AN13

theorem uniformLpError :
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] (𝕜 : Type*) [RCLike 𝕜]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.Regular] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∀ f g : C(K, 𝕜), ‖ContinuousMap.toLp p μ 𝕜 f - ContinuousMap.toLp p μ 𝕜 g‖ ≤
      (measureUnivNNReal μ : ℝ) ^ p.toReal⁻¹ * ‖f - g‖ := by
  intro K _ _ _ _ _ 𝕜 _ μ _ _ p _ _ f g
  rw [← map_sub]
  refine ((ContinuousMap.toLp p μ 𝕜).le_opNorm (f - g)).trans ?_
  exact mul_le_mul_of_nonneg_right (ContinuousMap.toLp_norm_le (p := p) μ) (norm_nonneg _)

theorem continuousLpDensity :
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] (𝕜 : Type*) [RCLike 𝕜]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.Regular] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    DenseRange (ContinuousMap.toLp p μ 𝕜 : C(K, 𝕜) →L[𝕜] Lp 𝕜 p μ) ∧
    Dense {f : Lp 𝕜 p μ.completion | ∃ g : C(K, 𝕜),
      ⇑f =ᵐ[μ.completion] (fun x : NullMeasurableSpace K μ => g x)} := by
  intro K _ _ _ _ _ 𝕜 _ μ _ _ p _ hp
  exact ⟨continuousLpDense 𝕜 μ p hp, continuousLpCompletionDense 𝕜 μ p hp⟩


/-- Restrict both continuous-function density results to a uniformly dense algebra. -/
private theorem transferDensity {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] {𝕜 : Type*} [RCLike 𝕜]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.Regular] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (A : Subalgebra 𝕜 C(K, 𝕜)) (hA : Dense (A : Set C(K, 𝕜))) :
    DenseRange (fun g : A => ContinuousMap.toLp p μ 𝕜 (g : C(K, 𝕜))) ∧
    Dense {f : Lp 𝕜 p μ.completion | ∃ g ∈ A,
      ⇑f =ᵐ[μ.completion] (fun x : NullMeasurableSpace K μ => g x)} := by
  let T : C(K, 𝕜) →L[𝕜] Lp 𝕜 p μ := ContinuousMap.toLp p μ 𝕜
  have hval : DenseRange (fun g : A => (g : C(K, 𝕜))) := by
    apply hA.mono
    exact fun g hg => ⟨⟨g, hg⟩, rfl⟩
  obtain ⟨hT, hcomp⟩ := continuousLpDensity 𝕜 μ p hp
  refine ⟨hT.comp hval T.continuous, ?_⟩
  -- Pull continuous functions back along the identity from the completed space.
  let j : NullMeasurableSpace K μ → K := fun x => x
  have hj : MeasurePreserving j μ.completion μ := by
    have hm : Measurable j := fun _ hs => hs.nullMeasurableSet
    refine ⟨hm, ?_⟩
    ext s hs
    rw [Measure.map_apply hm hs]
    rfl
  let S : C(K, 𝕜) → Lp 𝕜 p μ.completion := Lp.compMeasurePreserving j hj ∘ T
  have hS : Continuous S :=
    (Lp.isometry_compMeasurePreserving hj).continuous.comp T.continuous
  have hrep (g : C(K, 𝕜)) : ⇑(S g) =ᵐ[μ.completion] g ∘ j :=
    (Lp.coeFn_compMeasurePreserving (T g) hj).trans
      (ContinuousMap.coeFn_toLp (p := p) (μ := μ) (𝕜 := 𝕜) g)
  have hd : DenseRange S := by
    apply hcomp.mono
    rintro f ⟨g, hg⟩
    exact ⟨g, Lp.ext ((hrep g).trans hg.symm)⟩
  apply (hd.comp hval hS).mono
  rintro _ ⟨g, rfl⟩
  exact ⟨g, g.property, hrep g⟩

theorem realAlgebraLpDensity :
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.Regular] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∀ A : Subalgebra ℝ C(K, ℝ), A.SeparatesPoints →
    DenseRange (fun g : A => ContinuousMap.toLp p μ ℝ (g : C(K, ℝ))) ∧
    Dense {f : Lp ℝ p μ.completion | ∃ g ∈ A,
      ⇑f =ᵐ[μ.completion] (fun x : NullMeasurableSpace K μ => g x)} := by
  intro K _ _ _ _ _ μ _ _ p _ hp A hsep
  apply transferDensity μ p hp A
  intro g
  change g ∈ A.topologicalClosure
  rw [realStoneWeierstrass A hsep]
  trivial

theorem complexAlgebraLpDensity :
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.Regular] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    ∀ A : Subalgebra ℂ C(K, ℂ), A.SeparatesPoints →
    (∀ g ∈ A, star g ∈ A) →
    DenseRange (fun g : A => ContinuousMap.toLp p μ ℂ (g : C(K, ℂ))) ∧
    Dense {f : Lp ℂ p μ.completion | ∃ g ∈ A,
      ⇑f =ᵐ[μ.completion] (fun x : NullMeasurableSpace K μ => g x)} := by
  intro K _ _ _ _ _ μ _ _ p _ hp A hsep hconj
  apply transferDensity μ p hp A
  intro g
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨f, hf, hfg⟩ := complexStoneWeierstrass A hsep hconj g ε hε
  exact ⟨f, hf, by simpa only [dist_comm g f, dist_eq_norm] using hfg⟩

end JointExpansions.AN13
