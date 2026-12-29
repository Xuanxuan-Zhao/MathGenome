import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.ContinuousLp
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.UrysohnsLemma

open MeasureTheory Set
open scoped ENNReal

namespace JointExpansions.AN13

theorem indicatorCutoff :
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] [μ.Regular]
    (E : Set K), MeasurableSet E → ∀ ε : ℝ≥0∞, 0 < ε →
    ∃ (F U : Set K) (g : C(K, ℝ)), IsCompact F ∧ F ⊆ E ∧ E ⊆ U ∧ IsOpen U ∧
      μ (U \ F) < ε ∧ (∀ x, g x ∈ Icc (0 : ℝ) 1) ∧ EqOn g (fun _ => 1) F ∧
      EqOn g (fun _ => 0) Uᶜ := by
  intro K _ _ _ _ _ μ _ _ E hE ε hε
  have hh : 0 < ε / 2 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨F, hFE, hF, h₁⟩ := hE.exists_isCompact_sdiff_lt (measure_ne_top μ E) hh.ne'
  obtain ⟨U, hEU, hU, _, h₂⟩ := hE.exists_isOpen_sdiff_lt (measure_ne_top μ E) hh.ne'
  obtain ⟨g, hg₀, hg₁, hg⟩ := exists_continuous_zero_one_of_isClosed
    hU.isClosed_compl hF.isClosed (disjoint_compl_left_iff.mpr (hFE.trans hEU))
  refine ⟨F, U, g, hF, hFE, hEU, hU, ?_, hg, hg₁, hg₀⟩
  calc
    μ (U \ F) ≤ μ ((U \ E) ∪ (E \ F)) := measure_mono (by grind)
    _ ≤ μ (U \ E) + μ (E \ F) := measure_union_le _ _
    _ < ε / 2 + ε / 2 := ENNReal.add_lt_add h₂ h₁
    _ = ε := ENNReal.add_halves _

theorem borelRepresentative :
  ∀ {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    (𝕜 : Type*) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (μ : Measure K) (f : K → 𝕜), NullMeasurable f μ →
    ∃ g : K → 𝕜, Measurable g ∧ f =ᵐ[μ] g := by
  intro K _ _ _ 𝕜 _ _ _ μ f hf
  exact hf.aemeasurable

theorem continuousLpDense :
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] (𝕜 : Type*) [RCLike 𝕜]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.Regular] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    DenseRange (ContinuousMap.toLp p μ 𝕜 : C(K, 𝕜) →L[𝕜] Lp 𝕜 p μ) := by
  intro K _ _ _ _ _ 𝕜 _ μ _ _ p _ hp
  exact ContinuousMap.toLp_denseRange 𝕜 μ 𝕜 hp

theorem continuousLpCompletionDense :
  ∀ {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] (𝕜 : Type*) [RCLike 𝕜]
    (μ : Measure K) [IsFiniteMeasure μ] [μ.Regular] (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ →
    Dense {f : Lp 𝕜 p μ.completion | ∃ g : C(K, 𝕜),
      ⇑f =ᵐ[μ.completion] (fun x : NullMeasurableSpace K μ => g x)} := by
  intro K _ _ _ _ _ 𝕜 _ μ _ _ p _ hp
  let : MeasurableSpace 𝕜 := borel 𝕜
  let : BorelSpace 𝕜 := ⟨rfl⟩
  let j : NullMeasurableSpace K μ → K := fun x => x
  have hj : MeasurePreserving j μ.completion μ := by
    have hm : Measurable j := fun _ hs => hs.nullMeasurableSet
    refine ⟨hm, ?_⟩
    ext s hs
    rw [Measure.map_apply hm hs]
    rfl
  let T : Lp 𝕜 p μ → Lp 𝕜 p μ.completion := Lp.compMeasurePreserving j hj
  have hT : Function.Surjective T := by
    intro f
    have hf : NullMeasurable (fun x : K => f x) μ :=
      (Lp.stronglyMeasurable f).measurable
    obtain ⟨g, hg, he⟩ := borelRepresentative 𝕜 μ _ hf
    have he' : ⇑f =ᵐ[μ.completion] g ∘ j := he
    have hgm : MemLp g p μ := by
      unfold MemLp
      rw [← eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hj,
        ← eLpNorm_congr_ae he']
      exact Lp.memLp f
    refine ⟨hgm.toLp g, Lp.ext ?_⟩
    exact (Lp.coeFn_compMeasurePreserving _ hj).trans
      ((hgm.coeFn_toLp).trans he.symm)
  have hc : Continuous T := (Lp.isometry_compMeasurePreserving hj).continuous
  apply (hT.denseRange.comp (continuousLpDense 𝕜 μ p hp) hc).mono
  rintro _ ⟨g, rfl⟩
  refine ⟨g, (Lp.coeFn_compMeasurePreserving _ hj).trans ?_⟩
  exact ContinuousMap.coeFn_toLp (p := p) (μ := μ) (𝕜 := 𝕜) g

end JointExpansions.AN13
