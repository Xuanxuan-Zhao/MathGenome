import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.Tightness
import MathGenome.Internal.ProbabilityFoundations.ProbabilityFoundations.Ch06.ProkhorovReverse

open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal

namespace JointAnalysis.AN03.D03_03

universe u

variable {S : Type u} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]

private theorem tight_iff (A : Set (ProbabilityMeasure S)) :
    Tightness.UniformlyTight (ProbabilityMeasure.toFiniteMeasure '' A) ↔
      ProbabilityFoundations.Ch06.UniformlyTight A := by
  unfold Tightness.UniformlyTight ProbabilityFoundations.Ch06.UniformlyTight
  simp only [iSup_image]
  constructor
  · intro εbound ε hε
    exact εbound _ (ENNReal.ofReal_pos.mpr hε)
  · intro h ε hε
    obtain ⟨δ, hδ, hδε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
    obtain ⟨K, hK, hb⟩ := h δ (by exact_mod_cast hδ)
    refine ⟨K, hK, hb.trans_le ?_⟩
    simpa using hδε.le

theorem forward (A : Set (ProbabilityMeasure S))
    (h : Tightness.UniformlyTight (ProbabilityMeasure.toFiniteMeasure '' A)) :
    IsCompact (closure A) ∧
      ∀ μ : ℕ → ProbabilityMeasure S, (∀ n, μ n ∈ A) →
        ∃ (ν : ProbabilityMeasure S) (φ : ℕ → ℕ), StrictMono φ ∧
          ν ∈ closure A ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  have ht := (tight_iff A).mp h
  refine ⟨ProbabilityFoundations.Ch06.prokhorov_compact_closure A ht, ?_⟩
  intro μ hμ
  obtain ⟨ν, φ, hφ, hlim⟩ :=
    ProbabilityFoundations.Ch06.prokhorov_subsequence A ht μ hμ
  exact ⟨ν, φ, hφ, mem_closure_of_tendsto hlim (Eventually.of_forall fun n => hμ (φ n)), hlim⟩

theorem reverse [CompleteSpace S] [SeparableSpace S] (A : Set (ProbabilityMeasure S))
    (h : IsCompact (closure A) ∨
      ∀ μ : ℕ → ProbabilityMeasure S, (∀ n, μ n ∈ A) →
        ∃ (ν : ProbabilityMeasure S) (φ : ℕ → ℕ), StrictMono φ ∧
          Tendsto (μ ∘ φ) atTop (𝓝 ν)) :
    Tightness.UniformlyTight (ProbabilityMeasure.toFiniteMeasure '' A) := by
  apply (tight_iff A).mpr
  exact h.elim (ProbabilityFoundations.Ch06.uniformlyTight_iff_compact_closure A).mpr
    (ProbabilityFoundations.Ch06.uniformlyTight_iff_subsequence A).mpr

end JointAnalysis.AN03.D03_03
