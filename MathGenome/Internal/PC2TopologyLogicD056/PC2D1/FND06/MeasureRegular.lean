import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.MeasureRegular
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D03_01

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace PC2D1.FND06

universe u

theorem finiteBorelTight {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ K : Set X, IsCompact K ∧ μ Kᶜ < ε := by
  let := upgradeIsCompletelyMetrizable X
  let ν : FiniteMeasure X := ⟨μ, inferInstance⟩
  obtain ⟨K, hK, h⟩ := JointAnalysis.AN03.D03_01.tight ν ε hε
  exact ⟨K, hK, lt_of_le_of_lt (le_iSup₂_of_le ν (Set.mem_singleton ν) le_rfl) h⟩

theorem compactInnerRegular {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {s : Set X} (hs : NullMeasurableSet s μ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K : Set X, K ⊆ s ∧ IsCompact K ∧ μ (s \ K) < ε := by
  let := upgradeIsCompletelyMetrizable X
  obtain ⟨t, hts, ht, heq⟩ := hs.exists_measurable_subset_ae_eq
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  have hfin := (hδε.trans_le le_top).ne
  obtain ⟨K, _, hK, _, hKt, _, hmass, _⟩ :=
    JointAnalysis.AN03.D03_01.regular (⟨μ, inferInstance⟩ : FiniteMeasure X)
      t ht δ.toReal (ENNReal.toReal_pos hδ.ne' hfin)
  rw [ENNReal.ofReal_toReal hfin] at hmass
  refine ⟨K, hKt.trans hts, hK, ?_⟩
  have he : (s \ K) =ᵐ[μ] (t \ K) := by
    filter_upwards [heq] with x hx
    exact propext (and_congr (Iff.of_eq hx.symm) Iff.rfl)
  rw [measure_congr he]
  exact hmass.trans hδε

theorem universalMeasurabilityTests {X : Type u} [MeasurableSpace X] (s : Set X) :
    (∀ μ : Measure X, IsProbabilityMeasure μ → NullMeasurableSet s μ) ↔
    (∀ μ : Measure X, SigmaFinite μ → NullMeasurableSet s μ) := by
  constructor
  · intro h μ hμ
    obtain ⟨ν, hν, hac, _⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
    apply NullMeasurableSet.mono_ac _ hac
    by_cases hz : ν = 0
    · exact .of_null (by simp [hz])
    let : NeZero ν := ⟨hz⟩
    exact (h ((ν Set.univ)⁻¹ • ν) inferInstance).mono_ac
      (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)))
  · intro h μ hμ
    exact h μ inferInstance

end PC2D1.FND06
