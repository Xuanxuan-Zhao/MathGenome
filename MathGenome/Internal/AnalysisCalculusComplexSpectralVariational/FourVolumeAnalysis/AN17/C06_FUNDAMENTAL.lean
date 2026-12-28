import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.MinimumBounds

open Filter
open scoped ENNReal Topology

namespace FourVolumeAnalysis.AN17
universe u

theorem fundamentalMinima :
  ∀ {X : Type u} [MetricSpace X] {F : ℕ → X → ℝ≥0∞} {G : X → ℝ≥0∞},
    GammaConverges F G → (⨅ x, G x) < ∞ → Equicoercive F →
    (∃ x, G x = ⨅ y, G y) ∧
    Tendsto (fun j => ⨅ y, F j y) atTop (𝓝 (⨅ y, G y)) ∧
    (∀ᶠ j in atTop, (⨅ y, F j y) < ∞) ∧
    (∀ (s : ℕ → X) (e : ℕ → ℝ), Tendsto e atTop (𝓝 0) →
      (∀ᶠ j in atTop, F j (s j) ≤ (⨅ y, F j y) + ENNReal.ofReal (e j)) →
      (∃ K : Set X, IsCompact K ∧ ∀ᶠ j in atTop, s j ∈ K) ∧
      ∀ x, MapClusterPt x atTop s → G x = ⨅ y, G y) ∧
    (∀ x, G x = (⨅ y, G y) → ∃ s, IsRecovery F G x s ∧
      (∀ᶠ j in atTop, F j (s j) < ∞) ∧
      Tendsto (fun j => (F j (s j)).toReal - (⨅ y, F j y).toReal) atTop (𝓝 0)) := by
  intro X inst F G h hf he
  obtain ⟨ha, hm⟩ := minimumBounds h hf he
  refine ⟨ha, hm, hm.eventually_lt_const hf, ?_, ?_⟩
  · intro s e hzero happ
    have hu : Tendsto (fun j => (⨅ y, F j y) + ENNReal.ofReal (e j))
        atTop (𝓝 (⨅ y, G y)) := by
      simpa using hm.add (ENNReal.tendsto_ofReal hzero)
    constructor
    · obtain ⟨b, hmb, hb⟩ := exists_between hf
      obtain ⟨K, hk, hs⟩ := he.compactLevel hb
      refine ⟨K, hk, ?_⟩
      filter_upwards [happ, hu.eventually_lt_const hmb] with j hj hj'
      exact hs j (s j) (hj.trans hj'.le)
    · intro x hx
      obtain ⟨φ, hφ, ht⟩ := hx.tendsto_subseq
      have hl := (gammaRestrict h hφ x).1 _ ht
      refine le_antisymm (hl.trans ?_) (iInf_le G x)
      apply le_trans (liminf_le_limsup)
      rw [← (hu.comp hφ.tendsto_atTop).limsup_eq]
      exact limsup_le_limsup (hφ.tendsto_atTop.eventually happ)
  · intro x hx
    obtain ⟨s, hs⟩ := (h x).2
    have ht := recoveryEnergyTendsto h hs
    rw [hx] at ht
    refine ⟨s, hs, ht.eventually_lt_const hf, ?_⟩
    have hc := ENNReal.tendsto_toReal hf.ne
    simpa only [Function.comp_def, sub_self] using (hc.comp ht).sub (hc.comp hm)

end FourVolumeAnalysis.AN17
