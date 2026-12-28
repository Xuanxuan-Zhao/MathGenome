import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C06_GAMMA_DEF
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C06_ESCAPE
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Order.Compact

open Filter
open scoped Topology ENNReal
open Specs.FourVolumeAnalysis.AN17 (movingWell)

namespace FourVolumeAnalysis.AN17

theorem movingWellExample :
  (∀ (x : ℝ) (s : ℕ → ℝ), Tendsto s atTop (𝓝 x) →
    ∀ᶠ j in atTop, movingWell j (s j) = 1) ∧
  GammaConverges movingWell (fun _ => 1) ∧
  (∀ j, (⨅ x : ℝ, movingWell j x) = 0) ∧
  (∀ j (x : ℝ), movingWell j x = (⨅ y : ℝ, movingWell j y) ↔ x = (j : ℝ)) ∧
  (∀ s : ℕ → ℝ, (∀ j, movingWell j (s j) = ⨅ x : ℝ, movingWell j x) →
    ∀ K : Set ℝ, IsCompact K → ∀ᶠ j in atTop, s j ∉ K) := by
  have grows : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have avoid (x : ℝ) (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 x)) :
      ∀ᶠ j in atTop, movingWell j (s j) = 1 := by
    obtain ⟨b, hb⟩ := exists_gt x
    filter_upwards [hs.eventually (gt_mem_nhds hb), grows.eventually (eventually_gt_atTop b)]
      with j hj hj'
    exact ite_eq_right (ne_of_lt (lt_trans hj hj'))
  have energy (x : ℝ) (s : ℕ → ℝ) (hs : Tendsto s atTop (𝓝 x)) :
      Tendsto (fun j => movingWell j (s j)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((avoid x s hs).mono fun _ h => h.symm)
  have minimum (j : ℕ) : (⨅ x : ℝ, movingWell j x) = 0 := by
    exact le_antisymm ((iInf_le (movingWell j) (j : ℝ)).trans
      (by simp [movingWell])) bot_le
  have unique (j : ℕ) (x : ℝ) :
      movingWell j x = (⨅ y : ℝ, movingWell j y) ↔ x = (j : ℝ) := by
    rw [minimum]
    by_cases h : x = (j : ℝ) <;> simp [movingWell, h]
  refine ⟨avoid, ?_, minimum, unique, ?_⟩
  · intro x
    exact ⟨fun s hs => (energy x s hs).liminf_eq.ge,
      fun _ => x, tendsto_const_nhds, (energy x _ tendsto_const_nhds).limsup_eq.le⟩
  · intro s hs K hK
    obtain ⟨b, hb⟩ := hK.bddAbove
    filter_upwards [grows.eventually (eventually_gt_atTop b)] with j hj
    rw [(unique j _).mp (hs j)]
    exact fun h => hj.not_ge (hb h)

end FourVolumeAnalysis.AN17
