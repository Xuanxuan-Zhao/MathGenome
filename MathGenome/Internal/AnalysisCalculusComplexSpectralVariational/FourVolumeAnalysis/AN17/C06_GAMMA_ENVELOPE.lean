import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C06_GAMMA_DEF
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.GammaSelection

open Filter
open scoped Topology ENNReal

namespace FourVolumeAnalysis.AN17
universe u
variable {X : Type u} [MetricSpace X] (F : ℕ → X → ℝ≥0∞)

theorem gammaLower_eq_iInf (x : X) :
    gammaLower F x = ⨅ s : ℕ → X, ⨅ _ : Tendsto s atTop (𝓝 x),
      liminf (fun j => F j (s j)) atTop := by
  refine le_antisymm (le_iInf₂ fun _ hs => gammaLower_le_liminf F hs) ?_
  obtain ⟨s, hs, he⟩ := gammaLower_attained F x
  exact iInf₂_le_of_le s hs he.le

theorem gammaUpper_eq_iInf (x : X) :
    gammaUpper F x = ⨅ s : ℕ → X, ⨅ _ : Tendsto s atTop (𝓝 x),
      limsup (fun j => F j (s j)) atTop := by
  refine le_antisymm (le_iInf₂ fun _ hs => gammaUpper_le_limsup F hs) ?_
  obtain ⟨s, hs, he⟩ := gammaUpper_attained F x
  exact iInf₂_le_of_le s hs he.le

theorem gammaEnvelopeProperties :
    LowerSemicontinuous (gammaLower F) ∧ LowerSemicontinuous (gammaUpper F) ∧
      gammaLower F ≤ gammaUpper F :=
  ⟨lowerSemicontinuous_gammaLower F, lowerSemicontinuous_gammaUpper F, gammaLower_le_upper F⟩

theorem gammaConverges_iff_envelopes (G : X → ℝ≥0∞) :
    GammaConverges F G ↔ gammaLower F = G ∧ G = gammaUpper F := by
  constructor
  · intro h
    have hl : G ≤ gammaLower F := by
      intro x
      rw [gammaLower_eq_iInf]
      exact le_iInf₂ (h x).1
    have hu : gammaUpper F ≤ G := by
      intro x
      obtain ⟨s, hs, he⟩ := (h x).2
      exact (gammaUpper_le_limsup F hs).trans he
    have ho := gammaLower_le_upper F
    exact ⟨le_antisymm (ho.trans hu) hl, le_antisymm (hl.trans ho) hu⟩
  · rintro ⟨hl, hu⟩ x
    constructor
    · intro s hs
      rw [← hl]
      exact gammaLower_le_liminf F hs
    · obtain ⟨s, hs, he⟩ := gammaUpper_attained F x
      exact ⟨s, hs, (he.trans (congrFun hu.symm x)).le⟩

theorem exists_gammaLimit_iff :
    (∃ G, GammaConverges F G) ↔ gammaLower F = gammaUpper F := by
  constructor
  · rintro ⟨G, h⟩
    obtain ⟨hl, hu⟩ := (gammaConverges_iff_envelopes F G).mp h
    exact hl.trans hu
  · exact fun h => ⟨gammaLower F, (gammaConverges_iff_envelopes F _).mpr ⟨rfl, h⟩⟩

theorem GammaConverges.unique {F : ℕ → X → ℝ≥0∞} {G H : X → ℝ≥0∞}
    (hg : GammaConverges F G) (hh : GammaConverges F H) : G = H :=
  ((gammaConverges_iff_envelopes F G).mp hg).1.symm.trans
    ((gammaConverges_iff_envelopes F H).mp hh).1

end FourVolumeAnalysis.AN17
