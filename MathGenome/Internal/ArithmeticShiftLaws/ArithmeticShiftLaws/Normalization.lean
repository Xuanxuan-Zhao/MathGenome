import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Normalization
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.NormalizeData
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RelativeEstimate
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.WideAnnulus

namespace ArithmeticShiftLaws.Normalization

open BalancedColour.Specs BinExperimentSpec MaxDetScaleSpec NormalizeDataSpec NormalizationSpec

private theorem contribution_eq_zero_of_dimension_zero {m d : ℕ} {P : Finset ℕ}
    {a : ℕ → Row m} (coordinates : Coordinates P a d) (hd : d = 0) (n : ℕ) :
    primeContribution P a n = 0 := by
  have hzero : primeContribution P coordinates.labels n = 0 := by
    apply WithLp.ofLp_injective
    funext i
    exact Fin.elim0 (Fin.cast hd i)
  calc
    primeContribution P a n =
        coordinates.inclusion (primeContribution P coordinates.labels n) := by
      simp only [BinExperimentSpec.primeContribution, map_sum, map_nsmul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [coordinates.label_eq p hp]
    _ = 0 := by rw [hzero, map_zero]

/-- The decomposition and cancellation bounds hold for a single choice of data. -/
theorem normalization : normalizationStatement := by
  classical
  intro m D hm hD R ε hε hε'
  obtain ⟨α, β, ηmin, M, V, N₀, w, hα, hαβ, hβ, hη, hM, hV, hN₀, hw, hdata⟩ :=
    NormalizeData.normalize m D hm hD R ε hε hε'
  obtain ⟨ρ, hρ, hrelative⟩ := RelativeEstimate.relativeEstimate m D hm hD ηmin hη
  choose Cfixed hCfixed hfixed using
    fun (l L : ℝ) (hl : 0 < l) (hlL : l < L) =>
      WideAnnulus.fixedAnnulus D ηmin l L hη hl hlL
  obtain ⟨Cgrow, hCgrow, hgrowing⟩ := WideAnnulus.growingAnnulus D ηmin hη
  refine ⟨α, β, ηmin, M, V, ρ, N₀, w, Cfixed, Cgrow, hα, hαβ, hβ, hη, hM, hV, hρ,
    hN₀, hw, hCfixed, hCgrow, ?_⟩
  intro N hN initial hinit hmass a
  have hNpos : 0 < N := by omega
  obtain ⟨hsmooth, hchoose⟩ := hdata N hN
  obtain ⟨data⟩ := hchoose initial hinit hmass a
  refine ⟨data, contribution_eq_zero_of_dimension_zero data.coordinates, ?_⟩
  intro hd p hp
  obtain ⟨scale⟩ := data.positive hd
  refine ⟨hrelative data hNpos hε hαβ hβ hw hsmooth hd p hp, ?_, ?_⟩
  · intro l L hl hlL direction hlarge
    exact hfixed l L hl hlL data hNpos hD hε hαβ hβ hη hw hsmooth hd scale p hp
      direction hlarge
  · intro direction hlarge γ hγ hγle
    exact hgrowing data hNpos hD hε hαβ hβ hη hw hsmooth hd scale p hp direction
      hlarge γ hγ (hγle.trans (div_le_div_of_nonneg_right scale.η_ge (by norm_num)))

end ArithmeticShiftLaws.Normalization
