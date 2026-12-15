import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.TransferData
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bands
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.TerminalData
import Mathlib.Tactic.FinCases

open LocalUniformity

namespace OrdinaryV89.TransferData

noncomputable section

abbrev ExactPrimeDilations : TransferDataSpec.ExactPrimeDilationsType := @TransferDataSpec.ExactPrimeDilations
abbrev TransferAdmissible : TransferDataSpec.TransferAdmissibleType := @TransferDataSpec.TransferAdmissible
abbrev DilationAlong : TransferDataSpec.DilationAlongType := @TransferDataSpec.DilationAlong
abbrev longTwistedSum : TransferDataSpec.longTwistedSumType := @TransferDataSpec.longTwistedSum
abbrev LongTwistBound : TransferDataSpec.LongTwistBoundType := @TransferDataSpec.LongTwistBound
abbrev LongCriterion : TransferDataSpec.LongCriterionType := @TransferDataSpec.LongCriterion
abbrev TerminalParameters : TransferDataSpec.TerminalParametersType := @TransferDataSpec.TerminalParameters
abbrev L : TransferDataSpec.LType := @TransferDataSpec.L
abbrev N : TransferDataSpec.NType := @TransferDataSpec.N
abbrev S : TransferDataSpec.SType := @TransferDataSpec.S
abbrev tStar : TransferDataSpec.tStarType := @TransferDataSpec.tStar
abbrev spectralEnvelope : TransferDataSpec.spectralEnvelopeType := @TransferDataSpec.spectralEnvelope
abbrev IsLogarithmicScale : TransferDataSpec.IsLogarithmicScaleType := @TransferDataSpec.IsLogarithmicScale
abbrev IsTerminalSize : TransferDataSpec.IsTerminalSizeType := @TransferDataSpec.IsTerminalSize
abbrev IsTerminalWeightData : TransferDataSpec.IsTerminalWeightDataType := @TransferDataSpec.IsTerminalWeightData
abbrev G₀ : TransferDataSpec.G₀Type := @TransferDataSpec.G₀
abbrev K : TransferDataSpec.KType := @TransferDataSpec.K
abbrev IsAdmissible : TransferDataSpec.IsAdmissibleType := @TransferDataSpec.IsAdmissible
abbrev IsTerminalData : TransferDataSpec.IsTerminalDataType := @TransferDataSpec.IsTerminalData
abbrev band : TransferDataSpec.bandType := @TransferDataSpec.band
abbrev mass : TransferDataSpec.massType := @TransferDataSpec.mass
abbrev bandMark : TransferDataSpec.bandMarkType := @TransferDataSpec.bandMark
abbrev W₀ : TransferDataSpec.W₀Type := @TransferDataSpec.W₀
abbrev W : TransferDataSpec.WType := @TransferDataSpec.W
abbrev blockBand : TransferDataSpec.blockBandType := @TransferDataSpec.blockBand
abbrev dyadicBlocks : TransferDataSpec.dyadicBlocksType := @TransferDataSpec.dyadicBlocks
abbrev primePolynomial : TransferDataSpec.primePolynomialType := @TransferDataSpec.primePolynomial
abbrev primeMin : TransferDataSpec.primeMinType := @TransferDataSpec.primeMin
abbrev ν₀ : TransferDataSpec.ν₀Type := @TransferDataSpec.ν₀
abbrev exceptionalFrequencies : TransferDataSpec.exceptionalFrequenciesType := @TransferDataSpec.exceptionalFrequencies

theorem admissible_to_companion : TransferDataSpec.admissibleToCompanionStatement := by
  intro t ht
  obtain ⟨hg, hC, hC₁, hb₁, hA, hB₁, hb₂, hB, hCB, ha, ha', hs, hs'⟩ := ht
  have hρpos : 0 < OrdinaryV89.rho0 := by norm_num [OrdinaryV89.rho0]
  have hρle : OrdinaryV89.rho0 ≤ TerminalDataSpec.rho := by
    norm_num [OrdinaryV89.rho0, TerminalDataSpec.rho, WidthSpec.rho0, WidthSpec.delta, min_def]
  have hnum : 0 ≤ 100 * (G₀ t.C + t.C + 10) := by
    unfold G₀ TransferDataSpec.G₀ TerminalDataSpec.G₀
    linarith
  have hdiv := div_le_div_of_nonneg_left hnum hρpos hρle
  exact ⟨hg, hC, hC₁, (add_le_add_right hdiv t.bGraph).trans hb₁, hA,
    hB₁, hb₂, hB, hCB, ha, ha', hs, hs'⟩

theorem terminalData_to_companion : TransferDataSpec.terminalDataToCompanionStatement := by
  intro ι l t X Y h P ν ht
  exact ⟨admissible_to_companion t ht.1, ht.2⟩

theorem mem_firstBand : TransferDataSpec.memFirstBandStatement := by
  intro t X p
  simpa [TerminalDataSpec.band, SpecdefSpec.logPrimeBand] using
    (LocalUniformity.mem_completePrimeBand (L X ^ t.b₁) (L X ^ t.B₁) p)

theorem mem_secondBand : TransferDataSpec.memSecondBandStatement := by
  intro t X p
  simpa [TerminalDataSpec.band, SpecdefSpec.logPrimeBand] using
    (LocalUniformity.mem_completePrimeBand (L X ^ t.b₂) (L X ^ t.B) p)

theorem disjoint_bands : TransferDataSpec.disjointBandsStatement := by
  intro t X ht hL
  obtain ⟨_, _, _, _, _, _, hB₁b₂, _⟩ := ht
  refine Finset.disjoint_left.mpr ?_
  intro p hp₁ hp₂
  have h₁ := (mem_firstBand t X p).mp hp₁
  have h₂ := (mem_secondBand t X p).mp hp₂
  have hpow := Real.rpow_le_rpow_of_exponent_le hL hB₁b₂.le
  exact h₂.2.1.not_ge (h₁.2.2.trans hpow)

theorem weight_product : TransferDataSpec.weightProductStatement := by
  intro t X P ν n
  change W₀ t P ν n * bandMark t X 1 n * bandMark t X 0 n = _
  ac_rfl

theorem mem_dyadicBlocks : TransferDataSpec.memDyadicBlocksStatement :=
  LocalUniformity.TerminalData.mem_dyadicBlocks

theorem block_lower_bound : TransferDataSpec.blockLowerBoundStatement := by
  rintro t X j U ht hL ⟨p, hp⟩
  obtain ⟨hpBand, _, hpU⟩ := Finset.mem_filter.mp hp
  have hpMin : primeMin t X < (p : ℝ) := by
    fin_cases j
    · exact ((mem_firstBand t X p).mp hpBand).2.1
    · obtain ⟨_, _, _, _, _, hb₁B₁, hB₁b₂, _⟩ := ht
      exact (Real.rpow_le_rpow_of_exponent_le hL (hb₁B₁.trans hB₁b₂).le).trans_lt
        ((mem_secondBand t X p).mp hpBand).2.1
  linarith

end

end OrdinaryV89.TransferData
