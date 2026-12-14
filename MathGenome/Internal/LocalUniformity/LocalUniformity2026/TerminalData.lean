import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.TerminalData

namespace LocalUniformity.TerminalData

noncomputable section

def parameters : TerminalDataSpec.parametersType := @TerminalDataSpec.parameters
def rho : TerminalDataSpec.rhoType := @TerminalDataSpec.rho
def G₀ : TerminalDataSpec.G₀Type := @TerminalDataSpec.G₀
def K : TerminalDataSpec.KType := @TerminalDataSpec.K
def IsAdmissible : TerminalDataSpec.IsAdmissibleType := @TerminalDataSpec.IsAdmissible
def IsTerminalSize : TerminalDataSpec.IsTerminalSizeType := @TerminalDataSpec.IsTerminalSize
def IsTerminalData : TerminalDataSpec.IsTerminalDataType := @TerminalDataSpec.IsTerminalData
def band : TerminalDataSpec.bandType := @TerminalDataSpec.band
def mass : TerminalDataSpec.massType := @TerminalDataSpec.mass
def bandMark : TerminalDataSpec.bandMarkType := @TerminalDataSpec.bandMark
def W₀ : TerminalDataSpec.W₀Type := @TerminalDataSpec.W₀
def W : TerminalDataSpec.WType := @TerminalDataSpec.W
def pieceCount : TerminalDataSpec.pieceCountType := @TerminalDataSpec.pieceCount
def pieceLength : TerminalDataSpec.pieceLengthType := @TerminalDataSpec.pieceLength
def IsModulus : TerminalDataSpec.IsModulusType := @TerminalDataSpec.IsModulus
def IsCommonSpectrum : TerminalDataSpec.IsCommonSpectrumType := @TerminalDataSpec.IsCommonSpectrum
def spectrumValue : TerminalDataSpec.spectrumValueType := @TerminalDataSpec.spectrumValue
def IsPieceSpectrum : TerminalDataSpec.IsPieceSpectrumType := @TerminalDataSpec.IsPieceSpectrum
def IsSupportedOnModulus : TerminalDataSpec.IsSupportedOnModulusType := @TerminalDataSpec.IsSupportedOnModulus
def modulusPart : TerminalDataSpec.modulusPartType := @TerminalDataSpec.modulusPart
def coprimeW₀ : TerminalDataSpec.coprimeW₀Type := @TerminalDataSpec.coprimeW₀
def coprimeW : TerminalDataSpec.coprimeWType := @TerminalDataSpec.coprimeW
def PrimeCoefficientsBounded : TerminalDataSpec.PrimeCoefficientsBoundedType := @TerminalDataSpec.PrimeCoefficientsBounded
def IsRemainder : TerminalDataSpec.IsRemainderType := @TerminalDataSpec.IsRemainder
def blockBand : TerminalDataSpec.blockBandType := @TerminalDataSpec.blockBand
def dyadicBlocks : TerminalDataSpec.dyadicBlocksType := @TerminalDataSpec.dyadicBlocks
def primePolynomial : TerminalDataSpec.primePolynomialType := @TerminalDataSpec.primePolynomial
def primeMin : TerminalDataSpec.primeMinType := @TerminalDataSpec.primeMin
def ν₀ : TerminalDataSpec.ν₀Type := @TerminalDataSpec.ν₀
def exceptionalFrequencies : TerminalDataSpec.exceptionalFrequenciesType := @TerminalDataSpec.exceptionalFrequencies
def cofactorScale : TerminalDataSpec.cofactorScaleType := @TerminalDataSpec.cofactorScale
def cofactorInterval : TerminalDataSpec.cofactorIntervalType := @TerminalDataSpec.cofactorInterval
def cofactorPolynomial : TerminalDataSpec.cofactorPolynomialType := @TerminalDataSpec.cofactorPolynomial

private theorem prime_of_mem_band {t : TerminalParameters} {X : ℝ} {j : Fin 2} {p : ℕ}
    (hp : p ∈ band t X j) : p.Prime := by
  unfold band TerminalDataSpec.band at hp
  split at hp <;>
    simp only [SpecdefSpec.logPrimeBand, completePrimeBand, primesUpTo, Finset.mem_filter] at hp <;>
    exact hp.1.2

private theorem dyadic_index_eq {p k : ℕ} (hp : 2 ≤ p) :
    Nat.log 2 (p - 1) = k ↔ (2 : ℝ) ^ k < (p : ℝ) ∧ (p : ℝ) ≤ 2 * (2 : ℝ) ^ k := by
  have hne : p - 1 ≠ 0 := by omega
  constructor
  · intro hlog
    have hlo := Nat.pow_log_le_self 2 hne
    have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (p - 1)
    rw [hlog] at hlo hhi
    rw [pow_succ'] at hhi
    have hlo' : 2 ^ k < p := by omega
    have hhi' : p ≤ 2 * 2 ^ k := by omega
    exact ⟨by exact_mod_cast hlo', by exact_mod_cast hhi'⟩
  · rintro ⟨hlo, hhi⟩
    have hlo' : 2 ^ k < p := by exact_mod_cast hlo
    have hhi' : p ≤ 2 * 2 ^ k := by exact_mod_cast hhi
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ']
      omega

theorem mem_dyadicBlocks : TerminalDataSpec.memDyadicBlocksStatement := by
  intro t X j k
  change k ∈ (band t X j).image (fun p => Nat.log 2 (p - 1)) ↔
    ((band t X j).filter (fun p : ℕ => (2 : ℝ) ^ k < (p : ℝ) ∧
      (p : ℝ) ≤ 2 * (2 : ℝ) ^ k)).Nonempty
  constructor
  · intro hk
    obtain ⟨p, hp, hk⟩ := Finset.mem_image.mp hk
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, (dyadic_index_eq (prime_of_mem_band hp).two_le).mp hk⟩⟩
  · rintro ⟨p, hp⟩
    obtain ⟨hp, hk⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_image.mpr ⟨p, hp, (dyadic_index_eq (prime_of_mem_band hp).two_le).mpr hk⟩

theorem mem_cofactorInterval : TerminalDataSpec.memCofactorIntervalStatement := by
  intro Z d m
  simp only [TerminalDataSpec.cofactorInterval, initialSegment, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hm, hhi⟩, hlo⟩
    exact ⟨hm, hlo, (Nat.le_floor_iff' (Nat.ne_of_gt hm)).mp hhi⟩
  · rintro ⟨hm, hlo, hhi⟩
    exact ⟨⟨hm, (Nat.le_floor_iff' (Nat.ne_of_gt hm)).mpr hhi⟩, hlo⟩

end

end LocalUniformity.TerminalData
