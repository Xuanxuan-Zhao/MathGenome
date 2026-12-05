import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesovToDifference
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.DifferenceToBesov
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.BesovDifferences

open scoped ENNReal

namespace AN06.FunctionSpaces

open AN06.Fourier

/-- Finite Besov norm is equivalent to having a regular representative with
finite first-difference norm. -/
theorem besov_iff_continuousDifferenceNorm :
    Specs.AN06.FunctionSpaces.besovIffContinuousDifferenceNormType := by
  intro d hd χ s hs hs' p q hp hq u
  change besovNorm χ s p q u < ∞ ↔ ∃ f : EuclideanLp d p,
    Tempered.regularLp f = u ∧ continuousDifferenceNorm s q f < ∞
  constructor
  · intro hu
    obtain ⟨B, _, hBfin, hdiff⟩ := @besov_to_difference d hd χ s p q hp hq hs hs'
    obtain ⟨f, hf, hbound⟩ := hdiff u hu
    exact ⟨f, hf, hbound.trans_lt (ENNReal.mul_lt_top hBfin hu)⟩
  · rintro ⟨f, hf, hfin⟩
    obtain ⟨A, _, hAfin, hbesov⟩ :=
      @besovNorm_le_continuousDifferenceNorm d hd χ s hs hs' p q hp hq
    rw [← hf]
    exact (hbesov f).trans_lt (ENNReal.mul_lt_top hAfin hfin)

/-- The norm equivalence also holds for the extended expressions on all
regular classes. -/
theorem besov_continuousDifferenceNorm_equiv :
    Specs.AN06.FunctionSpaces.besovContinuousDifferenceNormEquivType := by
  intro d hd χ s hs hs' p q hp hq
  obtain ⟨A, hA, hAfin, hbesov⟩ :=
    @besovNorm_le_continuousDifferenceNorm d hd χ s hs hs' p q hp hq
  obtain ⟨B, hB, hBfin, hdiff⟩ := @besov_to_difference d hd χ s p q hp hq hs hs'
  refine ⟨A, B, hA, hAfin, hB, hBfin, fun f => ⟨hbesov f, ?_⟩⟩
  by_cases hfin : besovNorm χ s p q (Tempered.regularLp f) < ∞
  · obtain ⟨g, hg, hbound⟩ := hdiff (Tempered.regularLp f) hfin
    have hgf : g = f := Tempered.regularLp_injective hg
    simpa only [hgf] using hbound
  · have htop := top_le_iff.mp (le_of_not_gt hfin)
    change continuousDifferenceNorm s q f ≤ B * besovNorm χ s p q (Tempered.regularLp f)
    rw [htop, ENNReal.mul_top hB.ne']
    exact le_top

/-- Membership is independent of the admissible dyadic cutoff. -/
theorem besov_cutoff_independent : Specs.AN06.FunctionSpaces.besovCutoffIndependentType := by
  intro d hd χ ψ s hs hs' p q hp hq u
  exact (@besov_iff_continuousDifferenceNorm d hd χ s hs hs' p q hp hq u).trans
    (@besov_iff_continuousDifferenceNorm d hd ψ s hs hs' p q hp hq u).symm

end AN06.FunctionSpaces
