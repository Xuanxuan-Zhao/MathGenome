import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Euclidean
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Hardy.AtomicData
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Hardy.AtomicHardySpace
import Mathlib.Tactic.NormNum

/-! The complex atomic Hardy space on Euclidean Lebesgue measure. -/

open MeasureTheory
open scoped ENNReal

namespace AN06.Hardy

noncomputable section

abbrev L1 := Specs.AN06.Hardy.L1

/-- The mean-zero ball atoms with the essential supremum size condition. -/
abbrev IsAtom := @Specs.AN06.Hardy.IsAtom
abbrev Atom := Specs.AN06.Hardy.Atom

/-- Complex absolutely summable coefficients indexed by the entire atom dictionary. -/
abbrev Coefficients := Specs.AN06.Hardy.Coefficients

/-- Sum the weighted atoms in Lebesgue L¹. -/
abbrev synthesis := Specs.AN06.Hardy.synthesis

/-- Atomic H¹ with the norm of the quotient by the synthesis kernel. -/
abbrev H1 := Specs.AN06.Hardy.H1

/-- The canonical map into Lebesgue L¹ induced by synthesis. -/
abbrev embedding := Specs.AN06.Hardy.embedding

/-- The mean-zero ball atoms with finite L² norm bounded by `|B|⁻¹ᐟ²`. -/
abbrev IsTwoAtom := @Specs.AN06.Hardy.IsTwoAtom
abbrev TwoAtom := Specs.AN06.Hardy.TwoAtom

/-- Representation by a sequence of two-atoms with absolutely summable coefficients. -/
abbrev HasTwoAtomicSeries := @Specs.AN06.Hardy.HasTwoAtomicSeries

/-- The infimum of absolute coefficient sums on the two-atomic range. -/
abbrev twoAtomicNorm := @Specs.AN06.Hardy.twoAtomicNorm

variable {d : ℕ}

/-- On Euclidean space the positive radius ensures positive finite ball measure. -/
theorem isAtom_iff (a : L1 d) :
    IsAtom a ↔ (∫ x, a x) = 0 ∧
      ∃ c : Fourier.Euclidean d, ∃ r : ℝ, 0 < r ∧
        ∀ᵐ x ∂volume, (x ∉ Metric.ball c r → a x = 0) ∧
          ‖a x‖ ≤ (volume.real (Metric.ball c r))⁻¹ := by
  change ExpandedFA.Hardy.AtomicHardySpaceSpec.IsAtomValue volume a ↔ _
  constructor
  · rintro ⟨hmean, c, r, hr, _, _, ha⟩
    exact ⟨hmean, c, r, hr, ha⟩
  · rintro ⟨hmean, c, r, hr, ha⟩
    exact ⟨hmean, c, r, hr, (Metric.measure_ball_pos volume c hr).ne',
      measure_ball_ne_top, ha⟩

theorem atom_norm_le_one (a : Atom d) : ‖a.val‖ ≤ 1 :=
  ExpandedFA.Hardy.AtomicHardySpace.atom_norm_le volume a

theorem synthesis_hasSum (c : Coefficients d) :
    HasSum (fun a => c a • a.val) (synthesis d c) ∧
      ‖synthesis d c‖ ≤ ∑' a, ‖c a‖ :=
  ExpandedFA.Hardy.AtomicHardySpace.synthesis_series volume c

/-- The weaker atoms use the ordinary norm of the corresponding L² class. -/
theorem isTwoAtom_iff (a : L1 d) :
    IsTwoAtom a ↔
      ∃ b : Fourier.L2 d, (b : Fourier.Euclidean d → ℂ) =ᵐ[volume] a ∧
        (∫ x, a x) = 0 ∧
        ∃ c : Fourier.Euclidean d, ∃ r : ℝ, 0 < r ∧
          (∀ᵐ x ∂volume, x ∉ Metric.ball c r → a x = 0) ∧
          ‖b‖ ≤ (volume.real (Metric.ball c r)) ^ (-(1 / 2 : ℝ)) := by
  change ExpandedFA.Hardy.HardyPAtomsSpec.IsPAtom d 2 a ↔ _
  have hexp : (1 / (2 : ℝ) - 1) = -(1 / 2 : ℝ) := by norm_num
  rw [ExpandedFA.Hardy.HardyPAtomsSpec.IsPAtom, ENNReal.ofReal_ofNat, hexp]
  constructor
  · rintro ⟨ha, hmean, c, r, hr, hsupp, hsize⟩
    refine ⟨ha.toLp a, ha.coeFn_toLp, hmean, c, r, hr, hsupp, ?_⟩
    rwa [Lp.norm_toLp]
  · rintro ⟨b, hba, hmean, c, r, hr, hsupp, hsize⟩
    refine ⟨(Lp.memLp b).ae_eq hba, hmean, c, r, hr, hsupp, ?_⟩
    rwa [Lp.norm_def, eLpNorm_congr_ae hba] at hsize

end

end AN06.Hardy
