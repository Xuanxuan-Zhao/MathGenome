import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Residues
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Residues

namespace ArithmeticShiftLaws

open MeasureTheory Set

noncomputable section

/-- The profinite integers, represented by the product of all prime-local integer rings. -/
abbrev ProfiniteInt := OrdinaryV89.ProfiniteInt

abbrev residueHaar : Measure ProfiniteInt := ComplexShiftLimits.ResidueSpec.residueHaar

abbrev residue (d : ℕ) [NeZero d] : ProfiniteInt →+* ZMod d :=
  ComplexShiftLimits.ResidueSpec.residue d

abbrev diagonal (n : ℤ) : ProfiniteInt := ComplexShiftLimits.ResidueSpec.diagonal n

abbrev translate (h : ℤ) (z : ProfiniteInt) : ProfiniteInt :=
  ComplexShiftLimits.ResidueSpec.translate h z

/-- Divisibility by a positive integer, tested in the corresponding finite quotient. -/
abbrev divides (d : ℕ) [NeZero d] (z : ProfiniteInt) : Prop :=
  OrdinaryV89.ProfiniteInt.Divides d z

abbrev extendedValuation (p : Nat.Primes) (z : ProfiniteInt) : WithTop ℤ :=
  ComplexShiftLimits.ResidueSpec.extendedValuation p z

/-- The finite valuation, with value zero at a zero local coordinate. -/
abbrev valuation (p : Nat.Primes) (z : ProfiniteInt) : ℕ :=
  ComplexShiftLimits.ResidueSpec.valuation p z

abbrev positionMeasure : Measure ℝ := ComplexShiftLimits.ResidueSamplingSpec.positionMeasure

/-- The joint law of the Haar residue and an independent uniform position. -/
abbrev residuePositionLaw : ProbabilityMeasure (ProfiniteInt × ℝ) :=
  ComplexShiftLimits.ResidueSamplingSpec.residuePositionLaw

theorem residueCompatible (d m : ℕ) [NeZero d] [NeZero m]
    (h : d ∣ m) (z : ProfiniteInt) :
    ZMod.castHom h (ZMod d) (residue m z) = residue d z :=
  OrdinaryV89.ProfiniteInt.residue_compatible d m h z

theorem existsUniqueOfCompatible (r : ∀ (d : ℕ) [NeZero d], ZMod d)
    (hr : ∀ (d m : ℕ) [NeZero d] [NeZero m] (h : d ∣ m),
      ZMod.castHom h (ZMod d) (r m) = r d) :
    ∃! z : ProfiniteInt, ∀ (d : ℕ) [NeZero d], residue d z = r d :=
  OrdinaryV89.ProfiniteInt.existsUnique_of_compatible r hr

@[simp] theorem residueDiagonal (d : ℕ) [NeZero d] (n : ℤ) :
    residue d (diagonal n) = (n : ZMod d) :=
  map_intCast (residue d) n

theorem residueTranslate (d : ℕ) [NeZero d] (h : ℤ) (z : ProfiniteInt) :
    residue d (translate h z) = residue d z + (h : ZMod d) := by
  change residue d (z + diagonal h) = _
  rw [map_add, residueDiagonal]

theorem valuationsAtZero (p : Nat.Primes) (z : ProfiniteInt) (hz : z p = 0) :
    extendedValuation p z = ⊤ ∧ valuation p z = 0 := by
  refine ⟨ComplexShiftLimits.extendedValuationAtZero p z hz, ?_⟩
  change (z p).valuation = 0
  rw [hz, PadicInt.valuation_zero]

theorem extendedValuationOfNonzero (p : Nat.Primes) (z : ProfiniteInt) (hz : z p ≠ 0) :
    extendedValuation p z = ((valuation p z : ℤ) : WithTop ℤ) :=
  ComplexShiftLimits.extendedValuationOfNonzero p z hz

theorem leExtendedValuationIffDivides (p : Nat.Primes) (z : ProfiniteInt) (k : ℕ) :
    (k : WithTop ℤ) ≤ extendedValuation p z ↔ divides (p.val ^ k) z :=
  ComplexShiftLimits.leExtendedValuationIffResidueZero p z k

theorem positionMeasureOpen : positionMeasure = volume.restrict (Ioo 0 1) :=
  (restrict_Ioo_eq_restrict_Icc (μ := (volume : Measure ℝ))).symm

instance positionMeasureProbability : IsProbabilityMeasure positionMeasure :=
  ⟨by simp [positionMeasure, ComplexShiftLimits.ResidueSamplingSpec.positionMeasure]⟩

end

end ArithmeticShiftLaws
