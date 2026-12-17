import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Shift
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PowerIndex

namespace ComplexShiftLimits

abbrev momentExponents (X : ProcessLaw Circle) : Set ℤ :=
  PowerIndexSpec.momentExponents X

noncomputable abbrev powerIndex (X : ProcessLaw Circle) : ℕ :=
  PowerIndexSpec.powerIndex X

/-- The signed exponents generate the subgroup of multiples of the power index. -/
theorem powerIndex_generates (X : ProcessLaw Circle) :
    AddSubgroup.closure (momentExponents X) = AddSubgroup.zmultiples (powerIndex X : ℤ) := by
  rw [← Submodule.span_int_eq_addSubgroupClosure]
  ext b
  change b ∈ Ideal.span (momentExponents X) ↔
    b ∈ AddSubgroup.zmultiples (powerIndex X : ℤ)
  rw [Submodule.IsPrincipal.mem_iff_generator_dvd, Int.mem_zmultiples_iff]
  exact Int.natAbs_dvd.symm

/-- A natural number divides the index exactly when it divides every occurring exponent. -/
theorem dvd_powerIndex_iff (X : ProcessLaw Circle) (d : ℕ) :
    d ∣ powerIndex X ↔ ∀ b ∈ momentExponents X, (d : ℤ) ∣ b := by
  change d ∣ (Submodule.IsPrincipal.generator (Ideal.span (momentExponents X))).natAbs ↔ _
  rw [← Int.natCast_dvd, Submodule.IsPrincipal.dvd_generator_span_iff]

/-- The convention of index zero is exactly the case of empty exponent support. -/
theorem powerIndex_eq_zero_iff (X : ProcessLaw Circle) :
    powerIndex X = 0 ↔ momentExponents X = ∅ := by
  rw [← zero_dvd_iff, dvd_powerIndex_iff]
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro b hb
    exact hb.1 (zero_dvd_iff.mp (h b hb))
  · intro h
    simp [h]

end ComplexShiftLimits
