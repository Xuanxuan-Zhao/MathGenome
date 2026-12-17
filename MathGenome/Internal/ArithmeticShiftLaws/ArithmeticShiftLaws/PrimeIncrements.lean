import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeIncrements

open scoped BigOperators ENNReal

namespace ArithmeticShiftLaws.PrimeIncrements

noncomputable section

abbrev unitPart := PrimeIncrementsSpec.unitPart
abbrev primeUnitPart := PrimeIncrementsSpec.primeUnitPart
abbrev mapLabels := @PrimeIncrementsSpec.mapLabels
abbrev additiveIncrement := @PrimeIncrementsSpec.additiveIncrement
abbrev SatisfiesAdditiveRescaling := @PrimeIncrementsSpec.SatisfiesAdditiveRescaling
abbrev FactorsThroughResidue := @PrimeIncrementsSpec.FactorsThroughResidue
abbrev primeIncrement := @PrimeIncrementsSpec.primeIncrement
abbrev energyTerm := @PrimeIncrementsSpec.energyTerm
abbrev energy := @PrimeIncrementsSpec.energy
abbrev compensator := @PrimeIncrementsSpec.compensator
abbrev compensatedSum := @PrimeIncrementsSpec.compensatedSum

theorem unitPartCoordinate : PrimeIncrementsSpec.unitPartCoordinateStatement := by
  intro z p h
  simp [PrimeIncrementsSpec.unitPart, h]

theorem primeUnitPartCoordinate : PrimeIncrementsSpec.primeUnitPartCoordinateStatement := by
  intro p
  have hp : (p.val : OrdinaryV89.PrimeIntegers p) ≠ 0 := Nat.cast_ne_zero.mpr p.property.ne_zero
  have hdiag : ResidueSpecs.diagonalValue (p.val : ℤ) p =
      (p.val : OrdinaryV89.PrimeIntegers p) := by
    change ((p.val : ℤ) : OrdinaryV89.PrimeIntegers p) = _
    exact Int.cast_natCast _
  have hz : ResidueSpecs.diagonalValue (p.val : ℤ) p ≠ 0 := fun h => hp (hdiag.symm.trans h)
  rw [PrimeIncrementsSpec.primeUnitPart, unitPartCoordinate _ _ hz]
  have hval : (ResidueSpecs.diagonalValue (p.val : ℤ) p).valuation = 1 := by
    rw [hdiag, PadicInt.valuation_p]
  have hfactor := PadicInt.unitCoeff_spec hz
  rw [hval, pow_one] at hfactor
  apply Units.ext
  apply mul_right_cancel₀ hp
  simpa only [Units.val_one, one_mul] using hfactor.symm.trans hdiag

open OrbitCoordinatesSpec UnitCocycleSpec

theorem additiveIncrement_eq_unitClass :
    PrimeIncrementsSpec.additiveIncrement_eq_unitClassStatement := by
  intro B D _ _ _ K a b e f L c d _ z
  let primes := ((c * d).primeFactors.subtype Nat.Prime)
  let rescaled := (PartialDilationsSpec.dilation c d (z, 0)).1
  let imageClass : Bˣ →* Multiplicative (GStar a b) :=
    e.toMulEquiv.toMonoidHom.comp ((QuotientGroup.mk' K).comp (Units.map f.toMonoidHom))
  let labelAt (p : Nat.Primes) (x : ResidueSpecs.profiniteIntValue) :=
    L.val p (ResidueSpecs.valuationValue p x)
  change (∑ p ∈ primes, ((imageClass (labelAt p rescaled)).toAdd -
    (imageClass (labelAt p z)).toAdd)) =
      (imageClass (∏ p ∈ primes, labelAt p rescaled * (labelAt p z)⁻¹)).toAdd
  simp only [map_prod, toAdd_prod, map_mul, map_inv, toAdd_mul, toAdd_inv, sub_eq_add_neg]

theorem primeIncrement_zero : PrimeIncrementsSpec.primeIncrement_zeroStatement := by
  intro D _ _ K a b e A γ ψ p
  simp [PrimeIncrementsSpec.primeIncrement, A.property p, unitClass]

theorem energy_lt_top_iff : PrimeIncrementsSpec.energy_lt_top_iffStatement := by
  intro D _ _ K a b e A γ ψ
  change (∑' p, ENNReal.ofReal (energyTerm e A γ ψ p)) < ⊤ ↔ Summable (energyTerm e A γ ψ)
  have hnonneg (p : Nat.Primes) : 0 ≤ energyTerm e A γ ψ p := by
    exact div_nonneg (le_min zero_le_one (sq_nonneg _)) (Nat.cast_nonneg _)
  constructor
  · intro h
    simpa only [ENNReal.toReal_ofReal (hnonneg _)] using ENNReal.summable_toReal h.ne
  · exact Summable.tsum_ofReal_lt_top

end

end ArithmeticShiftLaws.PrimeIncrements
