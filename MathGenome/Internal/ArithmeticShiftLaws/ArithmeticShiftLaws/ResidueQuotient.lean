import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueQuotient
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueLimits
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApDivision

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ArithmeticShiftLaws.ResidueQuotient

open ResidueQuotientSpec ResidueSpecs
open OrdinaryV89 (PrimeIntegers)
open OrdinaryV89.ApDivision (divisionHomeomorph)

noncomputable section

abbrev divide := @ResidueQuotientSpec.divide
abbrev rescale := @ResidueQuotientSpec.rescale
abbrev unitPart := ResidueQuotientSpec.unitPart
abbrev rationalUnitPart := ResidueQuotientSpec.rationalUnitPart

private theorem mul_injective (d : ℕ) [NeZero d] :
    Function.Injective (fun x : profiniteIntValue => (d : profiniteIntValue) * x) :=
  (OrdinaryV89.ApDivision.image d).2.1

private theorem divide_eq_inverse (d : ℕ) [NeZero d] (z : Divisible d) :
    divide d z = (divisionHomeomorph d).symm z := by
  have hz : (d : profiniteIntValue) * (divisionHomeomorph d).symm z = z.val :=
    congrArg Subtype.val ((divisionHomeomorph d).apply_symm_apply z)
  unfold divide ResidueQuotientSpec.divide
  rw [← hz]
  exact Function.leftInverse_invFun (mul_injective d) _

theorem divideContinuous : divideContinuousStatement := by
  intro d hd
  change Continuous (divide d)
  have h : divide d = (divisionHomeomorph d).symm := funext (divide_eq_inverse d)
  rw [h]
  exact (divisionHomeomorph d).symm.continuous

theorem rescaleContinuous : rescaleContinuousStatement := by
  intro c d hd
  exact continuous_const.mul (divideContinuous d)

theorem divideMul : divideMulStatement := by
  intro d hd z
  change (d : profiniteIntValue) * divide d z = z.val
  rw [divide_eq_inverse]
  exact congrArg Subtype.val ((divisionHomeomorph d).apply_symm_apply z)

theorem divideResidue : divideResidueStatement := by
  intro d m hd hm z
  let : NeZero (d * m) := ⟨mul_ne_zero (NeZero.ne d) (NeZero.ne m)⟩
  let r := residueValue m (divide d z)
  have h := (OrdinaryV89.ApDivision.residue_multiply_eq_iff d m (divide d z) r).mpr rfl
  change residueValue (d * m) ((d : profiniteIntValue) * divide d z) =
    ((d * r.val : ℕ) : ZMod (d * m)) at h
  rw [divideMul d z] at h
  change (residueValue (d * m) z.val).val = d * r.val
  rw [h, ZMod.val_natCast_of_lt
    (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt r) (Nat.pos_of_ne_zero (NeZero.ne d)))]

theorem rescaleNat : rescaleNatStatement := by
  intro c d n hd h
  let hz : dividesValue d (n : profiniteIntValue) := by
    change residueValue d (n : profiniteIntValue) = 0
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff n d).mpr h
  have hq : divide d ⟨(n : profiniteIntValue), hz⟩ = (n / d : ℕ) := by
    apply mul_injective d
    change (d : profiniteIntValue) * divide d ⟨(n : profiniteIntValue), hz⟩ =
      (d : profiniteIntValue) * ((n / d : ℕ) : profiniteIntValue)
    rw [divideMul, ← Nat.cast_mul, Nat.mul_div_cancel' h]
  change (c : profiniteIntValue) * divide d ⟨(n : profiniteIntValue), hz⟩ = _
  rw [hq, Nat.cast_mul]

theorem rescaleInverse : rescaleInverseStatement := by
  intro c d hc hd
  refine ⟨(divisionHomeomorph d).symm.trans (divisionHomeomorph c), ?_, ?_⟩
  · intro z
    change (c : profiniteIntValue) * (divisionHomeomorph d).symm z =
      (c : profiniteIntValue) * divide d z
    rw [divide_eq_inverse]
  · intro z
    change (d : profiniteIntValue) * (divisionHomeomorph c).symm z =
      (d : profiniteIntValue) * divide c z
    rw [divide_eq_inverse]

theorem affineClassMass : affineClassMassStatement := by
  intro a ha b
  exact (ResidueLimits.uniformResidues.2.2 haarValue).mp rfl a (b : ZMod a)

theorem affinePushforward : affinePushforwardStatement := by
  intro a ha b
  let t : profiniteIntValue → profiniteIntValue := fun z => z + diagonalValue b
  let S : Set profiniteIntValue := {z | residueValue a z = (b : ZMod a)}
  have ht := ResidueLimits.translationInvariant (diagonalValue b)
  have hS : MeasurableSet S :=
    (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber a (b : ZMod a)).1.measurableSet
  have hpre : t ⁻¹' S = OrdinaryV89.ApDivisionSpec.zeroClass a := by
    ext z
    change residueValue a (z + diagonalValue b) = (b : ZMod a) ↔ residueValue a z = 0
    change residueValue a (z + (b : profiniteIntValue)) = (b : ZMod a) ↔ _
    rw [map_add, map_intCast, add_eq_right]
  have hmul : Measurable (OrdinaryV89.ApDivisionSpec.multiply a) :=
    (OrdinaryV89.ApDivision.image a).1.measurable
  change Measure.map (t ∘ OrdinaryV89.ApDivisionSpec.multiply a) haarValue =
    (a : ℝ≥0∞) • haarValue.restrict S
  rw [← Measure.map_map ht.measurable hmul, OrdinaryV89.ApDivision.pushforward a,
    Measure.map_smul _ ht.measurable.aemeasurable, ← hpre, ← Measure.restrict_map ht.measurable hS, ht.map_eq]

theorem rescalePushforward : rescalePushforwardStatement := by
  intro c d hc hd
  let e : profiniteIntValue ≃ₜ Divisible d := divisionHomeomorph d
  let i : Divisible d → profiniteIntValue := Subtype.val
  have hi : MeasurableEmbedding i :=
    MeasurableEmbedding.subtype_coe (OrdinaryV89.ApDivision.image d).2.2.2.1.measurableSet
  have hnat : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hmap : Measure.map e ((d : ℝ≥0∞)⁻¹ • haarValue) = haarValue.comap i := by
    apply hi.map_injective
    rw [Measure.map_map hi.measurable e.continuous.measurable, hi.map_comap,
      Measure.map_smul _ (hi.measurable.comp e.continuous.measurable).aemeasurable]
    change (d : ℝ≥0∞)⁻¹ • Measure.map (OrdinaryV89.ApDivisionSpec.multiply d) haarValue =
      haarValue.restrict (range i)
    rw [OrdinaryV89.ApDivision.pushforward d, smul_smul,
      ENNReal.inv_mul_cancel hnat (ENNReal.natCast_ne_top d), one_smul]
    congr 1
    exact Subtype.range_coe.symm
  rw [← hmap, Measure.map_map (rescaleContinuous c d).measurable e.continuous.measurable]
  have hcomp : rescale c d ∘ e = OrdinaryV89.ApDivisionSpec.multiply c := by
    funext z
    change (c : profiniteIntValue) * divide d (e z) = (c : profiniteIntValue) * z
    rw [divide_eq_inverse]
    exact congrArg ((c : profiniteIntValue) * ·) (e.symm_apply_apply z)
  rw [hcomp, Measure.map_smul _ (OrdinaryV89.ApDivision.image c).1.measurable.aemeasurable,
    OrdinaryV89.ApDivision.pushforward c, smul_smul]
  rfl

theorem coordinatesNonzero : coordinatesNonzeroStatement := by
  filter_upwards [ResidueLimits.finiteValuations] with z hz p hp
  apply hz p 0
  have h : translateValue 0 z = z := by simp [translateValue, diagonalValue]
  rw [h]
  exact ComplexShiftLimits.extendedValuationAtZero p z hp

private theorem natCast_apply_ne_zero (n : ℕ) [NeZero n] (p : Nat.Primes) :
    (n : profiniteIntValue) p ≠ 0 := by
  change (n : PrimeIntegers p) ≠ 0
  exact Nat.cast_ne_zero.mpr (NeZero.ne n)

private theorem divide_apply_ne_zero (d : ℕ) [NeZero d] (z : Divisible d)
    (p : Nat.Primes) (hz : z.val p ≠ 0) : divide d z p ≠ 0 := by
  intro h
  apply hz
  rw [← divideMul d z]
  change (d : PrimeIntegers p) * divide d z p = 0
  rw [h, mul_zero]

theorem rescaleNonzero : rescaleNonzeroStatement := by
  intro c d hc hd z p hz
  exact mul_ne_zero (natCast_apply_ne_zero c p) (divide_apply_ne_zero d z p hz)

private theorem valuation_mul (x y : profiniteIntValue) (p : Nat.Primes)
    (hx : x p ≠ 0) (hy : y p ≠ 0) :
    valuationValue p (x * y) = valuationValue p x + valuationValue p y :=
  PadicInt.valuation_mul hx hy

theorem rescaleValuation : rescaleValuationStatement := by
  intro c d hc hd z p hz
  have hq := divide_apply_ne_zero d z p hz
  have he := valuation_mul (d : profiniteIntValue) (divide d z) p (natCast_apply_ne_zero d p) hq
  rw [divideMul d z] at he
  have hdv : valuationValue p (d : profiniteIntValue) = d.factorization p.val :=
    ComplexShiftLimits.ResidueSampling.valuationNatCast p d
  have hcv : valuationValue p (c : profiniteIntValue) = c.factorization p.val :=
    ComplexShiftLimits.ResidueSampling.valuationNatCast p c
  rw [hdv] at he
  change (valuationValue p ((c : profiniteIntValue) * divide d z) : ℤ) = _
  rw [valuation_mul _ _ _ (natCast_apply_ne_zero c p) hq,
    hcv]
  omega

private theorem unitPart_apply (z : profiniteIntValue) (p : Nat.Primes) (hz : z p ≠ 0) :
    (unitPart z : profiniteIntValue) p = (PadicInt.unitCoeff hz : PrimeIntegers p) := by
  classical
  change (if h : z p = 0 then (1 : (PrimeIntegers p)ˣ) else PadicInt.unitCoeff h).val = _
  rw [dite_eq_right hz]

private theorem unitPart_eq_one_at_zero (z : profiniteIntValue) (p : Nat.Primes) (hz : z p = 0) :
    (unitPart z : profiniteIntValue) p = 1 := by
  classical
  change (if h : z p = 0 then (1 : (PrimeIntegers p)ˣ) else PadicInt.unitCoeff h).val = _
  rw [dite_eq_left hz]
  rfl

private theorem unitPart_mul (x y : profiniteIntValue)
    (hx : ∀ p, x p ≠ 0) (hy : ∀ p, y p ≠ 0) :
    unitPart (x * y) = unitPart x * unitPart y := by
  apply Units.ext
  funext p
  change (unitPart (x * y) : profiniteIntValue) p =
    (unitPart x : profiniteIntValue) p * (unitPart y : profiniteIntValue) p
  rw [unitPart_apply _ _ (mul_ne_zero (hx p) (hy p)), unitPart_apply _ _ (hx p),
    unitPart_apply _ _ (hy p)]
  apply PadicInt.ext
  rw [PadicInt.coe_mul, PadicInt.unitCoeff_coe, PadicInt.unitCoeff_coe, PadicInt.unitCoeff_coe]
  change ((x p * y p : PrimeIntegers p) : ℚ_[p.val]) *
      (p.val : ℚ_[p.val]) ^ (-(x p * y p).valuation : ℤ) = _
  rw [PadicInt.valuation_mul (hx p) (hy p), PadicInt.coe_mul, Nat.cast_add, neg_add,
    zpow_add₀ (Nat.cast_ne_zero.mpr p.property.ne_zero)]
  ac_rfl

theorem unitPartPrime : unitPartPrimeStatement := by
  intro p
  rw [unitPart_apply _ _ (natCast_apply_ne_zero p.val p)]
  apply PadicInt.ext
  rw [PadicInt.unitCoeff_coe]
  change ((p.val : PrimeIntegers p) : ℚ_[p.val]) *
    (p.val : ℚ_[p.val]) ^ (-(p.val : PrimeIntegers p).valuation : ℤ) = _
  rw [PadicInt.valuation_p, PadicInt.coe_natCast, PadicInt.coe_one]
  simp [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr p.property.ne_zero : (p.val : ℚ_[p.val]) ≠ 0)]


private theorem unitPart_nat_mul (a b : ℕ) [NeZero a] [NeZero b] :
    unitPart ((a * b : ℕ) : profiniteIntValue) =
      unitPart (a : profiniteIntValue) * unitPart (b : profiniteIntValue) := by
  push_cast
  exact unitPart_mul _ _ (natCast_apply_ne_zero a) (natCast_apply_ne_zero b)

private theorem numAbs_div_den {r : ℚ} (hr : 0 < r) :
    (r.num.natAbs : ℚ) / (r.den : ℚ) = r := by
  have hn : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hr).le
  have hcast : (r.num.natAbs : ℚ) = (r.num : ℚ) := by
    rw [← Int.cast_natCast, hn]
  rw [hcast, Rat.num_div_den]

private theorem numAbs_pos {r : ℚ} (hr : 0 < r) : 0 < r.num.natAbs :=
  Nat.pos_of_ne_zero (fun h => (Rat.num_pos.mpr hr).ne' (Int.natAbs_eq_zero.mp h))

theorem rationalUnitPartDiv : rationalUnitPartDivStatement := by
  intro c d hc hd
  let r : ℚ := (c : ℚ) / d
  have hr : 0 < r := div_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne c))
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))
  let : NeZero r.num.natAbs := ⟨(numAbs_pos hr).ne'⟩
  let : NeZero r.den := ⟨r.den_pos.ne'⟩
  have he : (r.num.natAbs : ℚ) * (d : ℚ) = (c : ℚ) * (r.den : ℚ) :=
    (div_eq_div_iff (by exact_mod_cast r.den_pos.ne') (by exact_mod_cast NeZero.ne d)).mp
      (numAbs_div_den hr)
  have hnat : r.num.natAbs * d = c * r.den := by exact_mod_cast he
  change unitPart (r.num.natAbs : profiniteIntValue) / unitPart (r.den : profiniteIntValue) = _
  rw [div_eq_div_iff_mul_eq_mul, ← unitPart_nat_mul, ← unitPart_nat_mul, hnat]

theorem rationalUnitPartNat : rationalUnitPartNatStatement := by
  intro n hn
  have h := rationalUnitPartDiv n 1
  have hOne : unitPart (1 : profiniteIntValue) = 1 := by
    have hm := unitPart_mul 1 1 (fun _ => one_ne_zero) (fun _ => one_ne_zero)
    rw [one_mul] at hm
    exact mul_left_cancel ((mul_one _).trans hm).symm
  change rationalUnitPart (n : ℚ) = unitPart (n : profiniteIntValue)
  simpa only [Nat.cast_one, div_one, hOne] using h

theorem rationalUnitPartMul : rationalUnitPartMulStatement := by
  intro r s hr hs
  let : NeZero r.num.natAbs := ⟨(numAbs_pos hr).ne'⟩
  let : NeZero s.num.natAbs := ⟨(numAbs_pos hs).ne'⟩
  let : NeZero r.den := ⟨r.den_pos.ne'⟩
  let : NeZero s.den := ⟨s.den_pos.ne'⟩
  have hmul : r * s =
      ((r.num.natAbs * s.num.natAbs : ℕ) : ℚ) / ((r.den * s.den : ℕ) : ℚ) := by
    push_cast
    rw [← div_mul_div_comm, numAbs_div_den hr, numAbs_div_den hs]
  have h := rationalUnitPartDiv (r.num.natAbs * s.num.natAbs) (r.den * s.den)
  change rationalUnitPart _ =
    unitPart ((r.num.natAbs * s.num.natAbs : ℕ) : profiniteIntValue) /
      unitPart ((r.den * s.den : ℕ) : profiniteIntValue) at h
  change rationalUnitPart (r * s) =
    (unitPart (r.num.natAbs : profiniteIntValue) / unitPart (r.den : profiniteIntValue)) *
    (unitPart (s.num.natAbs : profiniteIntValue) / unitPart (s.den : profiniteIntValue))
  rw [hmul, h, unitPart_nat_mul, unitPart_nat_mul]
  rw [div_mul_div_comm]

theorem rescaleUnitPart : rescaleUnitPartStatement := by
  intro c d hc hd z hz
  have hq (p : Nat.Primes) := divide_apply_ne_zero d z p (hz p)
  have hdq := unitPart_mul (d : profiniteIntValue) (divide d z) (natCast_apply_ne_zero d) hq
  rw [divideMul d z] at hdq
  change unitPart ((c : profiniteIntValue) * divide d z) =
    rationalUnitPart ((c : ℚ) / (d : ℚ)) * unitPart z.val
  have h := rationalUnitPartDiv c d
  change rationalUnitPart _ = _ at h
  rw [unitPart_mul _ _ (natCast_apply_ne_zero c) hq, h, hdq,
    ← mul_assoc, div_mul_cancel]

theorem unitPartMeasurable : unitPartMeasurableStatement := by
  classical
  let : MeasurableSpace (OrdinaryV89.ProfiniteIntˣ) := borel _
  let : BorelSpace (OrdinaryV89.ProfiniteIntˣ) := ⟨rfl⟩
  let (p : Nat.Primes) : MeasurableSpace ℚ_[p.val] := borel _
  let (p : Nat.Primes) : BorelSpace ℚ_[p.val] := ⟨rfl⟩
  let e (u : OrdinaryV89.ProfiniteIntˣ) (p : Nat.Primes) : ℚ_[p.val] :=
    ((u : OrdinaryV89.ProfiniteInt) p : ℚ_[p.val])
  have he : Continuous e := continuous_pi fun p =>
    continuous_subtype_val.comp ((continuous_apply p).comp Units.continuous_val)
  have hi : Function.Injective e := by
    intro u v h
    apply Units.ext
    funext p
    exact PadicInt.ext (congrFun h p)
  have hme := (he.isClosedEmbedding hi).measurableEmbedding
  change Measurable unitPart
  apply hme.measurable_comp_iff.mp
  apply Measurable.of_eval
  intro p
  have hm : Measurable (fun z : profiniteIntValue => (z p : ℚ_[p.val])) :=
    (show Continuous (fun z : profiniteIntValue => (z p : ℚ_[p.val])) from
      continuous_subtype_val.comp (continuous_apply p)).measurable
  have hv : Measurable (fun n : ℕ => (p.val : ℚ_[p.val]) ^ (-(n : ℤ))) :=
    measurable_of_countable _
  have hz : MeasurableSet {z : profiniteIntValue | z p = 0} :=
    (isClosed_singleton.preimage (continuous_apply p)).measurableSet
  let f : profiniteIntValue → ℚ_[p.val] :=
    {z | z p = 0}.piecewise (fun _ => 1)
      (fun z => (z p : ℚ_[p.val]) * (p.val : ℚ_[p.val]) ^ (-(valuationValue p z : ℤ)))
  have hf : Measurable f :=
    measurable_const.piecewise hz (hm.mul (hv.comp (ComplexShiftLimits.measurableValuation p)))
  have hfun : (fun z : profiniteIntValue => e (unitPart z) p) = f := by
    funext z
    by_cases h : z p = 0
    · simp [e, f, h, unitPart_eq_one_at_zero z p h]
    · simp [e, f, h, unitPart_apply z p h, PadicInt.unitCoeff_coe, valuationValue,
        ComplexShiftLimits.ResidueSpec.valuation]
  exact hfun.symm ▸ hf

end
end ArithmeticShiftLaws.ResidueQuotient
