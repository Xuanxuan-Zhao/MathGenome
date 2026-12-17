import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Residues
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Shift

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ComplexShiftLimits

noncomputable section

abbrev ProfiniteInt := @ResidueSpec.ProfiniteInt
abbrev residueHaar := @ResidueSpec.residueHaar
abbrev residue := @ResidueSpec.residue
abbrev diagonal := @ResidueSpec.diagonal
abbrev translate := @ResidueSpec.translate
abbrev digit := @ResidueSpec.digit
abbrev ModelCharacter := @ResidueSpec.ModelCharacter
abbrev characterStar := @ResidueSpec.characterStar
abbrev extendedValuation := @ResidueSpec.extendedValuation
abbrev valuation := @ResidueSpec.valuation
abbrev divideLocal := @ResidueSpec.divideLocal
abbrev stripPrime := @ResidueSpec.stripPrime
abbrev conductorPart := @ResidueSpec.conductorPart
abbrev stripConductor := @ResidueSpec.stripConductor
abbrev localCharacter := @ResidueSpec.localCharacter
abbrev principalAngle := @ResidueSpec.principalAngle
abbrev phaseOfAngles := @ResidueSpec.phaseOfAngles
abbrev SquareSummablePrimeWeights := @ResidueSpec.SquareSummablePrimeWeights
abbrev AdmissiblePhase := @ResidueSpec.AdmissiblePhase
abbrev primesThrough := @ResidueSpec.primesThrough
abbrev valuationMean := @ResidueSpec.valuationMean
abbrev centreRotation := @ResidueSpec.centreRotation
abbrev centredPrimeSum := @ResidueSpec.centredPrimeSum
abbrev centredSeries := @ResidueSpec.centredSeries
abbrev localFactor := @ResidueSpec.localFactor
abbrev localFactorPath := @ResidueSpec.localFactorPath
abbrev markedJointEmpiricalLaw := @ResidueSpec.markedJointEmpiricalLaw

theorem extendedValuationAtZero : ResidueSpec.extendedValuationAtZeroStatement := by
  intro p z hz
  change LocalUniformity.Compatible.valuation p.val (z p) = ⊤
  rw [hz]
  exact LocalUniformity.Compatible.Results.valuationZero p.val

theorem extendedValuationOfNonzero : ResidueSpec.extendedValuationOfNonzeroStatement := by
  intro p z hz
  have hz' : (z p : ℚ_[p.val]) ≠ 0 := by simpa using hz
  change Padic.addValuation (z p : ℚ_[p.val]) = (((z p).valuation : ℤ) : WithTop ℤ)
  rw [Padic.addValuation.apply hz', PadicInt.valuation_coe]

theorem leExtendedValuationIffResidueZero :
    ResidueSpec.leExtendedValuationIffResidueZeroStatement := by
  intro p z j
  change (j : WithTop ℤ) ≤ LocalUniformity.Compatible.valuation p.val (z p) ↔
    OrdinaryV89.ProfiniteInt.residue (p.val ^ j) z = 0
  rw [OrdinaryV89.ProfiniteInt.residue_at_prime_power]
  exact LocalUniformity.Compatible.Results.valuationResidue p.val (z p) j

theorem measurableDigit : ResidueSpec.measurableDigitStatement := by
  intro p k
  let decode : ZMod (p.val ^ (k + 1)) → ZMod p.val :=
    fun r => (r.val / p.val ^ k : ℕ)
  exact ((continuous_of_discreteTopology (f := decode)).comp
    ((LocalUniformity.Compatible.Results.residue_continuous p.val (k + 1)).comp
      (continuous_apply p))).measurable

theorem measurableValuation : ResidueSpec.measurableValuationStatement := by
  intro p
  apply measurable_to_countable'
  intro k
  have hp : (1 : ℝ) < (p.val : ℝ) := by exact_mod_cast p.property.one_lt
  have hnorm : Measurable (fun z : ProfiniteInt => ‖z p‖) :=
    (continuous_apply p).norm.measurable
  have heq : (valuation p) ⁻¹' ({k} : Set ℕ) =
      (fun z : ProfiniteInt => ‖z p‖) ⁻¹' {((p.val : ℝ) ^ (-(k : ℤ)))} ∪
        ((fun z : ProfiniteInt => z p) ⁻¹' {0} ∩ {z | k = 0}) := by
    ext z
    change (z p).valuation = k ↔
      ‖z p‖ = (p.val : ℝ) ^ (-(k : ℤ)) ∨ (z p = 0 ∧ k = 0)
    by_cases hz : z p = 0
    · have hpow : (p.val : ℝ) ^ (-(k : ℤ)) ≠ 0 :=
        zpow_ne_zero _ (ne_of_gt (zero_lt_one.trans hp))
      rw [hz, PadicInt.valuation_zero, norm_zero]
      simp only [true_and, hpow.symm, false_or]
      exact eq_comm
    · rw [PadicInt.norm_eq_zpow_neg_valuation hz,
        zpow_right_inj₀ (zero_lt_one.trans hp) hp.ne']
      simp only [neg_inj, Nat.cast_inj, hz, false_and, or_false]
  rw [heq]
  exact (hnorm (measurableSet_singleton _)).union
    (((continuous_apply p).measurable (measurableSet_singleton _)).inter
      (if hk : k = 0 then by simp [hk] else by simp [hk]))

private theorem measurableDivideLocal (p : Nat.Primes) :
    Measurable (fun x : OrdinaryV89.PrimeIntegers p × ℕ => divideLocal p x.2 x.1) := by
  apply measurable_from_prod_countable_left
  intro m
  let coe : OrdinaryV89.PrimeIntegers p → ℚ_[p.val] := fun x => x
  have hcoe : Isometry coe := fun _ _ => rfl
  let y : OrdinaryV89.PrimeIntegers p → ℚ_[p.val] := fun x => coe x / (m : ℚ_[p.val])
  have hy : Continuous y := by
    simpa only [y, div_eq_mul_inv] using hcoe.continuous.mul_const ((m : ℚ_[p.val])⁻¹)
  let s := {x | ‖y x‖ ≤ 1}
  have hs : MeasurableSet s := (isClosed_le hy.norm continuous_const).measurableSet
  have hg : Continuous (fun x : s => Padic.lift (y x) x.property) :=
    hcoe.isEmbedding.continuous_iff.mpr (hy.comp continuous_subtype_val)
  exact hg.measurable.dite measurable_const hs

private theorem measurableDivide (d : ProfiniteInt → ℕ) (hd : Measurable d) :
    Measurable (fun z : ProfiniteInt => (fun p => divideLocal p (d z) (z p) : ProfiniteInt)) := by
  refine Measurable.of_eval (X := OrdinaryV89.PrimeIntegers) fun p => ?_
  have hpair : Measurable (fun z : ProfiniteInt => (z p, d z)) :=
    (measurable_pi_apply p).prodMk hd
  let f : OrdinaryV89.PrimeIntegers p × ℕ → OrdinaryV89.PrimeIntegers p :=
    fun x => ResidueSpec.divideLocal p x.2 x.1
  have hf : Measurable f := measurableDivideLocal p
  exact hf.comp (f := fun z : ProfiniteInt => (z p, d z)) hpair

theorem measurableStripPrime : ResidueSpec.measurableStripPrimeStatement := by
  intro p
  unfold ResidueSpec.stripPrime
  exact measurableDivide _ ((measurable_of_countable (fun n : ℕ => p.val ^ n)).comp
    (measurableValuation p))

theorem measurableStripConductor : ResidueSpec.measurableStripConductorStatement := by
  intro χ
  unfold ResidueSpec.stripConductor
  apply measurableDivide
  unfold ResidueSpec.conductorPart
  apply Finset.measurable_prod
  intro p _
  exact (measurable_of_countable (fun n : ℕ => p.val ^ n)).comp
    (measurableValuation (OrdinaryV89.ProfiniteInt.primeIndex p))

theorem measurableLocalCharacter : ResidueSpec.measurableLocalCharacterStatement := by
  intro χ
  let _ : NeZero (χ.level : ℕ) := ⟨χ.level.ne_zero⟩
  let eval : ZMod (χ.level : ℕ) → Circle := fun r =>
    if hr : IsUnit r then
      ⟨χ.character r, (mem_sphere_zero_iff_norm).2
        (by rw [← hr.unit_spec]; exact χ.character.unit_norm_eq_one hr.unit)⟩
    else 1
  exact (((continuous_of_discreteTopology (f := eval)).comp
    (OrdinaryV89.ProfiniteInt.continuous_residue (χ.level : ℕ))).measurable).comp
    (measurableStripConductor χ)

theorem divideLocalOfMul : ResidueSpec.divideLocalOfMulStatement := by
  intro p m hm x
  have hm' : (m : ℚ_[p.val]) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hquot : ((x * (m : OrdinaryV89.PrimeIntegers p) : OrdinaryV89.PrimeIntegers p) :
      ℚ_[p.val]) / (m : ℚ_[p.val]) = (x : ℚ_[p.val]) := by
    rw [PadicInt.coe_mul, PadicInt.coe_natCast, mul_div_cancel_right₀ _ hm']
  have hx : ‖(x : ℚ_[p.val])‖ ≤ 1 := x.property
  apply PadicInt.ext
  unfold ResidueSpec.divideLocal
  dsimp only
  rw [dite_eq_left (show ‖_‖ ≤ 1 by rw [hquot]; exact hx)]
  exact hquot

theorem principalAngleSpec : ResidueSpec.principalAngleSpecStatement := by
  intro w p
  refine ⟨⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩, Subtype.ext ?_⟩
  simpa only [Circle.coe_exp, ResidueSpec.principalAngle, Circle.norm_coe,
    Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I (w p.val : ℂ)

theorem measurableCentredPrimeSum : ResidueSpec.measurableCentredPrimeSumStatement := by
  intro a N
  apply Finset.measurable_sum
  intro p _
  exact measurable_const.mul
    (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (measurableValuation p)).sub measurable_const)

theorem measurableCentredSeries : ResidueSpec.measurableCentredSeriesStatement := by
  intro a
  unfold ResidueSpec.centredSeries
  split
  · rename_i h
    exact h.choose_spec.1
  · exact measurable_const

theorem centredSeriesLimit : ResidueSpec.centredSeriesLimitStatement := by
  intro a h
  unfold ResidueSpec.centredSeries
  rw [dite_eq_left h]
  exact h.choose_spec.2

theorem measurableLocalFactorPath : ResidueSpec.measurableLocalFactorPathStatement := by
  intro χ w
  apply Measurable.of_eval
  intro h
  exact ((measurableLocalCharacter χ).mul
    (Circle.exp.continuous.measurable.comp (measurableCentredSeries (principalAngle w)))).comp
    (continuous_id.add continuous_const).measurable

end
end ComplexShiftLimits
