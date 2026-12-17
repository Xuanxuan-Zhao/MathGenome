import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PowerCorrection
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Radial
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PhaseModel
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension

open MeasureTheory

namespace ComplexShiftLimits

noncomputable section

abbrev PrimePowerTable := PowerCorrectionSpec.PrimePowerTable
abbrev badPrimes := PowerCorrectionSpec.badPrimes
abbrev canonicalLogWeight := PowerCorrectionSpec.canonicalLogWeight
abbrev canonicalPrimePhase := PowerCorrectionSpec.canonicalPrimePhase
abbrev canonicalPhase := PowerCorrectionSpec.canonicalPhase
abbrev radialPhasePower := PowerCorrectionSpec.radialPhasePower
abbrev canonicalCorrection := PowerCorrectionSpec.canonicalCorrection
abbrev extendPrimePowers := PowerCorrectionSpec.extendPrimePowers
abbrev IsPowerCorrection := PowerCorrectionSpec.IsPowerCorrection
abbrev residueCorrection := PowerCorrectionSpec.residueCorrection
abbrev correctionLocalDensity := PowerCorrectionSpec.correctionLocalDensity
abbrev correctionDensity := PowerCorrectionSpec.correctionDensity
abbrev PowerCorrectionModelData := PowerCorrectionSpec.PowerCorrectionModelData
abbrev allPrimeLogWeights := PowerCorrectionSpec.allPrimeLogWeights
abbrev correctionCentre := PowerCorrectionSpec.correctionCentre
abbrev IsAdmissiblePowerCorrectionModel := PowerCorrectionSpec.IsAdmissiblePowerCorrectionModel
abbrev correctionMultiplier := PowerCorrectionSpec.correctionMultiplier
abbrev powerCorrectionWord := PowerCorrectionSpec.powerCorrectionWord
abbrev powerCorrectionMarkedLaw := PowerCorrectionSpec.powerCorrectionMarkedLaw
abbrev powerCorrectionLaw := PowerCorrectionSpec.powerCorrectionLaw

theorem canonicalLogWeightBad : PowerCorrectionSpec.canonicalLogWeightBadStatement := by
  intro f p hp
  simp [PowerCorrectionSpec.canonicalLogWeight, hp]

theorem canonicalPhasePrime : PowerCorrectionSpec.canonicalPhasePrimeStatement := by
  classical
  intro f p
  unfold PowerCorrectionSpec.canonicalPhase
  rw [ShiftLimits.Phase.ofPrimeValues_apply_prime _ _ p.property, dite_eq_left p.property.pos]
  by_cases h : f ⟨p.val, p.property.pos⟩ = 0 <;>
    simp [PowerCorrectionSpec.canonicalPrimePhase, h]

private theorem radialPhasePower_ne_zero (a : Nat.Primes → ℝ) (g : Phase) (p : Nat.Primes)
    (ν : ℕ) : radialPhasePower a g p ν ≠ 0 := by
  change (Real.exp ((ν : ℝ) * a p) : ℂ) * (g p.val : ℂ)^ν ≠ 0
  exact mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (pow_ne_zero _ (Circle.coe_ne_zero _))

theorem canonicalCorrectionConditions :
    PowerCorrectionSpec.canonicalCorrectionConditionsStatement := by
  classical
  intro f hf
  constructor
  · intro p
    change f ((⟨p.val, p.property.pos⟩ : Positive) ^ (0 : ℕ)) /
      radialPhasePower (canonicalLogWeight f) (canonicalPhase f) p 0 = 1
    simp only [PowerCorrectionSpec.radialPhasePower, pow_zero, Nat.cast_zero, zero_mul,
      Real.exp_zero, Complex.ofReal_one, mul_one, div_one]
    exact hf
  · intro p
    let q : Positive := ⟨p.val, p.property.pos⟩
    change f (q ^ (1 : ℕ)) / radialPhasePower (canonicalLogWeight f) (canonicalPhase f) p 1 =
      if f q = 0 then 0 else 1
    rw [pow_one]
    by_cases h : f q = 0
    · simp [h]
    · have hp : p ∉ badPrimes f := h
      have hnorm : (‖f q‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      change f q / ((Real.exp ((1 : ℕ) * canonicalLogWeight f p) : ℂ) *
        (canonicalPhase f p.val : ℂ)^ (1 : ℕ)) = _
      rw [Nat.cast_one, one_mul, pow_one, canonicalPhasePrime]
      change f q / ((Real.exp (canonicalLogWeight f p) : ℂ) *
        (if f q = 0 then 1 else f q / (‖f q‖ : ℂ))) = _
      rw [ite_eq_right h, ite_eq_right h]
      rw [show canonicalLogWeight f p = Real.log ‖f q‖ by
        exact ite_eq_right hp]
      rw [Real.exp_log (norm_pos_iff.mpr h), mul_comm _ (f q / _),
        div_mul_cancel₀ _ hnorm, div_self h]

theorem extendPrimePowersOne : PowerCorrectionSpec.extendPrimePowersOneStatement := by
  intro J
  simp [PowerCorrectionSpec.extendPrimePowers]

theorem extendPrimePowersMultiplicative :
    PowerCorrectionSpec.extendPrimePowersMultiplicativeStatement := by
  intro J m n hmn
  simp only [PowerCorrectionSpec.extendPrimePowers, PNat.mul_coe,
    Nat.factorization_mul_of_coprime hmn]
  exact Finsupp.prod_add_index_of_disjoint hmn.disjoint_primeFactors _

theorem extendPrimePowersAt : PowerCorrectionSpec.extendPrimePowersAtStatement := by
  intro J p ν hzero
  change (p.val ^ ν).factorization.prod (fun q k =>
    if hq : q.Prime then J ⟨q, hq⟩ k else 1) = J p ν
  rw [p.property.factorization_pow, Finsupp.prod_single_index]
  · exact dite_eq_left p.property
  · rw [dite_eq_left p.property]
    exact hzero

theorem primePowerReconstruction : PowerCorrectionSpec.primePowerReconstructionStatement := by
  intro f hf hmul
  let F : ℕ → ℂ := fun n => if hn : 0 < n then f ⟨n, hn⟩ else 0
  have hF (n : Positive) : F n.val = f n := dite_eq_left n.pos
  have hmulF (m n : ℕ) (hmn : m.Coprime n) : F (m * n) = F m * F n := by
    obtain rfl | hm := m.eq_zero_or_pos
    · simp [F]
    obtain rfl | hn := n.eq_zero_or_pos
    · simp [F]
    let x : Positive := ⟨m, hm⟩
    let y : Positive := ⟨n, hn⟩
    calc
      F (m * n) = f (x * y) := hF (x * y)
      _ = f x * f y := hmul x y hmn
      _ = F m * F n := congrArg₂ (· * ·) (hF x).symm (hF y).symm
  funext n
  rw [← hF n, Nat.multiplicative_factorization F hmulF ((hF 1).trans hf) n.ne_zero]
  unfold PowerCorrectionSpec.extendPrimePowers
  apply Finsupp.prod_congr
  intro p hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  rw [dite_eq_left hprime]
  let k := n.val.factorization p
  let q : Positive := ⟨p, hprime.pos⟩
  let b := radialPhasePower (canonicalLogWeight f) (canonicalPhase f) ⟨p, hprime⟩ k
  change F (p ^ k) = f (q ^ k) / b * b
  have hb : b ≠ 0 := radialPhasePower_ne_zero _ _ _ _
  rw [div_mul_cancel₀ _ hb]
  exact hF (q ^ k)

theorem measurableResidueCorrection :
    PowerCorrectionSpec.measurableResidueCorrectionStatement := by
  intro J
  unfold PowerCorrectionSpec.residueCorrection
  apply Measurable.tprod
  intro p
  exact (measurable_of_countable (J p)).comp (measurableValuation p)

theorem measurablePowerCorrectionSample :
    PowerCorrectionSpec.measurablePowerCorrectionSampleStatement := by
  intro d
  refine measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk ?_)
  apply Measurable.of_eval
  intro h
  have hz : Measurable (translate h) :=
    (continuous_id.add continuous_const).measurable
  have hmult : Measurable (correctionMultiplier d.logWeight d.correction d.drift) :=
    ((measurableResidueCorrection d.correction).mul_const _).mul
      (Complex.continuous_ofReal.measurable.comp (measurableUnmaskedRadius ∅ _))
  have hy : Measurable (fun x : PhaseModelSpec.MarkedPhaseSample => ((x.2.2 h : Circle) : ℂ)) :=
    continuous_subtype_val.measurable.comp
      ((measurable_pi_apply h).comp (measurable_snd.comp measurable_snd))
  exact (hmult.comp (hz.comp measurable_fst)).mul hy

end
end ComplexShiftLimits
