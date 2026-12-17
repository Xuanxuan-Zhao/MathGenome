import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CharacterPhase
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CharacterData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Residues
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ArithmeticShiftLaws

noncomputable section

abbrev CharacterExponent := @CharacterDataSpec.CharacterExponent
abbrev characterMonomial := @CharacterDataSpec.characterMonomial
abbrev ComparisonSucceeds := @CharacterDataSpec.ComparisonSucceeds
abbrev StabilizedComparisonTests := @CharacterDataSpec.StabilizedComparisonTests
abbrev admissibleExponents := @CharacterDataSpec.admissibleExponents
abbrev CharacterComparison := @CharacterDataSpec.CharacterComparison
abbrev comparisonPhase := @CharacterDataSpec.comparisonPhase
abbrev comparisonQuotient := @CharacterDataSpec.comparisonQuotient
abbrev IsCharacterComparisonAlong := @CharacterDataSpec.IsCharacterComparisonAlong
abbrev zeroCharacterComparison := @CharacterDataSpec.zeroCharacterComparison
abbrev IsCharacterComparisonFamily := @CharacterDataSpec.IsCharacterComparisonFamily
abbrev characterPrimeAngle := @CharacterDataSpec.characterPrimeAngle
abbrev residualPhase := @CharacterDataSpec.residualPhase
abbrev characterCentreRotation := @CharacterDataSpec.characterCentreRotation
abbrev HasCharacterCentreLimit := @CharacterDataSpec.HasCharacterCentreLimit
abbrev residualMean := @CharacterDataSpec.residualMean
abbrev HasResidualMeanLimit := @CharacterDataSpec.HasResidualMeanLimit
abbrev stripModulus := @CharacterDataSpec.stripModulus
abbrev profiniteCharacter := @CharacterDataSpec.profiniteCharacter
abbrev characterCentredSeries := @CharacterDataSpec.characterCentredSeries
abbrev structuredCharacterValue := @CharacterDataSpec.structuredCharacterValue
abbrev structuredCharacterPath := @CharacterDataSpec.structuredCharacterPath

@[simp] theorem characterMonomial_eval : CharacterDataSpec.characterMonomial_evalStatement := by
  intro I f a n
  let eval : CompletePhase →* Circle :=
    ⟨⟨fun v => v n, ShiftLimits.Phase.one_eval n⟩, fun v w => ShiftLimits.Phase.mul_eval v w n⟩
  change eval (∏ i ∈ a.support, f i ^ a i) = ∏ i ∈ a.support, f i n ^ a i
  simp only [map_prod, map_zpow]
  rfl

@[simp] theorem characterMonomial_zero : CharacterDataSpec.characterMonomial_zeroStatement := by
  intro I G _ f
  exact Finsupp.prod_zero_index

theorem characterMonomial_add : CharacterDataSpec.characterMonomial_addStatement := by
  intro I G _ f a b
  exact Finsupp.prod_add_index' (fun i => zpow_zero (f i)) (fun i => zpow_add (f i))

theorem characterPrimeAngle_spec : CharacterDataSpec.characterPrimeAngle_specStatement :=
  ComplexShiftLimits.principalAngleSpec

theorem characterComparison_factorization :
    CharacterDataSpec.characterComparison_factorizationStatement := by
  intro d f j
  change f j = comparisonPhase d j * d.limitPhase * ((f j / comparisonPhase d j) / d.limitPhase)
  rw [mul_mul_div_cancel, mul_div_cancel]

theorem profiniteCharacter_eq_localCharacter (χ : LocalUniformity.ModelCharacter)
    (z : ResidueSpecs.profiniteIntValue) :
    profiniteCharacter χ.level χ.character z = ComplexShiftLimits.ResidueSpec.localCharacter χ z :=
  rfl

private theorem comparisonPhase_zero (j : ℕ) : comparisonPhase zeroCharacterComparison j = 1 := by
  change characterStar (1 : DirichletCharacter ℂ 1) * twist 0 = 1
  rw [characterStar_modulus_one, one_mul]
  apply ShiftLimits.Phase.ext
  intro n
  change Circle.exp (0 * Real.log (n : ℝ)) = (1 : Circle)
  simp

private theorem profiniteCharacter_of_subsingleton (q : ℕ+) [Subsingleton (ZMod (q : ℕ))]
    (χ : DirichletCharacter ℂ (q : ℕ)) (z : ResidueSpecs.profiniteIntValue) :
    profiniteCharacter q χ z = 1 := by
  let r := ResidueSpecs.residueValue (q : ℕ) (CharacterDataSpec.stripModulus q z)
  have hr : r = 1 := Subsingleton.elim _ _
  unfold profiniteCharacter CharacterDataSpec.profiniteCharacter
  have hu : IsUnit r := hr.symm ▸ isUnit_one
  change (if h : IsUnit r then _ else _) = 1
  erw [dite_eq_left hu]
  apply Subtype.ext
  exact (congrArg (fun u : ZMod (q : ℕ) => χ u) hr).trans (map_one χ)

theorem zeroCharacterComparison_spec : CharacterDataSpec.zeroCharacterComparison_specStatement := by
  intro N
  have hquot (j : ℕ) : comparisonQuotient zeroCharacterComparison (fun _ => 1) j = 1 := by
    change 1 / comparisonPhase zeroCharacterComparison j = 1
    rw [comparisonPhase_zero, div_one]
  have hres (j : ℕ) : residualPhase zeroCharacterComparison (fun _ => 1) j = 1 := by
    change comparisonQuotient zeroCharacterComparison (fun _ => 1) j / 1 = 1
    rw [hquot, div_one]
  refine ⟨⟨⟨1, le_rfl, le_rfl, Eventually.of_forall ?_⟩, ?_⟩,
    fun j => ⟨comparisonPhase_zero j, hquot j, hres j⟩, ?_, ?_, ?_⟩
  · intro j
    rw [show CharacterDataSpec.comparisonPhase CharacterDataSpec.zeroCharacterComparison j = 1
      from comparisonPhase_zero j]
    constructor
    · simp only [CharacterDataSpec.zeroCharacterComparison, abs_zero, Nat.cast_one, one_mul, pow_one]
      positivity
    · simp [CharacterPhaseSpec.primeDistance]
  · intro p
    change Tendsto (fun j => comparisonQuotient zeroCharacterComparison (fun _ => 1) j p.val)
      atTop (𝓝 ((1 : CompletePhase) p.val))
    simpa only [hquot, ShiftLimits.Phase.one_eval] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : Circle)) atTop (𝓝 1))
  · have hrot (j : ℕ) : characterCentreRotation (1 : CompletePhase) (N j) = 1 := by
      simp [ComplexShiftLimits.ResidueSpec.centreRotation,
        ComplexShiftLimits.ResidueSpec.principalAngle]
    change Tendsto (fun j => characterCentreRotation 1 (N j)) atTop (𝓝 1)
    simpa only [hrot] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : Circle)) atTop (𝓝 1))
  · have hm (j : ℕ) : residualMean (N j) zeroCharacterComparison (fun _ => 1) j = 1 := by
      unfold residualMean CharacterDataSpec.residualMean CoreSpec.prefixAverage
      simp [hres, show ((N j : ℕ) : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (N j).ne_zero]
    simpa only [CharacterDataSpec.HasResidualMeanLimit, hm] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1))
  · intro z
    change 1 * profiniteCharacter 1 (1 : DirichletCharacter ℂ ((1 : ℕ+) : ℕ)) z * 1 *
      Circle.exp (characterCentredSeries 1 z) = 1
    have : Subsingleton (ZMod ((1 : ℕ+) : ℕ)) := inferInstanceAs (Subsingleton (ZMod 1))
    erw [profiniteCharacter_of_subsingleton]
    simp [characterCentredSeries, CharacterDataSpec.characterCentredSeries]

open private measurableDivide from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Residues

private theorem measurableStripModulus (q : ℕ+) : Measurable (stripModulus q) := by
  unfold stripModulus CharacterDataSpec.stripModulus
  apply measurableDivide
  apply Finset.measurable_prod
  intro p _
  exact (measurable_of_countable (fun n : ℕ => p.val ^ n)).comp
    (ComplexShiftLimits.measurableValuation (OrdinaryV89.ProfiniteInt.primeIndex p))

theorem measurableProfiniteCharacter (q : ℕ+) (χ : DirichletCharacter ℂ (q : ℕ)) :
    Measurable (profiniteCharacter q χ) := by
  let eval : ZMod (q : ℕ) → Circle := fun r =>
    if hr : IsUnit r then
      ⟨χ r, (mem_sphere_zero_iff_norm).2
        (by rw [← hr.unit_spec]; exact χ.unit_norm_eq_one hr.unit)⟩
    else 1
  exact (measurable_of_countable eval).comp
    ((OrdinaryV89.ProfiniteInt.continuous_residue (q : ℕ)).measurable.comp (measurableStripModulus q))

/-- The pointwise normalization at the trivial phase leaves the Haar version unchanged. -/
theorem characterCentredSeries_ae_eq (w : CompletePhase) :
    characterCentredSeries w =ᵐ[ResidueSpecs.haarValue]
      ComplexShiftLimits.ResidueSpec.centredSeries (characterPrimeAngle w) := by
  classical
  by_cases hw : w = 1
  · subst w
    have hzero : TendstoInMeasure ResidueSpecs.haarValue
        (ComplexShiftLimits.ResidueSpec.centredPrimeSum (characterPrimeAngle 1)) atTop
        (fun _ => 0) := by
      intro ε hε
      simp [characterPrimeAngle, ComplexShiftLimits.ResidueSpec.centredPrimeSum,
        ComplexShiftLimits.ResidueSpec.principalAngle, not_le.mpr hε]
    have hseries := ComplexShiftLimits.centredSeriesLimit (characterPrimeAngle 1)
      ⟨fun _ => 0, measurable_const, hzero⟩
    simpa [characterCentredSeries, CharacterDataSpec.characterCentredSeries] using
      tendstoInMeasure_ae_unique hzero hseries
  · simp [characterCentredSeries, CharacterDataSpec.characterCentredSeries, hw]

theorem measurableStructuredCharacterValue :
    CharacterDataSpec.measurableStructuredCharacterValueStatement := by
  intro d c
  have hseries : Measurable (characterCentredSeries d.limitPhase) := by
    unfold characterCentredSeries CharacterDataSpec.characterCentredSeries
    split
    · exact measurable_const
    · exact ComplexShiftLimits.measurableCentredSeries _
  exact ((measurable_const.mul ((measurableProfiniteCharacter d.modulus d.character).comp
    measurable_fst)).mul measurable_snd).mul
      (Circle.exp.continuous.measurable.comp (hseries.comp measurable_fst))

end

end ArithmeticShiftLaws
