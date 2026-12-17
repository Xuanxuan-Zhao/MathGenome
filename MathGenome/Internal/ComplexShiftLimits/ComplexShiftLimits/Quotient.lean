import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Quotient
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteTestNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteTestSufficiency
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LeadingErgodic
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteInvariant
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopMoments
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped MeasureTheory ProbabilityTheory

namespace ComplexShiftLimits.Quotient

open QuotientSpec ShiftSpec ResidueSpec RadialSpec PhaseModelSpec ComplexModelSpec
open ComplexAsMaskSpec AbstractMaskSpec CosetTestSpec TopLawSpec FiniteTestNecessitySpec
open LiveKernelSpec (Branch)
open TopCoordinatesSpec (IsPhasePolynomial)
open ErgodicComponents.Specs (GeneratesInvariant)
open ShiftLimits.ProcessSpec (circleHaar)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

noncomputable section

abbrev TopPowerAgreement := QuotientSpec.TopPowerAgreement
abbrev PhaseAgreement := QuotientSpec.PhaseAgreement
abbrev ModelsAgree := QuotientSpec.ModelsAgree
abbrev TopParametersAgree := QuotientSpec.TopParametersAgree

open private complexBranch fixed_source_noise move_noise
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteTestNecessity
open private rotate_mul rotate_one from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveKernel
open private circleSubgroup_eq_roots from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteTestSufficiency

private theorem selfRoots (B : Set Nat.Primes) (k : ℕ) (χ : ModelCharacter) (w : Phase) :
    CosetTestSpec.comparisonPhases B k χ χ w w = {z : Circle | z ^ ambiguityOrder B k χ w = 1} := by
  obtain ⟨H, hH, hf⟩ := comparisonSelfSubgroup B k χ w
  simpa only [CosetTestSpec.ambiguityOrder, hH] using circleSubgroup_eq_roots H hf

theorem anyRepresentative : anyRepresentativeStatement := by
  intro B χ₁ χ₂ w₁ w₂ s₁ s₂ hp
  constructor
  · rintro ⟨ξ, hξ, he⟩
    refine ⟨⟨ξ, hξ⟩, fun ζ hζ => ?_⟩
    rw [(comparisonCoset B s₁.degree χ₁ χ₂ w₁ w₂ hp ξ hξ).2,
      selfRoots B s₁.degree χ₁ w₁] at hζ
    obtain ⟨e, he₀, rfl⟩ := hζ
    change e ^ ambiguityOrder B s₁.degree χ₁ w₁ = 1 at he₀
    simpa only [mul_pow, he₀, mul_one] using he
  · rintro ⟨⟨ξ, hξ⟩, he⟩
    exact ⟨ξ, hξ, he ξ hξ⟩

private theorem zero_ne_nonzero (B : Set Nat.Primes) (a : RadialLogWeights B)
    (ℓ : ℝ) (p : PhaseModelData) (hp : IsAdmissibleComplexModel (.nonzero B a ℓ p)) :
    ComplexModelSpec.complexModelLaw .zero ≠ ComplexModelSpec.complexModelLaw (.nonzero B a ℓ p) := by
  intro h
  have hmass := complexModelLiveDensity B a ℓ p hp 0
  rw [← h] at hmass
  have hzero : (ComplexModelSpec.complexModelLaw .zero : Measure (Path ℂ)).real {x | x 0 ≠ 0} = 0 := by
    change (Measure.dirac (0 : Path ℂ)).real {x | x 0 ≠ 0} = 0
    have hm : MeasurableSet {x : Path ℂ | x 0 ≠ 0} :=
      (measurable_pi_apply 0 (measurableSet_singleton 0)).compl
    rw [Measure.real, Measure.dirac_apply' _ hm]
    simp
  rw [hzero] at hmass
  exact (RadialSeries.liveDensity B hp.1.1).2.ne' hmass.symm

private theorem haar_data (p : PhaseModelData) (h : sourceData p = none) : p = .haar := by
  cases p <;> cases h
  rfl

private theorem alignedForComparison
    (p₁ p₂ : PhaseModelData) {χ₁ χ₂ : ModelCharacter} {w₁ w₂ : Phase} {s₁ s₂ : PhaseModel}
    {ν₁ ν₂ : ProbabilityMeasure Circle}
    (hd₁ : sourceData p₁ = some (χ₁, w₁, s₁, ν₁))
    (hd₂ : sourceData p₂ = some (χ₂, w₂, s₂, ν₂))
    (M₁ M₂ : ResidueMask) (r : Positive) (ρ₁ ρ₂ : MaskNoise)
    (hν₁ : ρ₁.val = ν₁) (hν₂ : ρ₂.val = ν₂) (v : Circle)
    (hv : ν₂ = NoiseSpec.rotateLaw v ν₁) :
    ∃ ρ : MaskNoise,
      AbstractMaskSpec.maskLaw M₁ r ρ s₁.degree (complexTopLaw s₁) =
        AbstractMaskSpec.maskLaw M₁ r ρ₁ s₁.degree (complexTopLaw s₁) ∧
      AbstractMaskSpec.maskLaw M₂ r ρ s₂.degree (complexTopLaw s₂) =
        AbstractMaskSpec.maskLaw M₂ r ρ₂ s₂.degree (complexTopLaw s₂) := by
  have hv' : ρ₂.val = NoiseSpec.rotateLaw v ρ₁.val := by rwa [hν₁, hν₂]
  cases s₁ with
  | fixed t η =>
    refine ⟨ρ₁, rfl, ?_⟩
    cases s₂ with
    | fixed t' η' =>
      rw [show ρ₁ = ρ₂ from Subtype.ext
        ((hν₁.trans (fixed_source_noise p₁ hd₁)).trans
          (hν₂.trans (fixed_source_noise p₂ hd₂)).symm)]
    | moving d β =>
      have hi : ρ₁.val = NoiseSpec.rotateLaw v⁻¹ ρ₂.val := by
        rw [hv']
        exact ((rotate_mul v⁻¹ v ρ₁.val).trans
          (by rw [inv_mul_cancel]; exact rotate_one ρ₁.val)).symm
      exact move_noise M₂ r ρ₂ ρ₁ d β v⁻¹ hi
  | moving d β =>
    exact ⟨ρ₂, move_noise M₁ r ρ₁ ρ₂ d β v hv', rfl⟩

private theorem nonzeroEquality (B₁ B₂ : Set Nat.Primes) (a₁ : RadialLogWeights B₁)
    (a₂ : RadialLogWeights B₂) (ℓ₁ ℓ₂ : ℝ) (p₁ p₂ : PhaseModelData)
    (h₁ : IsAdmissibleComplexModel (.nonzero B₁ a₁ ℓ₁ p₁))
    (h₂ : IsAdmissibleComplexModel (.nonzero B₂ a₂ ℓ₂ p₂)) :
    ComplexModelSpec.complexModelLaw (.nonzero B₁ a₁ ℓ₁ p₁) = ComplexModelSpec.complexModelLaw (.nonzero B₂ a₂ ℓ₂ p₂) ↔
      ModelsAgree (.nonzero B₁ a₁ ℓ₁ p₁) (.nonzero B₂ a₂ ℓ₂ p₂) := by
  constructor
  · intro he
    obtain ⟨hrad, hr, h⟩ := FiniteTestNecessity.observed B₁ B₂ a₁ a₂ ℓ₁ ℓ₂ p₁ p₂ h₁ h₂ he
    refine ⟨hrad, hr, ?_⟩
    cases hd₁ : sourceData p₁ with
    | none =>
      have hp₁ := haar_data p₁ hd₁
      have hp₂ : p₂ = .haar := by
        rw [hp₁] at hr
        cases p₂ <;> first | rfl | exact (PNat.ne_zero _ hr.symm).elim
      rw [hp₂]
      trivial
    | some v₁ =>
      cases hd₂ : sourceData p₂ with
      | none =>
        rw [haar_data p₂ hd₂] at hr
        cases p₁ with
        | haar => simp [sourceData] at hd₁
        | fixed r => exact (r.ne_zero hr).elim
        | moving r => exact (r.ne_zero hr).elim
      | some v₂ =>
        obtain ⟨χ₁, w₁, s₁, ν₁⟩ := v₁
        obtain ⟨χ₂, w₂, s₂, ν₂⟩ := v₂
        obtain ⟨hv, _, hk, hp, ⟨ξ, hξ⟩, hpower⟩ := h _ _ _ _ _ _ _ _ hd₁ hd₂
        exact ⟨hv, hk, hp, ξ, hξ, hpower ξ hξ⟩
  · rintro ⟨⟨hB, ha, hℓ⟩, hr, hphase⟩
    subst B₂
    dsimp only at ha
    subst a₂
    subst ℓ₂
    cases hd₁ : sourceData p₁ with
    | none =>
      obtain rfl := haar_data p₁ hd₁
      have hhaar : p₂ = .haar := by
        cases p₂ <;> first | rfl | exact (PNat.ne_zero _ hr.symm).elim
      subst p₂
      rfl
    | some v₁ =>
      cases hd₂ : sourceData p₂ with
      | none =>
        rw [haar_data p₂ hd₂] at hr
        cases p₁ with
        | haar => simp [sourceData] at hd₁
        | fixed r => exact (r.ne_zero hr).elim
        | moving r => exact (r.ne_zero hr).elim
      | some v₂ =>
        obtain ⟨χ₁, w₁, s₁, ν₁⟩ := v₁
        obtain ⟨χ₂, w₂, s₂, ν₂⟩ := v₂
        rw [hd₁, hd₂] at hphase
        obtain ⟨⟨v, hv⟩, hk, hp, ξ, hξ, he⟩ := hphase
        obtain ⟨C₁, M₁, D₁, hobs₁, hr₁, hM₁, hdata₁⟩ := complexBranch B₁ a₁ ℓ₁ p₁ h₁
        obtain ⟨C₂, M₂, D₂, hobs₂, hr₂, hM₂, hdata₂⟩ := complexBranch B₁ a₁ ℓ₁ p₂ h₂
        obtain ⟨r₁, ρ₁, rfl, rfl, hν₁, hw₁, hn₁⟩ := hdata₁ _ _ _ _ hd₁
        obtain ⟨r₂, ρ₂, rfl, rfl, hν₂, hw₂, hn₂⟩ := hdata₂ _ _ _ _ hd₂
        have hr' : r₁ = r₂ := Subtype.ext (hr₁.trans (hr.trans hr₂.symm))
        subst r₂
        obtain ⟨ρ, hρ₁, hρ₂⟩ := alignedForComparison p₁ p₂ hd₁ hd₂ M₁ M₂ r₁ ρ₁ ρ₂ hν₁ hν₂ v hv
        change AbstractMaskSpec.maskLaw M₁ r₁ ρ₁ s₁.degree (complexTopLaw s₁) =
          ComplexModelSpec.complexModelLaw (.nonzero B₁ a₁ ℓ₁ p₁) at hobs₁
        change AbstractMaskSpec.maskLaw M₂ r₁ ρ₂ s₂.degree (complexTopLaw s₂) =
          ComplexModelSpec.complexModelLaw (.nonzero B₁ a₁ ℓ₁ p₂) at hobs₂
        rw [← hobs₁, ← hobs₂, ← hρ₁, ← hρ₂, ← hk]
        exact comparisonMixture B₁ a₁ ℓ₁ r₁ ρ s₁.degree χ₁ χ₂ w₁ w₂ M₁ M₂ h₁.1 hw₁ hw₂
          (fun p hp => ⟨hn₁ p hp, hn₂ p hp⟩) hp hM₁ hM₂ _ _ ξ hξ he

theorem equalityOfLaws : equalityOfLawsStatement := by
  intro c₁ c₂ h₁ h₂
  cases c₁ with
  | zero =>
    cases c₂ with
    | zero => exact iff_of_true rfl trivial
    | nonzero B a ℓ p => exact iff_of_false (zero_ne_nonzero B a ℓ p h₂) id
  | nonzero B a ℓ p =>
    cases c₂ with
    | zero => exact iff_of_false (Ne.symm (zero_ne_nonzero B a ℓ p h₁)) id
    | nonzero B' a' ℓ' p' => exact nonzeroEquality B B' a a' ℓ ℓ' p p' h₁ h₂

theorem trivialInvariant : trivialInvariantStatement := by
  refine ⟨LeadingErgodic.zeroErgodic, ?_⟩
  intro B a ℓ h
  obtain ⟨M, _, hM⟩ := complexModelUsesMask B a ℓ .haar h
  rw [hM]
  exact (LeadingErgodic.haarErgodic M).2

open private top_law_moving_zero top_law_moving_nonzero from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteTestNecessity
open private measurable_fixedTop from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TopMoments

private theorem fixed_source_top (t : ℝ) (η : Circle) :
    complexTopLaw (.fixed t η) = fixedTopLaw η t := by
  apply ProbabilityMeasure.toMeasure_injective
  change (((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod TopLawSpec.haar).map
    (fixedTop η t ∘ Prod.fst)) = _
  rw [← Measure.map_map (measurable_fixedTop η t) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul]
  rfl

private theorem rotated_fixed_power (t : ℝ) (η ξ : Circle) (m : ℕ) :
    (complexTopLaw (.fixed t η)).map (fun z => ξ ^ m * z ^ m) =
      fixedTopPowerLaw (ξ * η) t m := by
  rw [fixed_source_top]
  apply ProbabilityMeasure.toMeasure_injective
  change ((TopMomentsSpec.uniformUnit : Measure ℝ).map (fixedTop η t)).map
      (fun z => ξ ^ m * z ^ m) =
    ((TopMomentsSpec.uniformUnit : Measure ℝ).map (fixedTop (ξ * η) t)).map (fun z => z ^ m)
  have hξ : Measurable (fun z : Circle => ξ ^ m * z ^ m) :=
    measurable_const.mul (measurable_id.pow_const m)
  have hm : Measurable (fun z : Circle => z ^ m) := measurable_id.pow_const m
  rw [Measure.map_map hξ (measurable_fixedTop η t),
    Measure.map_map hm (measurable_fixedTop (ξ * η) t)]
  congr 1
  funext u
  simp [fixedTop, TopMomentsSpec.fixedTop, mul_assoc, mul_pow]

private theorem haar_power (m : ℕ) (hm : 0 < m) :
    (circleHaar : Measure Circle).map (fun z => z ^ m) = circleHaar := by
  let : TopLawSpec.haar.IsHaarMeasure := by
    change OrdinaryV89.AffineRecords.circleLaw.IsHaarMeasure
    unfold OrdinaryV89.AffineRecords.circleLaw
    infer_instance
  have hs : Function.Surjective (powMonoidHom (α := Circle) m) := by
    intro t
    exact ⟨ShiftLimits.LiftingSpec.rootSection ⟨m, hm⟩ t, ShiftLimits.rootSection_pow ⟨m, hm⟩ t⟩
  exact ((powMonoidHom (α := Circle) m).measurePreserving
    (μ := TopLawSpec.haar) (ν := TopLawSpec.haar) (continuous_id.pow m) hs rfl).map_eq

private theorem circleHaar_eq_wrappedHaar :
    (circleHaar : Measure Circle) = WrappedTopSpec.haar := by
  let : TopLawSpec.haar.IsHaarMeasure := by
    change OrdinaryV89.AffineRecords.circleLaw.IsHaarMeasure
    unfold OrdinaryV89.AffineRecords.circleLaw
    infer_instance
  exact ((Measure.haarMeasure_eq_iff ⊤ TopLawSpec.haar).mpr (by
    change TopLawSpec.haar Set.univ = 1
    exact measure_univ)).symm

private theorem rotated_power (τ : ProbabilityMeasure Circle) (ξ : Circle) (m : ℕ) :
    (τ : Measure Circle).map (fun z => ξ ^ m * z ^ m) =
      ((τ : Measure Circle).map (fun z => z ^ m)).map (fun z => ξ ^ m * z) := by
  have hξ : Measurable (fun z : Circle => ξ ^ m * z) := measurable_const.mul measurable_id
  have hm : Measurable (fun z : Circle => z ^ m) := measurable_id.pow_const m
  rw [Measure.map_map hξ hm]
  rfl

private theorem moving_zero_power (d : Positive) (ξ : Circle) (m : ℕ) (hm : 0 < m) :
    (complexTopLaw (.moving d 0) : Measure Circle).map (fun z => ξ ^ m * z ^ m) =
      circleHaar := by
  rw [top_law_moving_zero, rotated_power, haar_power m hm]
  let : TopLawSpec.haar.IsHaarMeasure := by
    change OrdinaryV89.AffineRecords.circleLaw.IsHaarMeasure
    unfold OrdinaryV89.AffineRecords.circleLaw
    infer_instance
  exact map_mul_left_eq_self _ _

private def leadingAngle (d : Positive) (β : ℝ) : ℝ :=
  (-1 : ℝ) ^ (d.val - 1) * ((d.val - 1).factorial : ℝ) * β

private theorem leadingAngle_ne_zero (d : Positive) {β : ℝ} (hβ : β ≠ 0) :
    leadingAngle d β ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) hβ

private theorem moving_nonzero_power (d : Positive) (β : ℝ) (hβ : β ≠ 0)
    (m : ℕ) (hm : 0 < m) :
    (complexTopLaw (.moving d β) : Measure Circle).map (fun z => z ^ m) =
      WrappedDensitySpec.wrappedLaw d.val ((m : ℝ) * leadingAngle d β) := by
  rw [top_law_moving_nonzero d β hβ]
  exact wrappedTopPower d.val _ m d.pos (leadingAngle_ne_zero d hβ) hm

private theorem rotation_eq_haar_iff {μ : Measure Circle} (z : Circle) :
    μ.map (fun t => z * t) = WrappedTopSpec.haar ↔ μ = WrappedTopSpec.haar := by
  constructor
  · intro h
    have he := congrArg (fun ν : Measure Circle => ν.map (fun t => z⁻¹ * t)) h
    have hz : Measurable (fun t : Circle => z * t) := measurable_const.mul measurable_id
    have hi : Measurable (fun t : Circle => z⁻¹ * t) := measurable_const.mul measurable_id
    rw [Measure.map_map hi hz, map_mul_left_eq_self] at he
    simpa [Function.comp_def, ← mul_assoc] using he
  · rintro rfl
    exact map_mul_left_eq_self _ _

private theorem moving_degree_zero {d : Positive} {β : ℝ}
    (hk : (PhaseModel.moving d β).degree = 0) : β = 0 := by
  by_contra hβ
  simp [PhaseModel.degree, hβ] at hk

theorem topParameters : topParametersStatement := by
  intro B χ₁ χ₂ w₁ w₂ s₁ s₂ hk hp
  let k := s₁.degree
  let E := CosetTestSpec.comparisonPhases B k χ₁ χ₂ w₁ w₂
  let m := ambiguityOrder B k χ₁ w₁
  have hcoset (ξ : Circle) (hξ : ξ ∈ E) :
      E = (fun z : Circle => ξ * z) '' {z : Circle | z ^ m = 1} := by
    exact (comparisonCoset B k χ₁ χ₂ w₁ w₂ hp ξ hξ).2.trans
      (congrArg (Set.image (fun z : Circle => ξ * z)) (selfRoots B k χ₁ w₁))
  have hsame (ξ ζ : Circle) (hξ : ξ ∈ E) : ζ ∈ E ↔ ζ ^ m = ξ ^ m := by
    rw [hcoset ξ hξ]
    constructor
    · rintro ⟨e, he, rfl⟩
      change e ^ m = 1 at he
      rw [mul_pow, he, mul_one]
    · intro he
      exact ⟨ζ / ξ, by simp [div_pow, he], by simp [mul_comm ξ, div_mul_cancel]⟩
  have hm : 0 < m := by
    obtain ⟨H, hH, hf⟩ := comparisonSelfSubgroup B k χ₁ w₁
    let : Finite H := hf
    change 0 < (CosetTestSpec.comparisonPhases B k χ₁ χ₁ w₁ w₁).ncard
    rw [← hH]
    exact Nat.card_pos
  change (∃ ξ ∈ E, (complexTopLaw s₂).map (fun z => z ^ m) =
    (complexTopLaw s₁).map (fun z => ξ ^ m * z ^ m)) ↔ TopParametersAgree E s₁ s₂
  cases s₁ with
  | fixed t₁ η₁ =>
    cases s₂ with
    | fixed t₂ η₂ =>
      simp only [rotated_fixed_power]
      simp only [QuotientSpec.TopParametersAgree, fixed_source_top]
      change (∃ ξ ∈ E, fixedTopPowerLaw η₂ t₂ m = fixedTopPowerLaw (ξ * η₁) t₁ m) ↔ _
      simp only [fixedTopPowerEqIff _ _ _ _ _ hm, mul_pow]
      constructor
      · rintro ⟨ξ, hξ, ht, he⟩
        exact ⟨ht.symm, (hsame ξ _ hξ).2 (by rw [div_pow, he, mul_div_cancel_right])⟩
      · rintro ⟨rfl, hη⟩
        exact ⟨η₂ / η₁, hη, rfl, by rw [div_pow, div_mul_cancel]⟩
    | moving d β =>
      have hβ := moving_degree_zero hk.symm
      subst β
      refine iff_of_false ?_ id
      rintro ⟨ξ, _, he⟩
      rw [rotated_fixed_power] at he
      have hu := moving_zero_power d (1 : Circle) m hm
      simp only [one_pow, one_mul] at hu
      exact fixedTopPowerNotHaar _ _ _ hm
        (ProbabilityMeasure.toMeasure_injective
          ((congrArg ProbabilityMeasure.toMeasure he).symm.trans hu))
  | moving d₁ β₁ =>
    cases s₂ with
    | fixed t η =>
      have hβ := moving_degree_zero hk
      subst β₁
      refine iff_of_false ?_ id
      rintro ⟨ξ, _, he⟩
      rw [fixed_source_top] at he
      exact fixedTopPowerNotHaar η t m hm
        (ProbabilityMeasure.toMeasure_injective
          ((congrArg ProbabilityMeasure.toMeasure he).trans (moving_zero_power d₁ ξ m hm)))
    | moving d₂ β₂ =>
      by_cases h₁ : β₁ = 0 <;> by_cases h₂ : β₂ = 0
      · subst β₁
        subst β₂
        have hd : d₁ = d₂ := by
          change (if (0 : ℝ) = 0 then d₁.val - 1 else d₁.val) =
            (if (0 : ℝ) = 0 then d₂.val - 1 else d₂.val) at hk
          simp only [ite_true] at hk
          exact Subtype.ext ((Nat.sub_add_cancel d₁.pos).symm.trans
            ((congrArg (· + 1) hk).trans (Nat.sub_add_cancel d₂.pos)))
        constructor
        · rintro ⟨ξ, hξ, _⟩
          exact ⟨hd, rfl, ⟨ξ, hξ⟩, Or.inl rfl⟩
        · rintro ⟨_, _, ⟨ξ, hξ⟩, _⟩
          refine ⟨ξ, hξ, ProbabilityMeasure.toMeasure_injective ?_⟩
          have hu := moving_zero_power d₂ (1 : Circle) m hm
          simpa only [ProbabilityMeasure.toMeasure_map, one_pow, one_mul] using
            hu.trans (moving_zero_power d₁ ξ m hm).symm
      · subst β₁
        refine iff_of_false ?_ (fun h => h₂ h.2.1.symm)
        rintro ⟨ξ, _, he⟩
        have ha := congrArg ProbabilityMeasure.toMeasure he
        rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
          moving_nonzero_power d₂ β₂ h₂ m hm, moving_zero_power d₁ ξ m hm,
          circleHaar_eq_wrappedHaar] at ha
        exact (wrappedTopIdentification d₂.val _ d₂.pos
          (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (leadingAngle_ne_zero d₂ h₂))).2.2.2.1 ha
      · subst β₂
        refine iff_of_false ?_ (fun h => h₁ h.2.1)
        rintro ⟨ξ, _, he⟩
        have ha := congrArg ProbabilityMeasure.toMeasure he
        have hu := moving_zero_power d₂ (1 : Circle) m hm
        simp only [one_pow, one_mul] at hu
        rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map, hu, rotated_power,
          moving_nonzero_power d₁ β₁ h₁ m hm, circleHaar_eq_wrappedHaar] at ha
        exact (wrappedTopIdentification d₁.val _ d₁.pos
          (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (leadingAngle_ne_zero d₁ h₁))).2.2.2.1
          ((rotation_eq_haar_iff _).1 ha.symm)
      · have hd : d₁ = d₂ := by simpa [PhaseModel.degree, h₁, h₂] using hk
        subst d₂
        constructor
        · rintro ⟨ξ, hξ, he⟩
          have ha := congrArg ProbabilityMeasure.toMeasure he
          rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
            moving_nonzero_power d₁ β₂ h₂ m hm, rotated_power,
            moving_nonzero_power d₁ β₁ h₁ m hm] at ha
          have hn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
          obtain ⟨hb, hrot⟩ := (wrappedTopIdentification d₁.val _ d₁.pos
            (mul_ne_zero hn (leadingAngle_ne_zero d₁ h₁))).2.2.2.2 _
              (mul_ne_zero hn (leadingAngle_ne_zero d₁ h₂)) _ ha.symm
          have hβ : β₁ = β₂ := mul_left_cancel₀
            (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
            (mul_left_cancel₀ hn hb)
          exact ⟨rfl, hβ, ⟨ξ, hξ⟩, Or.inr ((hsame ξ 1 hξ).2 (by simpa using hrot.symm))⟩
        · rintro ⟨_, rfl, _, hz⟩
          refine ⟨1, hz.resolve_left h₁, ?_⟩
          simp

open StationaryCoupling.Specs (relativeProduct)
open private relativeProduct_spec from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.StationaryCoupling
open private measurable_observe observe_law branch_stationary measurable_residue
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiveKernel
open private ae_rooted_polynomial from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteTestNecessity

private theorem selfCouplingPreserving {A V : Type*} [MeasurableSpace A] [StandardBorelSpace A]
    [MeasurableSpace V] [StandardBorelSpace V] (μ : Measure A) [IsProbabilityMeasure μ]
    (x : A → V) (R : A → A) (S S' : V → V)
    (κ : Kernel V A) [IsMarkovKernel κ] (hx : Measurable x)
    (hR : MeasurePreserving R μ μ) (hS : MeasurePreserving S (μ.map x) (μ.map x))
    (hS' : Measurable S') (hinv : S' ∘ S =ᵐ[μ.map x] id) (he : x ∘ R =ᵐ[μ] S ∘ x)
    (hd : Disintegrates μ x id κ) :
    MeasurePreserving (Prod.map R R) (relativeProduct (μ.map x) κ κ)
      (relativeProduct (μ.map x) κ κ) := by
  have hκ := StationaryCoupling.equivariance μ x R S S' κ hx.aemeasurable hR hS hS' hinv he hd
  refine ⟨hR.measurable.prodMap hR.measurable, ?_⟩
  change ((κ ×ₖ κ) ∘ₘ μ.map x).map (Prod.map R R) = (κ ×ₖ κ) ∘ₘ μ.map x
  rw [Measure.map_comp _ _ (hR.measurable.prodMap hR.measurable), ← Kernel.map_prod_map _ _
    hR.measurable hR.measurable]
  refine Measure.ext fun s hs => ?_
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.bind_apply hs (Kernel.aemeasurable _)]
  conv_rhs => rw [← hS.map_eq, lintegral_map (Kernel.measurable_coe _ hs) hS.measurable]
  apply lintegral_congr_ae
  filter_upwards [hκ] with b hb
  simp only [Kernel.prod_apply, Kernel.map_apply _ hR.measurable, hb]

/-- Transport the quotient power theorem from the explicit Borel space to
the circle's inherited measurable space. -/
private theorem circlePowerGenerator {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (H : Subgroup Circle) [Finite H] {μ : Measure Ω} {S : X → X}
    {x : Ω → X} {T : Ω → Circle} {g : X → Circle ⧸ H}
    (hg : Measurable g) (heq : QuotientGroup.mk ∘ T =ᵐ[μ] g ∘ x)
    (hgen : GeneratesInvariant (μ.map x) S g) :
    ∃ f : X → Circle, Measurable f ∧
      (fun a => T a ^ Nat.card H) =ᵐ[μ] f ∘ x ∧ GeneratesInvariant (μ.map x) S f := by
  have hspace : (inferInstance : MeasurableSpace Circle) = borel Circle :=
    (inferInstance : BorelSpace Circle).measurable_eq
  have hpower :
      letI : MeasurableSpace Circle := borel Circle
      Measurable g → (QuotientGroup.mk ∘ T) =ᵐ[μ] g ∘ x →
      GeneratesInvariant (μ.map x) S g →
      ∃ f : X → Circle, Measurable f ∧
        (fun a => T a ^ Nat.card H) =ᵐ[μ] f ∘ x ∧ GeneratesInvariant (μ.map x) S f :=
    @FiniteInvariant.circlePowerGenerator Ω X _ _ H _ μ S x T g
  rw [← hspace] at hpower
  exact hpower hg heq hgen

private theorem maskInvariant (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (χ : ModelCharacter) (w : Phase) (s : PhaseModel) (r : Positive) (ρ : MaskNoise)
    (M : ResidueMask) (ha : AdmissibleRadial B a) (hw : AdmissiblePhase w)
    (hn : ∀ p ∈ B, w p.val = 1) (hM : RepresentsRadialMask M B a ℓ (localFactor χ w)) :
    let μ : Measure (Circle × (MaskBackground × Path ℂ)) :=
      maskJointLaw M r ρ s.degree (complexTopLaw s)
    ∃ g : Path ℂ → Circle, Measurable g ∧
      (fun x => x.1 ^ ambiguityOrder B s.degree χ w) =ᵐ[μ] (fun x => g x.2.2) ∧
      GeneratesInvariant (AbstractMaskSpec.maskLaw M r ρ s.degree (complexTopLaw s) : Measure (Path ℂ)) shift g := by
  dsimp only
  let k := s.degree
  let τ := complexTopLaw s
  let C : Branch := .rooted r ρ k τ
  let μ : Measure C.Sample := C.joint M
  let x := C.observe
  let R := C.step
  let T : C.Sample → Circle := Prod.fst
  let K := frozenMaskKernel M r ρ k
  let S : Path ℂ → Path ℂ := shift
  let S' : Path ℂ → Path ℂ := fun y h => y (h - 1)
  have hx : Measurable x := measurable_observe C
  have hT : Measurable T := measurable_fst
  have hR : MeasurePreserving R μ μ := branch_stationary C M
  have hlaw : μ.map x = (AbstractMaskSpec.maskLaw M r ρ k τ : Measure (Path ℂ)) := observe_law C M
  have hS : MeasurePreserving S (μ.map x) (μ.map x) := by
    rw [hlaw]
    exact (ShiftLimits.stationary_iff_measurePreserving _).mp (maskStationary M r ρ k τ).2
  have hS' : Measurable S' := Measurable.of_eval fun i => measurable_pi_apply (i - 1)
  have hinv : S' ∘ S =ᵐ[μ.map x] id := ae_of_all _ fun y => by
    funext h
    change y (h - 1 + 1) = y h
    rw [sub_add_cancel]
  have hxR : x ∘ R =ᵐ[μ] S ∘ x := EventuallyEq.rfl
  have hTR : T ∘ R =ᵐ[μ] T := EventuallyEq.rfl
  have hTlaw : μ.map T = (τ : Measure Circle) := Measure.fst_compProd _ _
  have hK : Disintegrates μ T x K := by
    change (μ.map T) ⊗ₘ K = μ.map (Prod.map id Prod.snd)
    rw [hTlaw]
    have h' : K = (frozenMaskJointKernel M r ρ k).map Prod.snd := by
      rw [← Kernel.snd_eq, frozenMaskJointKernel_snd]
    rw [h', Measure.compProd_map measurable_snd]
    rfl
  have hErg : ∀ᵐ t ∂μ.map T, Ergodic S (K t) := by
    rw [hTlaw]
    exact (LeadingErgodic.modelErgodic s M r ρ).mono (fun _ ht => ht.2)
  obtain ⟨H, hH, hf⟩ := comparisonSelfSubgroup B k χ w
  let : Finite H := hf
  have hfreeze (t : Circle) (e : H) : K (t * e) = K t := by
    have hmem : (t * (e : Circle)) / t ∈ CosetTestSpec.comparisonPhases B k χ χ w w := by
      rw [mul_comm, mul_div_cancel_right, ← hH]
      exact e.prop
    exact congrArg ProbabilityMeasure.toMeasure
      (frozenComparison B a ℓ r ρ k χ χ w w M M ha hw hw (fun p hp => ⟨hn p hp, hn p hp⟩)
        (fun _ _ => rfl) hM hM t (t * e) hmem).symm
  let κ := condDistrib id x μ
  have hκ : Disintegrates μ x id κ := compProd_map_condDistrib hx.aemeasurable aemeasurable_id
  let π := relativeProduct (μ.map x) κ κ
  obtain ⟨hπ, hfst, hsnd, hobs, _⟩ :=
    relativeProduct_spec μ μ x x κ κ hx.aemeasurable hx.aemeasurable rfl hκ hκ
  let : IsProbabilityMeasure π := hπ
  have hstat := selfCouplingPreserving μ x R S S' κ hx hR hS hS' hinv hxR hκ
  let Z₁ : C.Sample × C.Sample → ProfiniteInt := C.residue ∘ Prod.fst
  let Z₂ : C.Sample × C.Sample → ProfiniteInt := C.residue ∘ Prod.snd
  let P₁ : C.Sample × C.Sample → Path Circle := fun p => p.1.2.1.2
  let P₂ : C.Sample × C.Sample → Path Circle := fun p => p.2.2.1.2
  have hP : ∀ᵐ q ∂μ, IsPhasePolynomial k q.2.1.2 ∧
      TopCoordinatesSpec.leadingDifference k q.2.1.2 = T q :=
    ae_rooted_polynomial M r ρ k τ
  have hleft : ∀ᵐ p ∂π, IsPhasePolynomial k (P₁ p) ∧
      TopCoordinatesSpec.leadingDifference k (P₁ p) = T p.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ hP)
  have hright : ∀ᵐ p ∂π, IsPhasePolynomial k (P₂ p) ∧
      TopCoordinatesSpec.leadingDifference k (P₂ p) = T p.2 :=
    ae_of_ae_map measurable_snd.aemeasurable (hsnd.symm ▸ hP)
  have hsite : ∀ᵐ p ∂π, ∀ h : ℤ,
      maskSiteKernel M r ρ h (Z₁ p, P₁ p) = maskSiteKernel M r ρ h (Z₂ p, P₂ p) := by
    have hrec := (LiveKernel.recovery C M).1
    change ∀ᵐ q ∂μ, _ at hrec
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ hrec),
      ae_of_ae_map measurable_snd.aemeasurable (hsnd.symm ▸ hrec), hobs] with p h₁ h₂ hp
    intro h
    have he : C.site M p.1 h = C.site M p.2 h := by
      refine (h₁ h).2.trans ?_
      change C.observe p.1 = C.observe p.2 at hp
      rw [hp]
      exact (h₂ h).2.symm
    exact congrArg ProbabilityMeasure.toMeasure he
  have hratio := (FiniteTestNecessity.kernelCongruence π (Prod.map R R) Z₁ Z₂
    B B a a ℓ ℓ χ χ w w r ρ M M k P₁ P₂ hstat
    ((measurable_residue C).comp measurable_fst).aemeasurable
    ((measurable_residue C).comp measurable_snd).aemeasurable
    (ae_of_all _ fun _ => rfl) (ae_of_all _ fun _ => rfl)
    ha ha hw hw hn hn hM hM ((hleft.and hright).mono fun _ h => ⟨h.1.1, h.2.1⟩)
    hsite).2.2.2
  have hquot : ∀ᵐ p ∂π, (QuotientGroup.mk (T p.1) : Circle ⧸ H) = QuotientGroup.mk (T p.2) := by
    filter_upwards [hratio, hleft, hright] with p hp h₁ h₂
    apply Eq.symm
    exact QuotientGroup.eq_iff_div_mem.mpr (by
      change T p.2 / T p.1 ∈ (H : Set Circle)
      rw [← h₁.2, ← h₂.2, hH]
      exact hp)
  obtain ⟨g, hg, heq, hgen, _⟩ := FiniteInvariant.invariantDescription H μ R S x T K κ
    hR hS hx.aemeasurable hT.aemeasurable hxR hTR hK hκ hErg hfreeze hquot
  obtain ⟨f, hf, hfT, hfgen⟩ := circlePowerGenerator H hg heq hgen
  have hm : Nat.card H = ambiguityOrder B k χ w := by
    change (H : Set Circle).ncard = _
    exact congrArg Set.ncard hH
  refine ⟨f, hf, ?_, hlaw ▸ hfgen⟩
  rw [← hm]
  exact hfT

theorem invariantFactor : invariantFactorStatement := by
  intro B a ℓ p hp χ w s ν hd r hr
  obtain ⟨C, M, D, hobs, horder, hM, hdata⟩ := complexBranch B a ℓ p hp
  obtain ⟨r', ρ, rfl, rfl, hν, hw, hn⟩ := hdata _ _ _ _ hd
  have hrr : r = r' := Subtype.ext (hr.trans horder.symm)
  subst r'
  change AbstractMaskSpec.maskLaw M r ρ s.degree (complexTopLaw s) =
    ComplexModelSpec.complexModelLaw (.nonzero B a ℓ p) at hobs
  rw [← hobs, ← hν, (radialLiftMaskIntegration M B a ℓ χ w r ρ hM).1 s]
  exact maskInvariant B a ℓ χ w s r ρ M hp.1 hw hn hM

end
end ComplexShiftLimits.Quotient
