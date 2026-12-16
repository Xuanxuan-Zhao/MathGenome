import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.LiouvilleLift
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.LiftProperties
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseRules
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcExamples
import MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcRate
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.FactorMoments
import MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.Erasure
import MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.SignHarmonics
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.ArithmeticCriterion
open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators

namespace ShiftLimits

noncomputable section

open PowerDataSpec ArcSpec ArcExamplesSpec StructureSpec ErasureSpec
open private characterTwist_eq_zero from MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseRules
open private fairSign_moment liouville_isSign sign_zpow from MathGenome.Internal.ShiftLimits.ShiftLimits.Prediction.SignHarmonics

private theorem liouville_sq : liouvillePhase ^ (2 : ℕ) = 1 := by
  apply Phase.ext_on_primes
  intro p hp
  rw [Phase.npow_eval, Phase.one_eval]
  rcases liouville_isSign p hp.pos with h | h <;> simp [h, pow_two]

theorem liouvilleSquares_conditional : LiouvilleLiftSpec.squaresStatement := by
  intro n
  change (liouvillePhase ^ (2 : ℕ)) n.toNat = 1
  rw [liouville_sq, Phase.one_eval]

private theorem liouville_distance_le (N : ℕ) (χ : LocalUniformity.ModelCharacter) (t : ℝ) :
    OrdinaryV89.pretentiousDistanceSq OrdinaryV89.liouville
      (OrdinaryV89.characterTwist χ.character t) (N : ℝ) ≤
    Phase.delta N liouvillePhase (Phase.characterStar χ * Phase.twist t) / 2 +
      (χ.level : ℝ) := by
  let S := (Finset.Icc 1 N).filter Nat.Prime
  have hs : LocalUniformity.primesUpTo (N : ℝ) = S := by
    simp [LocalUniformity.primesUpTo, S]
  change (∑ p ∈ LocalUniformity.primesUpTo (N : ℝ),
    (1 - (OrdinaryV89.liouville p * star (OrdinaryV89.characterTwist χ.character t p)).re) /
      (p : ℝ)) ≤ _
  unfold Phase.delta
  rw [hs, Finset.sum_div]
  let B : Finset ℕ := (Finset.Icc 1 (χ.level : ℕ))
  calc
    _ ≤ ∑ p ∈ S, (‖(liouvillePhase p : ℂ) -
      (((Phase.characterStar χ * Phase.twist t) p : Circle) : ℂ)‖ ^ 2 / (p : ℝ) / 2 +
      if p ∈ B then (1 : ℝ) else 0) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      rw [← liouvillePhase_eq p hp'.pos]
      by_cases hd : p ∣ χ.character.conductor
      · have hlevel : p ∣ (χ.level : ℕ) := χ.primitive ▸ hd
        have hb : p ∈ B := Finset.mem_Icc.mpr
          ⟨hp'.one_lt.le, Nat.le_of_dvd χ.level.pos hlevel⟩
        have hzero := characterTwist_eq_zero χ t hp' hd
        simp only [hzero, star_zero, mul_zero, Complex.zero_re, sub_zero, ite_eq_left hb]
        have hnon : 0 ≤ ‖(liouvillePhase p : ℂ) -
            (((Phase.characterStar χ * Phase.twist t) p : Circle) : ℂ)‖ ^ 2 / (p : ℝ) / 2 :=
          div_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (by norm_num)
        have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.one_lt.le
        linarith [(div_le_one (lt_of_lt_of_le zero_lt_one hpR)).mpr hpR]
      · rw [Phase.prime_term_off_conductor _ _ _ _ hp' hd, mul_comm (2 : ℝ),
          mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
        exact le_add_of_nonneg_right (by split <;> norm_num)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib]
      apply (add_le_add_iff_left _).mpr
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc : (S.filter (· ∈ B)).card ≤ (χ.level : ℕ) := by
        calc
          _ ≤ B.card := Finset.card_le_card (fun _ hp => (Finset.mem_filter.mp hp).2)
          _ = (χ.level : ℕ) := by simp [B]
      exact_mod_cast hc

theorem liouvilleNoFirstPower_conditional : LiouvilleLiftSpec.noFirstPowerStatement := by
  intro N hN h
  obtain ⟨d⟩ := h
  let χ := d.character
  have hcut : Tendsto (fun j => ((N (d.subsequence j) : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hN.comp d.strictMono_subsequence.tendsto_atTop)
  have hdiv := (OrdinaryV89.dAtHeight_iff_uniform d.bound OrdinaryV89.liouville).mp
    (OrdinaryV89.liouville_dAtHeight d.bound d.bound_pos)
    (χ.level : ℕ) χ.character (d.bound / 2 + (χ.level : ℝ) + 1)
  obtain ⟨j, hj⟩ := (hcut.eventually hdiv).exists
  have hb := d.bounds j
  have hlo := hj (d.frequency j) hb.1
  have hhi := liouville_distance_le (N (d.subsequence j)) χ (d.frequency j)
  have hb' : Phase.delta (N (d.subsequence j) : ℕ) liouvillePhase
      (Phase.characterStar χ * Phase.twist (d.frequency j)) ≤ d.bound := by
    simpa [TwistBounds, χ] using hb.2
  linarith

private theorem fairSign_eq_antipodal :
    fairSign = antipodalLaw 1 (1 / 2) (by norm_num) := by
  apply ProbabilityMeasure.toMeasure_injective
  have h : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  change (2 : ℝ≥0∞)⁻¹ • Measure.dirac (1 : Circle) +
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-1) =
    ENNReal.ofReal (1 / 2) • Measure.dirac 1 +
    ENNReal.ofReal (1 - 1 / 2) • Measure.dirac (-1)
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, h]

private theorem lift_two_point_one :
    LiftingSpec.liftLaw 2 (circlePointLaw 1) = fairSign := by
  apply ProbabilityMeasure.toMeasure_injective
  change LiftingSpec.rootKernel 2 ∘ₘ Measure.dirac 1 = _
  calc
    _ = LiftingSpec.rootKernel 2 1 := by
      ext A hA
      rw [Measure.bind_apply hA (Kernel.measurable _).aemeasurable,
        lintegral_dirac' _ (Kernel.measurable_coe _ hA)]
    _ = _ := by
      rw [rootKernel_uniform 2 1 1 (by simp)]
      change (2 : ℝ≥0∞)⁻¹ • (∑ j : Fin 2,
        Measure.dirac (1 * LiftingSpec.rootOfUnity 2 j)) = _
      have h0 : LiftingSpec.rootOfUnity 2 (0 : Fin 2) = 1 := by
        simp [LiftingSpec.rootOfUnity]
      have h1 : LiftingSpec.rootOfUnity 2 (1 : Fin 2) = -1 := by
        apply Subtype.ext
        change (↑(Circle.exp (2 * Real.pi / 2) ^ (1 : ℕ)) : ℂ) = _
        rw [pow_one, show 2 * Real.pi / 2 = Real.pi by ring, Circle.coe_exp,
          Complex.exp_pi_mul_I]
        rfl
      rw [Fin.sum_univ_two, h0, h1, one_mul, one_mul, smul_add]
      rfl

private theorem phasePrefixLaw_one (N : ℕ+) : phasePrefixLaw 1 N = circlePointLaw 1 := by
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map (fun _ : ℕ => (1 : Circle)) (uniformPrefix N : Measure ℕ) = Measure.dirac 1
  rw [Measure.map_const, measure_univ, one_smul]

theorem liouvilleLeastPower_conditional : LiouvilleLiftSpec.leastPowerStatement := by
  intro N hN
  let χ : LocalUniformity.ModelCharacter := ⟨1, 1, DirichletCharacter.isPrimitive_one_level_one⟩
  have hχ : Phase.characterStar χ = 1 := Phase.characterStar_of_conductor_one χ χ.primitive
  have ht : Phase.twist 0 = 1 := by
    apply Phase.ext
    intro n
    change Circle.exp (0 * Real.log (n : ℝ)) = 1
    simp
  let a : PowerApproximation liouvillePhase N 2 :=
    { subsequence := id
      strictMono_subsequence := strictMono_id
      character := χ
      bound := 1
      bound_pos := zero_lt_one
      frequency := 0
      bounds := by
        intro j
        change |(0 : ℝ)| ≤ (N j : ℝ) ^ (1 : ℝ) ∧
          Phase.delta (N j : ℕ) (liouvillePhase ^ (2 : ℕ)) (Phase.characterStar χ * Phase.twist 0) ≤ 1
        rw [hχ, ht, liouville_sq]
        simp [Phase.delta] }
  let d : PositivePowerData liouvillePhase N :=
    { power := 2
      approximation := a
      minimal := by
        intro r hr
        by_contra! h
        have hr1 : r = 1 := by
          apply PNat.eq
          have hl := r.pos
          change (r : ℕ) < 2 at h
          change (r : ℕ) = 1
          omega
        exact liouvilleNoFirstPower_conditional N hN (hr1 ▸ hr)
      persistent := 1
      primeLimit := by
        intro p _
        change Tendsto (fun _ : ℕ => ((liouvillePhase ^ (2 : ℕ)) *
          (Phase.characterStar χ * Phase.twist 0).conj) p) atTop (𝓝 ((1 : Phase) p))
        simp [liouville_sq, hχ, ht, Phase.conj] }
  refine ⟨d, rfl, rfl, rfl, rfl, rfl, fun j => ?_⟩
  have hg : powerResidual d j = 1 := by
    change liouvillePhase ^ (2 : ℕ) * (Phase.characterStar χ * 1 * Phase.twist 0).conj = 1
    simp [liouville_sq, hχ, ht, Phase.conj]
  have hnoise : powerNoiseLaw (.positive d) j = fairSign := by
    change LiftingSpec.liftLaw 2 (phasePrefixLaw (powerResidual d j) (N j)) = _
    rw [hg, phasePrefixLaw_one, lift_two_point_one]
  exact ⟨hg, hnoise, hnoise.trans fairSign_eq_antipodal⟩

private theorem conditionalMoments_fairSign {X Y : ProcessLaw Circle}
    (h : IsNoiseRepresentation X Y fairSign) (hs : SignHarmonicsSpec.IsSignLaw X) :
    ∀ᵐ p ∂(productRealization Y fairSign : Measure Realization),
        ∀ (i : ℤ) (past : Bool) (a : ℤ),
          siteConditionalExpectation
            (productRealization Y fairSign : Measure Realization)
            (observedSites past i) multiplyPaths i (fun z : Circle => (z : ℂ) ^ a) p =
          if Even a then 1 else 0 := by
  let μ := (productRealization Y fairSign : Measure Realization)
  have hm : μ.map multiplyPaths = (X : Measure (Path Circle)) := by
    rw [h.2.2]
    rfl
  have hs' : ∀ᵐ p ∂μ, ∀ i, SignHarmonicsSpec.IsSign (multiplyPaths p i) :=
    ae_of_ae_map measurable_multiplyPaths.aemeasurable (by rw [hm]; exact hs)
  simp only [ae_all_iff]
  intro i past a
  by_cases ha : Even a
  · have he : (fun p : Realization => (multiplyPaths p i : ℂ) ^ a) =ᵐ[μ] fun _ => 1 := by
      filter_upwards [hs'] with p hp
      simp [sign_zpow _ (hp i) a, ha]
    have hf : observationField (observedSites past i) multiplyPaths ≤
        (inferInstance : MeasurableSpace Realization) :=
      ((measurable_observedPath measurable_multiplyPaths).comap_le)
    simp only [ite_eq_left ha]
    change μ[_ | observationField (observedSites past i) multiplyPaths] =ᵐ[μ] _
    exact (condExp_congr_ae he).trans (by rw [condExp_const hf])
  · filter_upwards [erasureMoments h] with p hp
    exact (hp i past a).trans (by simp [fairSign_moment, ha])

private theorem conditionalMoments_shiftLaw {X Y : ProcessLaw Circle}
    (h : IsNoiseRepresentation X Y fairSign) (hs : SignHarmonicsSpec.IsSignLaw X) :
    ∀ᵐ x ∂(X : Measure (Path Circle)), ∀ (i : ℤ) (past : Bool) (a : ℤ),
      siteConditionalExpectation (X : Measure (Path Circle))
        (observedSites past i) id i (fun z : Circle => (z : ℂ) ^ a) x =
          if Even a then 1 else 0 := by
  let μ := (productRealization Y fairSign : Measure Realization)
  let τ := (X : Measure (Path Circle))
  have hmap : μ.map multiplyPaths = τ := by
    change (representedLaw Y fairSign : Measure (Path Circle)) = _
    exact congrArg (fun ν : ProcessLaw Circle => (ν : Measure (Path Circle))) h.2.2.symm
  simp only [ae_all_iff]
  intro i past a
  let I := observedSites past i
  let O := observedPath I (id : Path Circle → Path Circle)
  let E := fun x : Path Circle => x i
  let f := fun z : Circle => (z : ℂ) ^ a
  have hO : Measurable O := measurable_observedPath measurable_id
  have hE : Measurable E := measurable_pi_apply i
  have hf : Continuous f := by
    dsimp only [f]
    simp_rw [← Circle.coe_zpow]
    exact continuous_subtype_val.comp (continuous_id.zpow _)
  have hInt {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω) [IsFiniteMeasure ρ]
      {g : Ω → Circle} (hg : Measurable g) : Integrable (f ∘ g) ρ :=
    Integrable.of_bound (hf.stronglyMeasurable.comp_measurable hg).aestronglyMeasurable
      1 (ae_of_all _ fun x => by simp [f, norm_zpow])
  have hτ := siteConditionalExpectation_ae_eq_integral τ I i
    (X := id) measurable_id hf.stronglyMeasurable (hInt τ hE)
  have hμ := siteConditionalExpectation_ae_eq_integral μ I i
    (X := multiplyPaths) measurable_multiplyPaths hf.stronglyMeasurable (hInt μ (hE.comp measurable_multiplyPaths))
  have hk : condDistrib E O τ =ᵐ[μ.map (O ∘ multiplyPaths)]
      condDistrib (E ∘ multiplyPaths) (O ∘ multiplyPaths) μ := by
    simpa only [hmap] using condDistrib_map (ν := μ) (X := O) (Y := E)
      hO.aemeasurable hE.aemeasurable measurable_multiplyPaths.aemeasurable
  let C := siteConditionalExpectation τ I id i f
  have hC : Measurable C :=
    (stronglyMeasurable_condExp.mono hO.comap_le).measurable
  have hτmap : ∀ᵐ x ∂μ.map multiplyPaths,
      C x = ∫ z, f z ∂(condDistrib E O τ (O x)) := by
    rw [hmap]
    exact hτ
  change ∀ᵐ x ∂τ, C x = _
  rw [← hmap, ae_map_iff measurable_multiplyPaths.aemeasurable
    (measurableSet_eq_fun hC measurable_const)]
  filter_upwards [ae_of_ae_map measurable_multiplyPaths.aemeasurable hτmap,
    ae_of_ae_map (hO.comp measurable_multiplyPaths).aemeasurable hk,
    hμ, conditionalMoments_fairSign h hs] with p hp hker hprod hvalue
  exact hp.trans ((congrArg (fun κ : Measure Circle => ∫ z, f z ∂κ) hker).trans
    (hprod.symm.trans (hvalue i past a)))

theorem liouvilleLiftLimit_conditional (criterion : ArithmeticCriterionSpec.limitStatement) :
    LiouvilleLiftSpec.limitStatement := by
  intro α hα X hX
  obtain ⟨N, hN⟩ := hX
  obtain ⟨d, _, hd, _, _, _, hn⟩ := liouvilleLeastPower_conditional N hN.1
  have hcut : selectedCutoffs (.positive d) = N := by
    change N ∘ d.approximation.subsequence = N
    rw [hd, Function.comp_id]
  have hw : WeakConverges atTop (fun j => powerNoiseLaw (.positive d) (id j)) fairSign := by
    have he : (fun j => powerNoiseLaw (.positive d) (id j)) = fun _ => fairSign :=
      funext fun j => (hn j).2.1
    rw [he]
    exact tendsto_const_nhds
  obtain ⟨hr, Y, hY⟩ := criterion α hα (.positive d) id X fairSign
    hN.1 strictMono_id (by simpa [hcut] using hN) hw
  have hs := shiftLimitSign liouvillePhase liouville_isSign X ⟨N, hN⟩
  refine ⟨hr.trans (fairSign_eq_antipodal.symm ▸ arc_entropy_uniform_antipodal α hα 1),
    ?_, ?_, conditionalMoments_shiftLaw hY hs, Y, hY, conditionalMoments_fairSign hY hs⟩
  · intro i k _
    refine processMoment_eq_zero_of_fourierMoment_eq_zero (i := i) hY.2.2 (by simp) ?_
    simpa using fairSign_moment 1
  · filter_upwards [hs] with x hx i
    rcases hx i with h | h <;> simp [h, pow_two]

private theorem letterEntropyBits_dirac {Ω A : Type*} [MeasurableSpace Ω] [Finite A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (x : Ω) {f : Ω → A} (hf : Measurable f) :
    EntropySpec.letterEntropyBits (Measure.dirac x) f = 0 := by
  classical
  unfold EntropySpec.letterEntropyBits OrdinaryV89.ApEntropyDefsSpec.letterEntropyReal
    OrdinaryV89.ApEntropyDefsSpec.letterEntropy OrdinaryV89.ApEntropyDefsSpec.entropy
    OrdinaryV89.ApEntropyDefsSpec.letterLaw
  simp only [Measure.dirac_apply' _ (hf (measurableSet_singleton _))]
  have h (a : A) : Real.negMulLog
      ((Set.indicator (f ⁻¹' {a}) (1 : Ω → ℝ≥0∞) x).toReal) = 0 := by
    by_cases ha : x ∈ f ⁻¹' {a} <;> simp [ha]
  simp [h]

private theorem processEntropy_dirac (x : Path Circle) :
    EntropySpec.processEntropy (⟨Measure.dirac x, inferInstance⟩ : ProcessLaw Circle) = 0 := by
  unfold EntropySpec.processEntropy
  simp only [EntropySpec.entropyRate]
  have h (b : ℕ+) (Q : {Q : Circle → Fin (b : ℕ) // Measurable Q}) (m : ℕ+) :
      EntropySpec.letterEntropyBits
        ((ProbabilityMeasure.map (⟨Measure.dirac x, inferInstance⟩ : ProcessLaw Circle)
          (EntropySpec.symbolCoding Q.val)) : Measure (Path (Fin (b : ℕ))))
        (ProcessSpec.word (m : ℕ)) = 0 := by
    have hm := measurable_symbolCoding Q.property
    change EntropySpec.letterEntropyBits
      ((Measure.dirac x).map (EntropySpec.symbolCoding Q.val)) _ = 0
    rw [Measure.map_dirac' hm]
    exact letterEntropyBits_dirac _ (measurable_word _)
  simp [h]

theorem constantOneLift_conditional : LiouvilleLiftSpec.constantStatement := by
  intro α hα
  dsimp only
  let x : Path Circle := fun _ => 1
  let X : ProcessLaw Circle := ⟨Measure.dirac x, inferInstance⟩
  have hiid : iid (circlePointLaw 1) = X := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.infinitePi_dirac x
  change IsNoiseRepresentation X X (circlePointLaw 1) ∧ arcEntropyRate α X = 0
  refine ⟨⟨hiid ▸ stationary_iid (circlePointLaw 1), processEntropy_dirac x, ?_⟩, ?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    unfold StructureSpec.representedLaw
    change Measure.dirac x =
      ((Measure.dirac x).prod (iid (circlePointLaw 1) : Measure (Path Circle))).map multiplyPaths
    rw [hiid]
    change Measure.dirac x = ((Measure.dirac x).prod (Measure.dirac x)).map multiplyPaths
    rw [Measure.dirac_prod_dirac, Measure.map_dirac' measurable_multiplyPaths]
    congr 1
    funext i
    change (1 : Circle) = 1 * 1
    simp
  · rw [← hiid]
    exact (arcEntropyRate_iid α hα (circlePointLaw 1)).trans (arc_entropy_point α hα 1)

end
end ShiftLimits

theorem _root_.«ShiftLimits».«constantOneLift» : _root_.«ShiftLimits».«LiouvilleLiftSpec».«constantStatement» :=
  @_root_.«ShiftLimits».«constantOneLift_conditional»
theorem _root_.«ShiftLimits».«liouvilleLeastPower» : _root_.«ShiftLimits».«LiouvilleLiftSpec».«leastPowerStatement» :=
  @_root_.«ShiftLimits».«liouvilleLeastPower_conditional»
theorem _root_.«ShiftLimits».«liouvilleLiftLimit» : _root_.«ShiftLimits».«LiouvilleLiftSpec».«limitStatement» :=
  @_root_.«ShiftLimits».«liouvilleLiftLimit_conditional» (@_root_.«ShiftLimits».«arithmeticEntropyLimit»)
theorem _root_.«ShiftLimits».«liouvilleNoFirstPower» : _root_.«ShiftLimits».«LiouvilleLiftSpec».«noFirstPowerStatement» :=
  @_root_.«ShiftLimits».«liouvilleNoFirstPower_conditional»
theorem _root_.«ShiftLimits».«liouvilleSquares» : _root_.«ShiftLimits».«LiouvilleLiftSpec».«squaresStatement» :=
  @_root_.«ShiftLimits».«liouvilleSquares_conditional»
