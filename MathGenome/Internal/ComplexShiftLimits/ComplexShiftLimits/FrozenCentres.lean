import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.FrozenCentres
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.DyadicImage
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteTestNecessity
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteTestSufficiency
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FixedRealization
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.RadialLimit
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Measure.DiracProba

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.FrozenCentres

open FrozenCentresSpec ShiftSpec ResidueSpec RadialSpec FrozenDataSpec LocalPairsSpec CosetTestSpec

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open private conductorPrimes eventually_cutoff finiteCentre mem_conductorPrimes from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LocalRatio

theorem centreTransport : centreTransportStatement := by
  classical
  intro B a ℓ χ ψ w v hw hgood
  dsimp
  have he : ∀ᶠ N : ℕ in atTop,
      centreRotation v N / centreRotation w N = comparisonCentre B χ ψ w v := by
    filter_upwards [eventually_cutoff (conductorPrimes (χ.level.lcm ψ.level))] with N hN
    rw [finiteCentre B hgood hN]
    have hzero : ∀ p ∈ (primesThrough N).filter (· ∈ B),
        LocalRatioSpec.badCentreTerm w v p = 0 := by
      intro p hp
      obtain ⟨h₁, h₂⟩ := hw p (Finset.mem_filter.mp hp).2
      simp [LocalRatioSpec.badCentreTerm, ResidueSpec.principalAngle, h₁, h₂]
    rw [Finset.sum_eq_zero hzero, neg_zero, Circle.exp_zero, one_mul]
  refine ⟨he, fun η => ?_⟩
  constructor
  · rintro ⟨N, hN, hlim⟩
    have hp := (continuous_snd.tendsto _).comp hlim
    have hr := (continuous_fst.tendsto _).comp hlim
    let d := comparisonCentre B χ ψ w v
    have hq : Tendsto (fun j => d⁻¹ * centreRotation v (N j)) atTop (𝓝 (d⁻¹ * η)) :=
      tendsto_const_nhds.mul hp
    have ht : Tendsto (fun j => centreRotation w (N j)) atTop (𝓝 (d⁻¹ * η)) := by
      refine hq.congr' ?_
      filter_upwards [hN.eventually he] with j hj
      rw [div_eq_iff_eq_mul.mp hj, inv_mul_cancel_left]
    exact ⟨d⁻¹ * η, ⟨N, hN, hr.prodMk_nhds ht⟩, (mul_inv_cancel_left d η).symm⟩
  · rintro ⟨ζ, ⟨N, hN, hlim⟩, rfl⟩
    have hp := (continuous_snd.tendsto _).comp hlim
    have hr := (continuous_fst.tendsto _).comp hlim
    let d := comparisonCentre B χ ψ w v
    have hq : Tendsto (fun j => d * centreRotation w (N j)) atTop (𝓝 (d * ζ)) :=
      tendsto_const_nhds.mul hp
    have ht : Tendsto (fun j => centreRotation v (N j)) atTop (𝓝 (d * ζ)) := by
      refine hq.congr' ?_
      filter_upwards [hN.eventually he] with j hj
      exact (div_eq_iff_eq_mul.mp hj).symm
    exact ⟨N, hN, hr.prodMk_nhds ht⟩

open PhaseModelSpec ComplexModelSpec RadialLimitSpec
open ShiftLimits.ProcessSpec (shiftedRow)
open scoped BigOperators

private theorem fixedPhaseCentre_zero (w : Phase) (N : Positive) :
    fixedPhaseCentre w 0 N = centreRotation w N := by
  change centreRotation w N * (Circle.exp (0 * Real.log (N : ℕ))) = _
  simp

private def primeRadius (B : Set Nat.Primes) (a : RadialLogWeights B) (p : ℕ) : ℝ := by
  classical
  exact if hp : p.Prime then
    if hb : (⟨p, hp⟩ : Nat.Primes) ∈ B then 0 else Real.exp (a ⟨⟨p, hp⟩, hb⟩)
  else 1

private def modulusFunction (B : Set Nat.Primes) (a : RadialLogWeights B) (n : Positive) : ℝ :=
  n.val.factorization.prod (fun p e => primeRadius B a p ^ e)

private theorem modulus_mul (B : Set Nat.Primes) (a : RadialLogWeights B) :
    IsCompletelyMultiplicative (modulusFunction B a) := by
  intro m n
  change (m.val * n.val).factorization.prod _ = _
  rw [Nat.factorization_mul m.ne_zero n.ne_zero]
  exact Finsupp.prod_add_index' (fun p => pow_zero (primeRadius B a p))
    (fun p => pow_add (primeRadius B a p))

private theorem modulus_data (B : Set Nat.Primes) (a : RadialLogWeights B) :
    HasRadialData (modulusFunction B a) B a := by
  classical
  rintro ⟨p, hp⟩
  simp [modulusFunction, primeRadius, hp]

private theorem modulus_nonneg (B : Set Nat.Primes) (a : RadialLogWeights B) (n : Positive) :
    0 ≤ modulusFunction B a n := by
  classical
  unfold modulusFunction Finsupp.prod
  apply Finset.prod_nonneg
  intro p _
  apply pow_nonneg
  unfold primeRadius
  split
  · split
    · exact le_rfl
    · exact (Real.exp_pos _).le
  · exact zero_le_one

open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open private prefix_initial_tendsto weak_map_with_boundary from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

private theorem map_dirac_product {X : Type*} [MeasurableSpace X]
    (s : ℝ) (μ : ProbabilityMeasure X) :
    (diracProba s).prod μ = μ.map (Prod.mk s) := by
  apply Subtype.ext
  simpa [ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_map, diracProba] using
    (Measure.dirac_prod (ν := (μ : Measure X)) s)


theorem realizeFixedZero : realizeFixedZeroStatement := by
  classical
  intro B a ℓ r χ w η N ha hw _ hN hc
  have hη : Tendsto (fun j => fixedPhaseCentre w 0 (N j)) atTop (𝓝 η) := by
    rw [show (fun j => fixedPhaseCentre w 0 (N j)) =
        (fun j => ResidueSpec.centreRotation w (N j)) from funext (fun j => fixedPhaseCentre_zero w (N j))]
    exact (continuous_snd.tendsto _).comp hc
  obtain ⟨g, _, _, hg⟩ := fixedRealization r χ w 0 η N hw hN hη
  let u := modulusFunction B a
  let f : Positive → ℂ := fun n => (u n : ℂ) * (g n.val : ℂ)
  refine ⟨f, ?_, ?_, hN, ?_⟩
  · intro m n
    change ((u (m * n) : ℝ) : ℂ) * (g (m.val * n.val) : ℂ) = _
    have hum : u (m * n) = u m * u n := modulus_mul B a m n
    rw [hum, Complex.ofReal_mul, ShiftLimits.Phase.map_mul g m.pos n.pos,
      Circle.coe_mul]
    dsimp [f]
    ring
  · have hnorm (n : Positive) : ‖f n‖ = u n := by
      have hn : 0 ≤ u n := modulus_nonneg B a n
      simp [f, abs_of_nonneg hn]
    have hu : (fun n => ‖f n‖) = u := funext hnorm
    rw [hu]
    exact modulus_data B a
  let μ := phaseModelMarkedLaw (.fixed r χ w 0 η)
  let X (j n : ℕ) : Path Circle := shiftedRow g.circleExtend n
  let swap : ProfiniteInt × ℝ × Path Circle → Path Circle × ProfiniteInt :=
    fun x => (x.2.2, x.1)
  have hs : Continuous swap := continuous_snd.snd.prodMk continuous_fst
  have hx : Tendsto (fun j => (uniformPrefix (N j)).map (fun n => (X j n, (n : ProfiniteInt))))
      atTop (𝓝 (μ.map swap)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hg hs
    change Tendsto (fun j => ((uniformPrefix (N j)).map (fun n : ℕ =>
      ((n : ProfiniteInt), (n : ℝ) / ((N j : ℕ) : ℝ), X j n))).map swap) atTop (𝓝 (μ.map swap)) at h
    simp only [probability_map_comp _ (measurable_of_countable _) hs.measurable] at h
    exact h
  let R := radialObservation B a
  let Y (j n : ℕ) := ((X j n, (n : ProfiniteInt)), fun h : ℤ =>
    normalizedObservation u B a (N j) ((n : ℤ) + h))
  let attach : Path Circle × ProfiniteInt → (Path Circle × ProfiniteInt) × Path (ℝ × ℝ) :=
    fun x => (x, R x.2)
  let ν := (μ.map swap).map attach
  have hν : Tendsto (fun j => (uniformPrefix (N j)).map (Y j)) atTop (𝓝 ν) :=
    RadialLimit.adjoinRadial N X (μ.map swap) u B a (modulus_mul B a) (modulus_data B a) ha hN hx
  let s (j : ℕ) := radialCentre B a (N j)
  have hℓ : Tendsto s atTop (𝓝 ℓ) := (continuous_fst.tendsto _).comp hc
  have hprod := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (((continuous_diracProba.tendsto ℓ).comp hℓ).prodMk_nhds hν)
  have haug : Tendsto (fun j => (uniformPrefix (N j)).map (fun n => (s j, Y j n)))
      atTop (𝓝 (ν.map (Prod.mk ℓ))) := by
    change Tendsto (fun j => (diracProba (s j)).prod ((uniformPrefix (N j)).map (Y j)))
      atTop (𝓝 ((diracProba ℓ).prod ν)) at hprod
    simp only [map_dirac_product] at hprod
    refine hprod.congr (fun j => ?_)
    have hm : Measurable (Prod.mk (s j) : ((Path Circle × ProfiniteInt) × Path (ℝ × ℝ)) → _) :=
      measurable_const.prodMk measurable_id
    exact probability_map_comp _ (measurable_of_countable _) hm
  let F (x : ℝ × ((Path Circle × ProfiniteInt) × Path (ℝ × ℝ))) : Path ℂ :=
    fun h => ((Real.exp x.1 * (x.2.2 h).2 : ℝ) : ℂ) * (x.2.1.1 h : ℂ)
  have hF : Continuous F := continuous_pi fun h => by
    dsimp [F]
    fun_prop
  have hr : Measurable R := by
    exact Measurable.of_eval fun h =>
      ((measurableRadialMask B).prodMk (measurableRadialRadius B a)).comp
        (continuous_id.add continuous_const : Continuous (translate h)).measurable
  have hatt : Measurable attach := measurable_id.prodMk (hr.comp measurable_snd)
  have hmark : Measurable (complexMarkedWord B a ℓ) := measurableComplexMarkedWord B a ℓ
  have hmℓ : Measurable (Prod.mk ℓ : ((Path Circle × ProfiniteInt) × Path (ℝ × ℝ)) → _) :=
    measurable_const.prodMk measurable_id
  have hmodel : (ν.map (Prod.mk ℓ)).map F =
      ComplexModelSpec.complexModelLaw (.nonzero B a ℓ (.fixed r χ w 0 η)) := by
    change (((μ.map swap).map attach).map (Prod.mk ℓ)).map F =
      ((μ.map (complexMarkedWord B a ℓ)).map (fun x => x.2.2))
    have hpr : Measurable (fun x : ProfiniteInt × ℝ × Path ℂ => x.2.2) := measurable_snd.snd
    rw [probability_map_comp _ hmℓ hF.measurable,
      probability_map_comp _ hatt (hF.measurable.comp hmℓ),
      probability_map_comp _ hs.measurable ((hF.measurable.comp hmℓ).comp hatt),
      probability_map_comp _ hmark hpr]
    rfl
  let (i : ℤ) : PolishSpace ℂ := inferInstanceAs (PolishSpace ℂ)
  apply (WindowConvergence.weakConverges_product_iff (E := fun _ : ℤ => ℂ) _ _).2
  intro H
  let K := H.sup Int.natAbs
  let Fh := H.restrict ∘ F
  have hproj : Continuous (H.restrict : Path ℂ → (i : H) → ℂ) :=
    continuous_pi fun i => continuous_apply i.val
  have hFh : Continuous Fh := hproj.comp hF
  rw [← hmodel, probability_map_comp _ hF.measurable hproj.measurable]
  change Tendsto (fun j => ((uniformPrefix (N j)).map (shiftedRow (extend f))).map H.restrict)
    atTop (𝓝 ((ν.map (Prod.mk ℓ)).map Fh))
  simp only [probability_map_comp _ (measurable_of_countable _) hproj.measurable]
  apply weak_map_with_boundary _ _ _ _ Fh hFh.measurable
    (G := Set.univ) (fun _ _ => hFh.continuousAt) (by simp) haug K
    (prefix_initial_tendsto N hN K)
  intro j n hn
  funext h
  have hn' : (h.val.natAbs : ℤ) < n := by
    exact_mod_cast (Finset.le_sup (f := Int.natAbs) h.prop).trans_lt hn
  have hp : 0 < (n : ℤ) + h.val := by omega
  change extend f ((n : ℤ) + h.val) =
    ((Real.exp (s j) * (normalizedObservation u B a (N j) ((n : ℤ) + h.val)).2 : ℝ) : ℂ) *
      (g.circleExtend ((n : ℤ) + h.val) : ℂ)
  simp only [ShiftSpec.extend, normalizedObservation, hp, dite_true]
  change _ = ((Real.exp (s j) * (Real.exp (-s j) * u _) : ℝ) : ℂ) * _
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rfl



open ComplexAsMaskSpec AbstractMaskSpec
open private observedRadialLiftAsSample from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask

private theorem frozenInputMarginal (τ : Circle) :
    (frozenPhaseInputLaw 0 τ : Measure (ℝ × Path Circle)).map Prod.snd =
      Measure.dirac (fun _ : ℤ => τ) := by
  unfold frozenPhaseInputLaw FrozenDataSpec.frozenPhaseInputLaw
  simp only [ProbabilityMeasure.toMeasure_map]
  have he : (fun A : Fin 0 → Circle => ((0 : ℝ), frozenPhasePath 0 τ A)) =
      fun _ => ((0 : ℝ), fun _ : ℤ => τ) := by
    funext A
    rw [frozenPhasePathZero]
  rw [he, Measure.map_const, measure_univ, one_smul,
    Measure.map_dirac' measurable_snd]

private theorem fixedInputMarginal (τ : Circle) :
    (PolynomialSpec.fixedPhasePositionLaw 0 τ : Measure (ℝ × Path Circle)).map Prod.snd =
      Measure.dirac (fun _ : ℤ => τ) := by
  unfold PolynomialSpec.fixedPhasePositionLaw
  have h : (fun u : ℝ => (u, PolynomialSpec.fixedPhasePath 0 τ u)) =
      fun u => (u, fun _ : ℤ => τ) := by
    funext u
    change (u, (fun _ : ℤ => τ * Circle.exp (0 * Real.log u))) = _
    simp
  have hm : Measurable (fun u : ℝ => (u, fun _ : ℤ => τ)) :=
    measurable_id.prodMk measurable_const
  rw [h, ProbabilityMeasure.toMeasure_map, Measure.map_map measurable_snd hm]
  simp [Function.comp_def, Measure.map_const]


private theorem frozenLaw_eq_fixedLaw (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (r : Positive) (χ : ModelCharacter) (w : Phase) (τ : Circle) :
    frozenComplexLaw B a ℓ r χ w 0 τ (pointNoise 1) =
      complexModelLaw (.nonzero B a ℓ (.fixed r χ w 0 τ)) := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((radialPhaseMarkedLaw B a ℓ (liftMarkedPhase r
    (poweredPhaseMarkedLaw χ w (frozenPhaseInputLaw 0 τ) (pointNoise 1)))).map
      (fun x => x.2.2) : Measure (Path ℂ)) =
    ((radialPhaseMarkedLaw B a ℓ (liftMarkedPhase r
      (poweredPhaseMarkedLaw χ w (PolynomialSpec.fixedPhasePositionLaw 0 τ) (pointNoise 1)))).map
      (fun x => x.2.2) : Measure (Path ℂ))
  rw [observedRadialLiftAsSample, observedRadialLiftAsSample, frozenInputMarginal,
    fixedInputMarginal]

private theorem zeroTopLaw (τ : Circle) :
    complexTopLaw (.fixed 0 τ) = pointNoise τ := by
  apply ProbabilityMeasure.toMeasure_injective
  unfold complexTopLaw
  simp only [TopLawSpec.PhaseModel.sampleTop, zero_mul, Circle.exp_zero, mul_one,
    pointNoise, FrozenDataSpec.pointNoise, ProbabilityMeasure.toMeasure_map,
    Measure.map_const, measure_univ, one_smul]
  rfl

private theorem fixedMaskObservation
    (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (r : Positive) (χ : ModelCharacter) (w : Phase)
    (M : ResidueMask) (hM : RepresentsRadialMask M B a ℓ (localFactor χ w)) (τ : Circle) :
    complexModelLaw (.nonzero B a ℓ (.fixed r χ w 0 τ)) =
      maskLaw M r ⟨ComplexAsMaskSpec.fixedNoise, ComplexShiftLimits.fixedNoise⟩ 0
        (complexTopLaw (.fixed 0 τ)) := by
  let ρ : MaskNoise := ⟨ComplexAsMaskSpec.fixedNoise, ComplexShiftLimits.fixedNoise⟩
  apply ProbabilityMeasure.toMeasure_injective
  rw [← (complexMaskObservation B a ℓ χ w r).1 0 τ]
  change (radialLiftJoint B a ℓ χ w r ρ.val (.fixed 0 τ)).map _ = _
  rw [(radialLiftMaskIntegration M B a ℓ χ w r ρ hM).1]
  change Measure.map (Prod.snd ∘ Prod.snd)
    (_ : Measure (Circle × MaskBackground × Path ℂ)) = _
  rw [← Measure.map_map measurable_snd measurable_snd]
  exact maskJointLaw_observed M r ρ _ _

private theorem maskLaw_point (M : ResidueMask) (r : Positive) (ρ : MaskNoise) (k : ℕ)
    (τ : Circle) : maskLaw M r ρ k (pointNoise τ) = frozenMaskLaw M r ρ k τ := by
  apply ProbabilityMeasure.toMeasure_injective
  ext S hS
  rw [maskLawMixture M r ρ k _ hS]
  exact lintegral_dirac _ _

open private circleSubgroup_eq_roots from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteTestSufficiency
open private measurable_localFactor from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ComplexAsMask

private theorem fixedComparison (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (r : Positive) (χ ψ : ModelCharacter) (w v : Phase) (τ η : Circle)
    (ha : AdmissibleRadial B a) (hw : AdmissiblePhase w) (hv : AdmissiblePhase v)
    (hb : ∀ p ∈ B, w p.val = 1 ∧ v p.val = 1) :
    (frozenComplexLaw B a ℓ r χ w 0 τ (pointNoise 1) =
      complexModelLaw (.nonzero B a ℓ (.fixed r ψ v 0 η))) ↔
      (∀ p ∉ B, localPhasePair χ w p = localPhasePair ψ v p) ∧
        η / τ ∈ CosetTestSpec.comparisonPhases B 0 χ ψ w v := by
  let ρ : MaskNoise := ⟨ComplexAsMaskSpec.fixedNoise, ComplexShiftLimits.fixedNoise⟩
  obtain ⟨M₁, hM₁⟩ := complexMask B a ℓ (localFactor χ w) ha (measurable_localFactor χ w)
  obtain ⟨M₂, hM₂⟩ := complexMask B a ℓ (localFactor ψ v) ha (measurable_localFactor ψ v)
  rw [frozenLaw_eq_fixedLaw, fixedMaskObservation B a ℓ r χ w M₁ hM₁,
    fixedMaskObservation B a ℓ r ψ v M₂ hM₂]
  change maskLaw M₁ r ρ 0 (complexTopLaw (.fixed 0 τ)) =
    maskLaw M₂ r ρ 0 (complexTopLaw (.fixed 0 η)) ↔ _
  constructor
  · intro he
    obtain ⟨_, hgood, ⟨ξ, hξ⟩, hpower⟩ := FiniteTestNecessity.aligned B a ℓ χ ψ w v
      r ρ M₁ M₂ (.fixed 0 τ) (.fixed 0 η) ha hw hv hb hM₁ hM₂ he
    refine ⟨hgood, ?_⟩
    have hp := hpower ξ hξ
    let m := (CosetTestSpec.comparisonPhases B 0 χ χ w w).ncard
    change (complexTopLaw (.fixed 0 η)).map (fun t => t ^ m) =
      (complexTopLaw (.fixed 0 τ)).map (fun t => ξ ^ m * t ^ m) at hp
    rw [zeroTopLaw, zeroTopLaw] at hp
    have hpow : η ^ m = ξ ^ m * τ ^ m := by
      apply injective_dirac
      have h := congrArg ProbabilityMeasure.toMeasure hp
      change ((FrozenDataSpec.pointNoise η).map (fun t => t ^ m) : Measure Circle) =
        ((FrozenDataSpec.pointNoise τ).map (fun t => ξ ^ m * t ^ m) : Measure Circle) at h
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map] at h
      exact (Measure.map_dirac' (measurable_id.pow_const _) _).symm.trans
        (h.trans (Measure.map_dirac' (measurable_const.mul (measurable_id.pow_const _)) _))
    obtain ⟨H, hH, hf⟩ := comparisonSelfSubgroup B 0 χ w
    rw [(comparisonCoset B 0 χ ψ w v hgood ξ hξ).2]
    refine ⟨(η / τ) / ξ, ?_, mul_div_cancel ξ (η / τ)⟩
    rw [← hH, circleSubgroup_eq_roots H hf]
    change ((η / τ) / ξ) ^ ((H : Set Circle).ncard) = 1
    rw [hH]
    change ((η / τ) / ξ) ^ m = 1
    rw [div_pow, div_pow, hpow, mul_div_cancel_right, div_self']
  · rintro ⟨hgood, ht⟩
    rw [zeroTopLaw, zeroTopLaw, maskLaw_point, maskLaw_point]
    exact frozenComparison B a ℓ r ρ 0 χ ψ w v M₁ M₂ ha hw hv hb hgood hM₁ hM₂ τ η ht

private theorem multiplier_eq (χ : ModelCharacter) (w : Phase) (p : Nat.Primes) :
    LocalPairsSpec.localPhaseMultiplier χ w p = w p.val * LocalPairsSpec.localPhaseMultiplier χ 1 p := by
  by_cases hp : p.val ∈ (χ.level : ℕ).primeFactors <;>
    simp [LocalPairsSpec.localPhaseMultiplier, hp, ShiftLimits.Phase.one_eval]

private theorem adjustGoodPhase (B : Set Nat.Primes) (χ ψ : ModelCharacter) (w : Phase)
    (hw : AdmissiblePhase w) (hb : ∀ p ∈ B, w p.val = 1)
    (hχ : ∀ p ∉ B, LocalPairsSpec.localUnitCharacter χ p = LocalPairsSpec.localUnitCharacter ψ p) :
    ∃ v : Phase, AdmissiblePhase v ∧ (∀ p ∈ B, v p.val = 1) ∧
      ∀ p ∉ B, localPhasePair χ w p = localPhasePair ψ v p := by
  classical
  let P (n : ℕ) : Circle := if hp : n.Prime then
    let p : Nat.Primes := ⟨n, hp⟩
    if p ∈ B then 1 else LocalPairsSpec.localPhaseMultiplier χ w p / LocalPairsSpec.localPhaseMultiplier ψ 1 p
    else 1
  let v := ofPrimeValues P
  have he (p : Nat.Primes) : v p.val = P p.val :=
    ShiftLimits.Phase.ofPrimeValues_apply_prime P p.val p.prop
  have hval (p : Nat.Primes) :
      v p.val = if p ∈ B then 1 else LocalPairsSpec.localPhaseMultiplier χ w p / LocalPairsSpec.localPhaseMultiplier ψ 1 p := by
    rw [he]
    cases p
    simp only [P, dite_eq_left ‹_›]
  refine ⟨v, ?_, fun p hp => by rw [hval, ite_eq_left hp], ?_⟩
  · apply hw.congr_cofinite
    let s := conductorPrimes χ.level ∪ conductorPrimes ψ.level
    filter_upwards [s.finite_toSet.compl_mem_cofinite] with p hp
    suffices hh : w p.val = v p.val by simp only [ResidueSpec.principalAngle, hh]
    rw [hval]
    by_cases hbad : p ∈ B
    · rw [ite_eq_left hbad, hb p hbad]
    · have h₁ : p.val ∉ (χ.level : ℕ).primeFactors := fun h =>
        hp (Finset.mem_union_left _ (Finset.mem_subtype.mpr h))
      have h₂ : p.val ∉ (ψ.level : ℕ).primeFactors := fun h =>
        hp (Finset.mem_union_right _ (Finset.mem_subtype.mpr h))
      rw [ite_eq_right hbad]
      simp only [LocalPairsSpec.localPhaseMultiplier, h₁, h₂, ite_false,
        ShiftLimits.Phase.one_eval, div_one]
  · intro p hp
    refine Prod.ext (hχ p hp) ?_
    change LocalPairsSpec.localPhaseMultiplier χ w p = LocalPairsSpec.localPhaseMultiplier ψ v p
    rw [multiplier_eq ψ v, hval, ite_eq_right hp, div_mul_cancel]

open OrdinaryV89 (PrimeIntegers)
open TranslatedUnitsSpec LiveModulusSpec
open private crt_values_iff from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PrimitiveParts
open private add_unit red_eq_iff lift_unit from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.TranslatedUnits
open private supportedDisplacement residue_eq_of_local_eq from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteTestSufficiency

private def localCharacterAt (χ : ModelCharacter) (p : Nat.Primes) :
    DirichletCharacter ℂ (p.val ^ (χ.level : ℕ).factorization p.val) :=
  if hp : p.val ∈ (χ.level : ℕ).primeFactors then LocalPairsSpec.conductorPrimeCharacter χ ⟨p.val, hp⟩ else 1

private theorem localCharacterAt_primitive (χ : ModelCharacter) (p : Nat.Primes) :
    (localCharacterAt χ p).IsPrimitive := by
  unfold localCharacterAt
  split
  · rename_i hp
    let : NeZero (χ.level : ℕ) := ⟨χ.level.ne_zero⟩
    exact PrimitiveParts.primitiveLocalFactors _ χ.character _
      ((crt_values_iff _ _).mpr (conductorPrimeCharacterProduct χ)) χ.primitive ⟨p.val, hp⟩
  · rename_i hp
    have hzero : (χ.level : ℕ).factorization p.val = 0 := by
      exact Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
    have hpow : p.val ^ (χ.level : ℕ).factorization p.val = 1 := by rw [hzero, pow_zero]
    have aux (m : ℕ) (hm : m = 1) : (1 : DirichletCharacter ℂ m).IsPrimitive := by
      subst m
      exact DirichletCharacter.isPrimitive_one_level_one
    exact aux _ hpow

private theorem coe_localUnitCharacter (χ : ModelCharacter) (p : Nat.Primes)
    (x : (PrimeIntegers p)ˣ) :
    (LocalPairsSpec.localUnitCharacter χ p x : ℂ) = evaluate (localCharacterAt χ p) (x : PrimeIntegers p) := by
  by_cases hp : p.val ∈ (χ.level : ℕ).primeFactors
  · simp only [localCharacterAt, LocalPairsSpec.localUnitCharacter, dite_eq_left hp]
    rfl
  · rw [LocalPairsSpec.localUnitCharacter, dite_eq_right hp,
      localCharacterAt, dite_eq_right hp]
    change (1 : ℂ) = (1 : DirichletCharacter ℂ _) (PadicInt.toZModPow _ (x : PrimeIntegers p))
    exact (MulChar.one_apply (x.isUnit.map (PadicInt.toZModPow _))).symm


private theorem conductor_eq_of_local_exponents (χ ψ : ModelCharacter)
    (h : ∀ p : Nat.Primes, (χ.level : ℕ).factorization p.val = (ψ.level : ℕ).factorization p.val) :
    χ.level = ψ.level := by
  apply Subtype.ext
  have he : (χ.level : ℕ).factorization = (ψ.level : ℕ).factorization := by
    ext p
    by_cases hp : p.Prime
    · exact h ⟨p, hp⟩
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp,
        Nat.factorization_eq_zero_of_not_prime _ hp]
  exact (Nat.prod_factorization_pow_eq_self χ.level.ne_zero).symm.trans
    (he ▸ Nat.prod_factorization_pow_eq_self ψ.level.ne_zero)


private theorem goodExponent_eq {χ ψ : ModelCharacter} {p : Nat.Primes}
    (h : LocalPairsSpec.localUnitCharacter χ p = LocalPairsSpec.localUnitCharacter ψ p) :
    (χ.level : ℕ).factorization p.val = (ψ.level : ℕ).factorization p.val := by
  have he : IsTranslated (localCharacterAt χ p) (localCharacterAt ψ p) 0 1 := by
    intro y
    rw [add_zero, one_mul, ← coe_localUnitCharacter, ← coe_localUnitCharacter, h]
  exact (TranslatedUnits.classification p _ _ _ _ (localCharacterAt_primitive χ p)
    (localCharacterAt_primitive ψ p) 0 (dvd_zero _) 1 he).1.symm

private theorem reduction_one_zero_iff (z : ProfiniteInt) (p : Nat.Primes) :
    residue p.val z = 0 ↔ (p.val : PrimeIntegers p) ∣ z p := by
  have h (n : ℕ) [NeZero n] (hn : n = p.val) :
      residue n z = 0 ↔ residue p.val z = 0 := by subst n; rfl
  rw [← h _ (pow_one _), ResidueCRT.residueAtPrimePower]
  change PadicInt.toZModPow 1 (z p) = 0 ↔ _
  rw [← map_zero (PadicInt.toZModPow 1), red_eq_iff, sub_zero, pow_one]

private theorem allUnits_residue (B : Set Nat.Primes) (q : ℕ+) (z : ProfiniteInt)
    (hz : ∀ p : Nat.Primes, p ∈ B → IsUnit (z p)) :
    IsUnit (residue (liveModulus B 0 q : ℕ) z) := by
  apply (memLiveResiduesIff B 0 q z).2
  intro p hp
  exact fun he => PadicInt.irreducible_p.not_isUnit
    (isUnit_of_dvd_unit ((reduction_one_zero_iff z p).mp he)
      (hz p ((memLiveModulusPrimes ..).1 hp).1))

private theorem residuePrimeCharacter_eq_local (χ : ModelCharacter) (p : Nat.Primes)
    {L : Positive} (hd : p.val ^ (χ.level : ℕ).factorization p.val ∣ (L : ℕ))
    (z : ProfiniteInt) (hx : IsUnit (residue (L : ℕ) z))
    (y : (PrimeIntegers p)ˣ) (hy : z p = (y : PrimeIntegers p)) :
    CosetTestSpec.residuePrimeCharacter χ p (L := L) (residue _ z) = LocalPairsSpec.localUnitCharacter χ p y := by
  by_cases hp : p.val ∈ (χ.level : ℕ).primeFactors
  · apply Subtype.ext
    rw [coe_residuePrimeCharacter hp hd hx, OrdinaryV89.ProfiniteInt.residue_compatible,
      ResidueCRT.residueAtPrimePower, hy, coe_localUnitCharacter]
    simp only [localCharacterAt, dite_eq_left hp]
    rfl
  · simp [CosetTestSpec.residuePrimeCharacter, LocalPairsSpec.localUnitCharacter, hp]

private def translatedRatio (χ ψ : ModelCharacter) (p : Nat.Primes)
    (d : PrimeIntegers p) (hd : (p.val : PrimeIntegers p) ∣ d)
    (y : (PrimeIntegers p)ˣ) : Circle :=
  LocalPairsSpec.localUnitCharacter χ p y /
    LocalPairsSpec.localUnitCharacter ψ p (add_unit y.isUnit hd).unit

private theorem translatedRatio_const {χ ψ : ModelCharacter} {p : Nat.Primes}
    {d : PrimeIntegers p} (hd : (p.val : PrimeIntegers p) ∣ d) (c : Circle) :
    (∀ y, translatedRatio χ ψ p d hd y = c⁻¹) ↔
      IsTranslated (localCharacterAt χ p) (localCharacterAt ψ p) d (c : ℂ) := by
  have h (y : (PrimeIntegers p)ˣ) :
      ((LocalPairsSpec.localUnitCharacter ψ p (add_unit y.isUnit hd).unit : Circle) : ℂ) =
        evaluate (localCharacterAt ψ p) ((y : PrimeIntegers p) + d) := by
    rw [coe_localUnitCharacter, IsUnit.unit_spec]
  constructor
  · intro he y
    have h' := congrArg (fun t : Circle => ((t : Circle) : ℂ)) (div_eq_iff_eq_mul.mp (he y))
    simp only [Circle.coe_mul, Circle.coe_inv, h, coe_localUnitCharacter] at h'
    exact ((congrArg (fun z : ℂ => (c : ℂ) * z) h').trans
      (mul_inv_cancel_left₀ (Circle.coe_ne_zero c) _)).symm
  · intro he y
    apply Subtype.ext
    rw [translatedRatio, Circle.coe_div, Circle.coe_inv, h, he y, ← coe_localUnitCharacter]
    rw [mul_comm (c : ℂ), div_mul_eq_div_div, div_self (Circle.coe_ne_zero _), one_div]

private theorem liftResidueUnit (L : Positive) (x : ZMod (L : ℕ)) (hx : IsUnit x) :
    ∃ y : (p : Nat.Primes) → (PrimeIntegers p)ˣ,
      residue (L : ℕ) (fun p => (y p : PrimeIntegers p)) = x := by
  classical
  let : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  have hcop : x.val.Coprime (L : ℕ) := (ZMod.isUnit_iff_coprime ..).mp
    ((ZMod.natCast_zmod_val x).symm ▸ hx)
  have hu (p : Nat.Primes) (hp : p.val ∣ (L : ℕ)) :
      IsUnit (x.val : PrimeIntegers p) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
      (hcop.coprime_dvd_right hp).symm)
  let y (p : Nat.Primes) : (PrimeIntegers p)ˣ :=
    if hp : p.val ∣ (L : ℕ) then (hu p hp).unit else 1
  refine ⟨y, ?_⟩
  calc
    residue (L : ℕ) (fun p => (y p : PrimeIntegers p)) =
        residue (L : ℕ) (x.val : ProfiniteInt) := by
      apply residue_eq_of_local_eq
      intro p hp
      simp [y, hp]
    _ = x := (map_natCast _ _).trans (ZMod.natCast_zmod_val x)

private theorem ratio_on_local_units (B : Set Nat.Primes) (χ ψ : ModelCharacter)
    (w v : Phase) (d : ProfiniteInt) (hd : ∀ p, (p.val : PrimeIntegers p) ∣ d p)
    (y : (p : Nat.Primes) → (PrimeIntegers p)ˣ) :
    let L := comparisonModulus B 0 χ ψ
    CosetTestSpec.comparisonRatio B 0 χ ψ w v (residue (L : ℕ) d)
        (residue (L : ℕ) (fun p => (y p : PrimeIntegers p))) =
      comparisonCentre B χ ψ w v *
        ∏ p ∈ liveModulusPrimes B 0 (χ.level.lcm ψ.level), translatedRatio χ ψ p (d p) (hd p) (y p) := by
  intro L
  let z : ProfiniteInt := fun p => y p
  let Y (p : Nat.Primes) := (add_unit (y p).isUnit (hd p)).unit
  have hz : IsUnit (residue (L : ℕ) z) := allUnits_residue B _ z (fun p _ => (y p).isUnit)
  have hz' : IsUnit (residue (L : ℕ) (z + d)) :=
    allUnits_residue B _ (z + d) (fun p _ => add_unit (y p).isUnit (hd p))
  change comparisonCentre B χ ψ w v * (∏ p ∈ _, _) = _
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  change CosetTestSpec.residuePrimeCharacter χ p (L := L) (residue _ z) /
    CosetTestSpec.residuePrimeCharacter ψ p (L := L) (residue _ z + residue _ d) = _
  rw [← map_add]
  have hc : p.val ^ (χ.level : ℕ).factorization p.val ∣ (L : ℕ) :=
    primePower_dvd_liveModulus hp (Nat.dvd_lcm_left ..)
  have hd' : p.val ^ (ψ.level : ℕ).factorization p.val ∣ (L : ℕ) :=
    primePower_dvd_liveModulus hp (Nat.dvd_lcm_right ..)
  exact congrArg₂ (· / ·)
    (residuePrimeCharacter_eq_local χ p hc z hz (y p) rfl)
    (residuePrimeCharacter_eq_local ψ p hd' (z + d) hz' (Y p) (IsUnit.unit_spec _).symm)

private theorem constant_comparison_iff (B : Set Nat.Primes) (χ ψ : ModelCharacter)
    (w v : Phase) (ξ : Circle) :
    ξ ∈ CosetTestSpec.comparisonPhases B 0 χ ψ w v ↔
    ∃ (d : ProfiniteInt) (_hd : ∀ p, (p.val : PrimeIntegers p) ∣ d p),
      ∃ c : Nat.Primes → Circle,
        (∀ p ∈ liveModulusPrimes B 0 (χ.level.lcm ψ.level),
          IsTranslated (localCharacterAt χ p) (localCharacterAt ψ p) (d p) (c p : ℂ)) ∧
        ξ = comparisonCentre B χ ψ w v /
          ∏ p ∈ liveModulusPrimes B 0 (χ.level.lcm ψ.level), c p := by
  classical
  let L := comparisonModulus B 0 χ ψ
  let : NeZero (L : ℕ) := ⟨L.ne_zero⟩
  let S := liveModulusPrimes B 0 (χ.level.lcm ψ.level)
  constructor
  · rintro ⟨⟨b, Q⟩, ⟨hb, hQ, htest⟩, rfl⟩
    have hconst (n : ℤ) : Q n = Q 0 := by
      obtain ⟨A, rfl, _⟩ := (phasePolynomialExpansion 0 Q).mp hQ
      rw [binomialPhaseZero]
    obtain ⟨d, hr, _, hd₀⟩ := supportedDisplacement b hb
    have hd p := (reduction_one_zero_iff d p).mp (hd₀ p)
    let R (p : Nat.Primes) (y : (PrimeIntegers p)ˣ) := translatedRatio χ ψ p (d p) (hd p) y
    let c (p : Nat.Primes) := (R p 1)⁻¹
    have hprod (y : (p : Nat.Primes) → (PrimeIntegers p)ˣ) :
        Q 0 = comparisonCentre B χ ψ w v * ∏ p ∈ S, R p (y p) := by
      let x := residue (L : ℕ) (fun p => (y p : PrimeIntegers p))
      have hx : IsUnit x := allUnits_residue B _ _ (fun p _ => (y p).isUnit)
      let n : ℤ := x.val
      have hn : (n : ZMod (L : ℕ)) = x := (Int.cast_natCast x.val).trans (ZMod.natCast_zmod_val x)
      have h := htest n (hn.symm ▸ hx)
      change Q n = CosetTestSpec.comparisonRatio B 0 χ ψ w v b n at h
      rw [hn, ← hr] at h
      exact (hconst n).symm.trans (h.trans (ratio_on_local_units B χ ψ w v d hd y))
    refine ⟨d, hd, c, ?_, ?_⟩
    · intro p hp
      apply (translatedRatio_const (hd p) (c p)).mp
      intro y
      let y' := Function.update (fun q : Nat.Primes => (1 : (PrimeIntegers q)ˣ)) p y
      have he := mul_left_cancel ((hprod y').symm.trans (hprod (fun _ => 1)))
      rw [← Finset.mul_prod_erase S (fun q => R q (y' q)) hp,
        ← Finset.mul_prod_erase S (fun q => R q 1) hp] at he
      have htail : (∏ q ∈ S.erase p, R q (y' q)) = ∏ q ∈ S.erase p, R q 1 := by
        apply Finset.prod_congr rfl
        intro q hq
        simp [y', (Finset.mem_erase.mp hq).1]
      rw [htail] at he
      simpa [y', c, R] using mul_right_cancel he
    · change Q 0 = comparisonCentre B χ ψ w v / ∏ p ∈ S, c p
      rw [hprod (fun _ => 1), div_eq_mul_inv, ← Finset.prod_inv_distrib]
      simp [c]
  · rintro ⟨d, hd, c, hc, hξ⟩
    let b := residue (L : ℕ) d
    have hb : IsAllowedDisplacement L b := by
      intro p hp
      rw [← ZMod.castHom_apply (h := hp), OrdinaryV89.ProfiniteInt.residue_compatible]
      exact (reduction_one_zero_iff d p).mpr (hd p)
    refine ⟨⟨b, fun _ => ξ⟩, ⟨hb, ?_, ?_⟩, rfl⟩
    · change (fun _ : ℤ => ξ / ξ) = 1
      funext n
      exact div_self' ξ
    · intro n hn
      obtain ⟨y, hy⟩ := liftResidueUnit L (n : ZMod (L : ℕ)) hn
      change ξ = CosetTestSpec.comparisonRatio B 0 χ ψ w v (residue _ d) n
      rw [← hy, ratio_on_local_units B χ ψ w v d hd y, hξ, div_eq_mul_inv,
        ← Finset.prod_inv_distrib]
      congr 1
      apply Finset.prod_congr rfl
      intro p hp
      exact ((translatedRatio_const (hd p) (c p)).mpr (hc p hp) (y p)).symm

private def primeOfFactor {q : Positive} (p : (q : ℕ).primeFactors) : Nat.Primes :=
  ⟨p.val, Nat.prime_of_mem_primeFactors p.prop⟩

private theorem product_of_bad_constants (B : Set Nat.Primes) (q : Positive)
    (c : Nat.Primes → Circle)
    (h₁ : ∀ p, p ∉ B → c p = 1)
    (h₂ : ∀ p, p.val ∉ (q : ℕ).primeFactors → c p = 1) :
    (∏ p ∈ liveModulusPrimes B 0 q, c p) =
      ∏ p : (q : ℕ).primeFactors, c (primeOfFactor p) := by
  classical
  let A := (conductorPrimes q).filter (· ∈ B)
  have hsub : A ⊆ liveModulusPrimes B 0 q := by
    intro p hp
    exact (memLiveModulusPrimes ..).2 ⟨(Finset.mem_filter.mp hp).2,
      Or.inl ((mem_conductorPrimes ..).mp (Finset.mem_filter.mp hp).1)⟩
  rw [← Finset.prod_subset hsub (fun p hp hpa => h₂ p (fun h =>
    hpa (Finset.mem_filter.mpr ⟨Finset.mem_subtype.mpr h, ((memLiveModulusPrimes ..).mp hp).1⟩)))]
  have hfull : (∏ p ∈ A, c p) = ∏ p ∈ conductorPrimes q, c p :=
    Finset.prod_subset (Finset.filter_subset _ _) (fun p hp hpa =>
      h₁ p (fun h => hpa (Finset.mem_filter.mpr ⟨hp, h⟩)))
  rw [hfull]
  symm
  change (∏ p ∈ ((q : ℕ).primeFactors).attach, c (primeOfFactor p)) = _
  apply Finset.prod_bij (fun p _ => primeOfFactor p)
  · intro p _
    exact Finset.mem_subtype.mpr p.prop
  · intro p _ r _ eq
    exact Subtype.ext (congrArg (fun t : Nat.Primes => t.val) eq)
  · intro p hp
    exact ⟨⟨p.val, Finset.mem_subtype.mp hp⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
  · intros
    rfl


private theorem localCharacterAt_factor (χ : ModelCharacter)
    (p : ((χ.level : ℕ).primeFactors)) :
    localCharacterAt χ (primeOfFactor p) = LocalPairsSpec.conductorPrimeCharacter χ p := by
  unfold localCharacterAt
  exact dite_eq_left p.prop

private theorem localFactor_eq_of_good {χ : ModelCharacter}
    {ψ : DirichletCharacter ℂ (χ.level : ℕ)} (hψ : ψ.IsPrimitive)
    {p : ((χ.level : ℕ).primeFactors)}
    (hp : LocalPairsSpec.localUnitCharacter χ (primeOfFactor p) =
      LocalPairsSpec.localUnitCharacter ⟨χ.level, ψ, hψ⟩ (primeOfFactor p)) :
    LocalPairsSpec.conductorPrimeCharacter χ p = LocalPairsSpec.conductorPrimeCharacter ⟨χ.level, ψ, hψ⟩ p := by
  ext u
  obtain ⟨x, hx⟩ := lift_unit (p := primeOfFactor p) u
  have h := congrArg (fun f : (PrimeIntegers (primeOfFactor p))ˣ →* Circle =>
    (f x : ℂ)) hp
  rw [coe_localUnitCharacter, coe_localUnitCharacter, localCharacterAt_factor χ p,
    localCharacterAt_factor (⟨χ.level, ψ, hψ⟩ : ModelCharacter) p] at h
  unfold evaluate at h
  rw [← hx]
  exact h


private theorem classifiedComparison (B : Set Nat.Primes) (χ ψ : ModelCharacter)
    (w v : Phase) (ξ : Circle)
    (hg : ∀ p ∉ B, localPhasePair χ w p = localPhasePair ψ v p)
    (hξ : ξ ∈ CosetTestSpec.comparisonPhases B 0 χ ψ w v) :
    ∃ c : Circle, c ∈ dyadicRotationGroup χ.level B ∧
      ξ = comparisonCentre B χ ψ w v / c := by
  classical
  obtain ⟨d, hd, c, hlocal, hval⟩ := (constant_comparison_iff B χ ψ w v ξ).mp hξ
  have hlevel : χ.level = ψ.level := by
    apply conductor_eq_of_local_exponents
    intro p
    by_cases hB : p ∈ B
    · by_cases hS : p ∈ liveModulusPrimes B 0 (χ.level.lcm ψ.level)
      · exact (TranslatedUnits.classification p _ _ _ _ (localCharacterAt_primitive χ p)
          (localCharacterAt_primitive ψ p) _ (hd p) _ (hlocal p hS)).1.symm
      · have ho : ¬ p.val ∣ (χ.level.lcm ψ.level : ℕ) :=
          fun h => hS ((memLiveModulusPrimes ..).mpr ⟨hB, Or.inl h⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd (fun h => ho (h.trans (Nat.dvd_lcm_left ..))),
          Nat.factorization_eq_zero_of_not_dvd (fun h => ho (h.trans (Nat.dvd_lcm_right ..)))]
    · exact goodExponent_eq (congrArg Prod.fst (hg p hB))
  obtain ⟨q, ψ, hψ⟩ := ψ
  change χ.level = q at hlevel
  subst q
  have hlcm : χ.level.lcm χ.level = χ.level := Subtype.ext (Nat.lcm_self _)
  simp only [hlcm] at hlocal hval
  let C (p : Nat.Primes) := if p ∈ B ∧ p.val ∈ (χ.level : ℕ).primeFactors then c p else 1
  have he (p) (hp : p ∈ liveModulusPrimes B 0 χ.level) : c p = C p := by
    have hb := ((memLiveModulusPrimes ..).mp hp).1
    by_cases hq : p.val ∈ (χ.level : ℕ).primeFactors
    · simp only [C, hb, hq, and_self, ite_true]
    · have h := ((translatedRatio_const (hd p) (c p)).mpr (hlocal p hp)) 1
      have hc : c p = 1 := inv_eq_one.mp (by
        simpa [translatedRatio, LocalPairsSpec.localUnitCharacter, hq] using h.symm)
      simp only [C, hq, and_false, ite_false, hc]
  let ζ := ∏ p : (χ.level : ℕ).primeFactors, C (primeOfFactor p)
  refine ⟨ζ, ?_, ?_⟩
  · apply (DyadicImage.badPrimeProducts χ.level B (LocalPairsSpec.conductorPrimeCharacter χ)
      (fun p => by simpa [localCharacterAt, primeOfFactor, p.prop] using
        localCharacterAt_primitive χ (primeOfFactor p)) ζ).mp
    refine ⟨LocalPairsSpec.conductorPrimeCharacter ⟨χ.level, ψ, hψ⟩, fun p => C (primeOfFactor p),
      fun p => ?_, fun p => ?_, rfl⟩
    · simpa [localCharacterAt, primeOfFactor, p.prop] using
        localCharacterAt_primitive ⟨χ.level, ψ, hψ⟩ (primeOfFactor p)
    · change (if primeOfFactor p ∈ B then _ else _)
      by_cases hb : primeOfFactor p ∈ B
      · rw [ite_eq_left hb]
        have hp := (memLiveModulusPrimes B 0 χ.level (primeOfFactor p)).mpr
          ⟨hb, Or.inl (Nat.dvd_of_mem_primeFactors p.prop)⟩
        refine ⟨d _, hd _, ?_⟩
        have hh := hlocal _ hp
        rw [localCharacterAt_factor χ p,
          localCharacterAt_factor (⟨χ.level, ψ, hψ⟩ : ModelCharacter) p] at hh
        have hC : C (primeOfFactor p) = c (primeOfFactor p) := ite_eq_left ⟨hb, p.prop⟩
        change IsTranslated (p := primeOfFactor p) (LocalPairsSpec.conductorPrimeCharacter χ p)
          (LocalPairsSpec.conductorPrimeCharacter ⟨χ.level, ψ, hψ⟩ p)
          (d (primeOfFactor p)) (C (primeOfFactor p) : ℂ)
        rw [hC]
        exact hh
      · rw [ite_eq_right hb]
        exact ⟨(localFactor_eq_of_good hψ (congrArg Prod.fst (hg _ hb))).symm,
          ite_eq_right (fun h => hb h.1)⟩
  · rw [hval, show ζ = ∏ p ∈ liveModulusPrimes B 0 χ.level, c p from
      (Finset.prod_congr rfl he).trans
        (product_of_bad_constants B χ.level C (fun p hp => by simp only [C, hp, false_and, ite_false])
          (fun p hp => by simp only [C, hp, and_false, ite_false])) |>.symm]

private theorem assembleComparison (B : Set Nat.Primes) (χ : ModelCharacter)
    (w : Phase) (hw : AdmissiblePhase w) (hb : ∀ p ∈ B, w p.val = 1)
    (c : Circle) (hc : c ∈ dyadicRotationGroup χ.level B) :
    ∃ (ψ : ModelCharacter) (v : Phase), AdmissiblePhase v ∧
      (∀ p ∈ B, v p.val = 1) ∧
      (∀ p ∉ B, localPhasePair χ w p = localPhasePair ψ v p) ∧
      comparisonCentre B χ ψ w v / c ∈ CosetTestSpec.comparisonPhases B 0 χ ψ w v := by
  classical
  let q := χ.level
  let : NeZero (q : ℕ) := ⟨q.ne_zero⟩
  obtain ⟨φ, C, hφ, hlocal, hC⟩ := (DyadicImage.badPrimeProducts q B (LocalPairsSpec.conductorPrimeCharacter χ)
    (fun p => by simpa [localCharacterAt, primeOfFactor, p.prop] using
      localCharacterAt_primitive χ (primeOfFactor p)) c).mpr hc
  obtain ⟨θ, hθ, he⟩ := DyadicImage.assemblePrimitive (q : ℕ) φ hφ
  let ψ : ModelCharacter := ⟨q, θ, hθ⟩
  have hfactor : LocalPairsSpec.conductorPrimeCharacter ψ = φ := by
    obtain ⟨_, _, hu⟩ := PrimitiveParts.primePowerFactors (q : ℕ) θ
    exact (hu _ ((crt_values_iff _ _).mpr (conductorPrimeCharacterProduct ψ))).trans
      (hu _ he).symm
  have hgood (p : Nat.Primes) (hp : p ∉ B) :
      LocalPairsSpec.localUnitCharacter χ p = LocalPairsSpec.localUnitCharacter ψ p := by
    by_cases hq : p.val ∈ (q : ℕ).primeFactors
    · have h := hlocal ⟨p.val, hq⟩
      change (if p ∈ B then _ else _) at h
      rw [ite_eq_right hp] at h
      have hq' : p.val ∈ (ψ.level : ℕ).primeFactors := hq
      have hq'' : p.val ∈ (χ.level : ℕ).primeFactors := hq
      simp only [LocalPairsSpec.localUnitCharacter, dite_eq_left hq', dite_eq_left hq'', hfactor, h.1]
      rfl
    · have hq' : p.val ∉ (ψ.level : ℕ).primeFactors := hq
      have hq'' : p.val ∉ (χ.level : ℕ).primeFactors := hq
      simp only [LocalPairsSpec.localUnitCharacter, dite_eq_right hq', dite_eq_right hq'']
  obtain ⟨v, hv, hvb, hpair⟩ := adjustGoodPhase B χ ψ w hw hb hgood
  refine ⟨ψ, v, hv, hvb, hpair, (constant_comparison_iff B χ ψ w v _).mpr ?_⟩
  let c' (p : Nat.Primes) := if hp : p.val ∈ (q : ℕ).primeFactors then C ⟨p.val, hp⟩ else 1
  have hchoose (p : Nat.Primes) : ∃ d : PrimeIntegers p, (p.val : PrimeIntegers p) ∣ d ∧
      (p ∈ B → IsTranslated (localCharacterAt χ p) (localCharacterAt ψ p) d (c' p : ℂ)) := by
    by_cases hp : p.val ∈ (q : ℕ).primeFactors
    · by_cases hb' : p ∈ B
      · have h := hlocal ⟨p.val, hp⟩
        change (if p ∈ B then _ else _) at h
        rw [ite_eq_left hb'] at h
        obtain ⟨d, hd, he⟩ := h
        exact ⟨d, hd, fun _ => by
          have hq' : p.val ∈ (ψ.level : ℕ).primeFactors := hp
          have hq'' : p.val ∈ (χ.level : ℕ).primeFactors := hp
          simpa only [localCharacterAt, c', dite_eq_left hp, dite_eq_left hq',
            dite_eq_left hq'', hfactor] using he⟩
      · exact ⟨0, dvd_zero _, fun h => False.elim (hb' h)⟩
    · refine ⟨0, dvd_zero _, fun _ y => ?_⟩
      have hq' : p.val ∉ (ψ.level : ℕ).primeFactors := hp
      have hq'' : p.val ∉ (χ.level : ℕ).primeFactors := hp
      simp only [localCharacterAt, c', dite_eq_right hp, dite_eq_right hq',
        dite_eq_right hq'', add_zero, Circle.coe_one, one_mul]
  choose d hd ht using hchoose
  refine ⟨d, hd, c', fun p hp => ht p ((memLiveModulusPrimes ..).mp hp).1, ?_⟩
  have hlcm : χ.level.lcm ψ.level = q := Subtype.ext (Nat.lcm_self _)
  rw [hlcm, product_of_bad_constants B q c' (fun p hp => ?_) (fun p hp => by simp only [c', dite_eq_right hp])]
  · congr 1
    rw [← hC]
    apply Finset.prod_congr rfl
    intro p _
    simp only [c', primeOfFactor, dite_eq_left p.prop]
  · by_cases hq : p.val ∈ (q : ℕ).primeFactors
    · have h := hlocal ⟨p.val, hq⟩
      change (if p ∈ B then _ else _) at h
      rw [ite_eq_right hp] at h
      simpa only [c', dite_eq_left hq] using h.2
    · simp only [c', dite_eq_right hq]

theorem frozenCentres : frozenCentresStatement := by
  intro B a ℓ r χ w ha hw hb τ
  constructor
  · rintro ⟨ψ, v, η, ⟨_, hv, hcluster, hvb⟩, he⟩
    have hcl : η ∈ frozenCentreCluster B a ℓ v := by
      change (ℓ, η) ∈ cutoffClusterSet (fun N => (radialCentre B a N, centreRotation v N))
      obtain ⟨N, hN, h⟩ := hcluster
      refine ⟨N, hN, ?_⟩
      change Tendsto (fun j => (radialCentre B a (N j), fixedPhaseCentre v 0 (N j)))
        atTop (𝓝 (ℓ, η)) at h
      simpa only [fixedPhaseCentre_zero] using h
    have hbad (p : Nat.Primes) (hp : p ∈ B) : w p.val = 1 ∧ v p.val = 1 :=
      ⟨hb p hp, hvb p hp⟩
    obtain ⟨hgood, hratio⟩ := (fixedComparison B a ℓ r χ ψ w v τ η ha hw hv hbad).mp he
    obtain ⟨c, hc, hη⟩ := classifiedComparison B χ ψ w v (η / τ) hgood hratio
    obtain ⟨ζ, hζ, heq⟩ := ((centreTransport B a ℓ χ ψ w v hbad hgood).2 η).mp hcl
    refine ⟨c, ζ, hc, hζ, ?_⟩
    rw [heq] at hη
    have h := (div_eq_iff_eq_mul.mp hη).symm
    have h' : comparisonCentre B χ ψ w v * ζ * c =
        comparisonCentre B χ ψ w v * τ := by
      calc
        _ = (comparisonCentre B χ ψ w v / c * τ) * c := congrArg (· * c) h.symm
        _ = _ := by rw [mul_right_comm, div_mul_cancel]
    exact (mul_left_cancel (by rw [mul_assoc] at h'; exact h')).symm.trans (mul_comm ζ c)
  · rintro ⟨c, ζ, hc, hζ, rfl⟩
    obtain ⟨ψ, v, hv, hvb, hgood, hratio⟩ := assembleComparison B χ w hw hb c hc
    have hbad (p : Nat.Primes) (hp : p ∈ B) : w p.val = 1 ∧ v p.val = 1 :=
      ⟨hb p hp, hvb p hp⟩
    let η := comparisonCentre B χ ψ w v * ζ
    have hcl : η ∈ frozenCentreCluster B a ℓ v :=
      ((centreTransport B a ℓ χ ψ w v hbad hgood).2 η).mpr ⟨ζ, hζ, rfl⟩
    refine ⟨ψ, v, η, ⟨ha, hv, ?_, hvb⟩,
      (fixedComparison B a ℓ r χ ψ w v (c * ζ) η ha hw hv hbad).mpr ⟨hgood, ?_⟩⟩
    · change (ℓ, η) ∈ cutoffClusterSet (fun N => (radialCentre B a N, centreRotation v N)) at hcl
      obtain ⟨N, hN, h⟩ := hcl
      refine ⟨N, hN, ?_⟩
      change Tendsto (fun j => (radialCentre B a (N j), fixedPhaseCentre v 0 (N j)))
        atTop (𝓝 (ℓ, η))
      simpa only [fixedPhaseCentre_zero]
    · convert hratio using 1
      dsimp [η]
      exact mul_div_mul_right_eq_div _ _ _

/-- Realize a permitted frozen label by one completely multiplicative function
with the original prime radii and zero set. -/
theorem realizeFrozenCentre (B : Set Nat.Primes) (a : RadialLogWeights B) (ℓ : ℝ)
    (r : Positive) (χ : ModelCharacter) (w : Phase)
    (ha : AdmissibleRadial B a) (hw : AdmissiblePhase w) (hb : ∀ p ∈ B, w p.val = 1)
    (τ c ζ : Circle) (hc : c ∈ dyadicRotationGroup χ.level B)
    (hζ : ζ ∈ frozenCentreCluster B a ℓ w) (hτ : τ = c * ζ) :
    ∃ (f : Positive → ℂ) (N : ℕ → Positive), IsCompletelyMultiplicative f ∧
      HasRadialData (fun n => ‖f n‖) B a ∧
      IsOrdinaryShiftLimitAlong f N (frozenComplexLaw B a ℓ r χ w 0 τ (pointNoise 1)) := by
  obtain ⟨ψ, v, η, ⟨_, hv, ⟨N, hN, hpair⟩, hvb⟩, he⟩ :=
    (frozenCentres B a ℓ r χ w ha hw hb τ).mpr ⟨c, ζ, hc, hζ, hτ⟩
  have hlim : Tendsto (fun j => (radialCentre B a (N j), centreRotation v (N j)))
      atTop (𝓝 (ℓ, η)) := by
    change Tendsto (fun j => (radialCentre B a (N j), fixedPhaseCentre v 0 (N j)))
      atTop (𝓝 (ℓ, η)) at hpair
    simpa only [fixedPhaseCentre_zero] using hpair
  obtain ⟨f, hf, hdata, hlim⟩ := realizeFixedZero B a ℓ r ψ v η N ha hv hvb hN hlim
  refine ⟨f, N, hf, hdata, ?_⟩
  change IsOrdinaryShiftLimitAlong f N
    (FrozenDataSpec.frozenComplexLaw B a ℓ r χ w 0 τ (FrozenDataSpec.pointNoise 1))
  rw [he]
  exact hlim

end
end ComplexShiftLimits.FrozenCentres
