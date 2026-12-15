import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingMove
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingExchange
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingForceCost
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSingle
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSlots
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPairGain
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMarkChange
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingExchange
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingForceCost
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSingle
open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace OrdinaryV89.CodingMove

open CodingModelSpec CodingObservableSpec CodingSeedSpec CodingScaleSpec
  CodingDrawsSpec CodingPairDataSpec CodingRiskSpec CodingRiskCopiesSpec
  CodingVersionsSpec CodingExchangeSpec

noncomputable section

universe v
variable {Ω : Type v} [mΩ : MeasurableSpace Ω] {P Q : PrefixModel Ω}
  {O : Observable P} {O' : Observable Q} {η : ℝ}
  {H : ℕ} {C D : ℝ}

private theorem normalizedPrefix (s : Seed O η)
    (R : Rescales P Q s.T₀.val s.T₀.property) : Q.M unitCutoff = P.M s.T₀ := by
  rw [R.prefix_law]
  congr 1
  apply Subtype.ext
  simp [scaledCutoff, unitCutoff]

private def windowSeed (s : Seed O η) (R : Rescales P Q s.T₀.val s.T₀.property)
    (hl : ∀ i, letter O' i = letter O i) : WindowSeed O' η where
  eta_pos := s.eta_pos
  π₀ := s.π₀
  primes := s.primes
  divisor_primes := s.divisor_primes
  F₀ := s.F₀
  primes_le := s.primes_le
  wIn := s.wIn
  M₀ := s.M₀
  M₀_ge_one := s.M₀_ge_one
  weight_bounds := s.weight_bounds
  n := s.n
  n_pos := s.n_pos
  alphabetSize := s.alphabetSize
  message := s.message
  message_readable := by
    rw [R.completed]
    intro B hB
    obtain ⟨A, hA, hAB⟩ := s.message_readable hB
    exact ⟨A, hA, R.ae_reference.symm ▸ hAB⟩
  Y := s.Y
  decoder_readable := by
    unfold decoderInformation
    rw [R.low_prime]
    intro B hB
    obtain ⟨A, hA, hAB⟩ := s.decoder_readable hB
    exact ⟨A, hA, R.ae_reference.symm ▸ hAB⟩
  word_bound := s.word_bound
  error_le := by
    have hw : word O' s.n = word O s.n := by
      funext x i
      exact congrFun (hl _) x
    simpa only [weightedError, PrefixData.expectation, show Q.M CodingRecenterSpec.unitCutoff = P.M s.T₀ from normalizedPrefix s R, R.residue, hw]
      using s.error_le

private theorem messageEntropyAux (μ ν : Measure Ω) (m m' G G' : MeasurableSpace Ω)
    (hμ : μ = ν) (hm : m = m') (hG : G = G') {k : ℕ} (f : Ω → Fin k) :
    @ApEntropyDefsSpec.conditionalEntropyReal (Fin k) Ω m
      (@Measure.map Ω Ω (inferInstanceAs (MeasurableSpace (@NullMeasurableSpace Ω mΩ μ)))
        m id μ.completion) G f =
    @ApEntropyDefsSpec.conditionalEntropyReal (Fin k) Ω m'
      (@Measure.map Ω Ω (inferInstanceAs (MeasurableSpace (@NullMeasurableSpace Ω mΩ ν)))
        m' id ν.completion) G' f := by
  subst ν m' G'
  rfl

private theorem windowSeed_entropy (s : Seed O η)
    (R : Rescales P Q s.T₀.val s.T₀.property) (hl : ∀ i, letter O' i = letter O i) :
    let a := windowSeed s R hl
    a.M₀ * (a.K₀ + 1) / (a.n : ℝ) ≤ η := by
  have he := messageEntropyAux _ _ _ _ _ _ (normalizedPrefix s R) R.completed
    (R.low_prime s.F₀) s.message
  change messageEntropy Q.toPrefixData unitCutoff s.F₀ s.message =
    messageEntropy P.toPrefixData s.T₀ s.F₀ s.message at he
  change s.M₀ * (messageEntropy Q.toPrefixData unitCutoff s.F₀ s.message + 1) /
    (s.n : ℝ) ≤ η
  rw [he]
  exact s.entropy_le

private def gainTest (H : ℕ) (C : ℝ) (b : ℕ) :
    (pool H C → WithTop ℤ) → Set.Icc (0 : ℝ) 1 := by
  classical
  intro v
  let z : ProfiniteInt := if h : ∃ y : ProfiniteInt,
      ∀ p : PoolPrime H C, CodingWeightSpec.valuation p.val y = v p
    then h.choose else 0
  exact ⟨CodingPairGainSpec.boundedGainWeight H C b z,
    (CodingPairGain.gainPointwise H C b).2.1 z⟩

private theorem residueTest_gain (H : ℕ) (C : ℝ) (b : ℕ) :
    residueTest H C (gainTest H C b) = CodingPairGainSpec.boundedGainWeight H C b := by
  classical
  funext z
  unfold residueTest gainTest
  dsimp only
  have h : ∃ y : ProfiniteInt, ∀ p : PoolPrime H C,
      CodingWeightSpec.valuation p.val y = CodingWeightSpec.valuation p.val z :=
    ⟨z, fun _ => rfl⟩
  rw [dite_eq_left h]
  exact CodingPairGain.boundedGainWeight_eq_of_valuation H C b
    (fun p hp => h.choose_spec ⟨p, hp⟩)

private theorem walk_arithmetic {c₃ h h' mid next gain loss cost δ η : ℝ}
    (hmid : mid ≤ h) (hnext : next ≤ h) (hgap : 0 ≤ h - h')
    (hgap₁ : h - h' ≤ 1 / 2) (hη : 0 < η) (hδ : 0 < δ)
    (hc₃ : 0 < c₃)
    (hlower : c₃ * (h - h') - (4 * Real.sqrt η + δ) ≤ gain)
    (hcompare : gain ≤ loss + cost)
    (hloss : loss ≤ (h - mid) + 2 * (mid - next) + δ)
    (hcost : cost ≤ 12 * η + δ) :
    let c := min (1 / 2) (c₃ / 2)
    next ≤ (1 - c) * h + c * h' + 8 * Real.sqrt η + 2 * δ := by
  dsimp only
  let c : ℝ := min (1 / 2) (c₃ / 2)
  change next ≤ (1 - c) * h + c * h' + 8 * Real.sqrt η + 2 * δ
  have hc₁ : c ≤ 1 / 2 := min_le_left _ _
  have hc₂ : c ≤ c₃ / 2 := min_le_right _ _
  have hc₀ : 0 ≤ c := le_min (by norm_num) (by positivity)
  have hs := Real.sqrt_nonneg η
  have hsq := Real.sq_sqrt hη.le
  by_cases hη₁ : η ≤ 1
  · have hs₁ : Real.sqrt η ≤ 1 := by nlinarith
    have hηs : η ≤ Real.sqrt η := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs₁)]
    have hmul := mul_le_mul_of_nonneg_right hc₂ hgap
    linarith
  · have hs₁ : 1 ≤ Real.sqrt η := by nlinarith
    have hmul := mul_le_mul hc₁ hgap₁ hgap (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith

private theorem interval_gap {f : ℝ → ℝ} (hm : Monotone f) {t : ℝ} (ht : 0 ≤ t) :
    let l := max (t - 1 / 2) 0
    (∫ s in (0 : ℝ)..max t 0, f s) - (∫ s in (0 : ℝ)..l, f s) =
      ∫ s in l..t, f s := by
  dsimp only
  rw [max_eq_left ht]
  linarith [intervalIntegral.integral_add_adjacent_intervals
    (hm.intervalIntegrable (μ := volume) (a := 0) (b := max (t - 1 / 2) 0))
    (hm.intervalIntegrable (μ := volume) (a := max (t - 1 / 2) 0) (b := t))]

open private measurable_from_finset from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions
open private prefix_map_residue from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPairData

set_option maxHeartbeats 1000000 in
private theorem risk_representative (O : Observable P) (H : ℕ) (C : ℝ) :
    ∃ F : Ω × Marks H C × ℝ × ℝ → ℝ, Measurable F ∧
      (∀ y, F y ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ᵐ y ∂P.toPrefixData.reference, ∀ (w : Marks H C) ξ s,
        F (y, w, ξ, s) = risk O H C w y ξ s := by
  classical
  have hfin (A : Finset ℤ) : Measurable[initial P H] (finiteRisk O H 0 A) :=
    stronglyMeasurable_condExp.measurable
  choose g hg he using fun A => CodingModel.borel_version P.toPrefixData
    (CodingModel.information_le_completed P.toPrefixData (H : ℝ))
    (show P.toPrefixData.Readable (initial P H) (finiteRisk O H 0 A) from
      (hfin A).eventuallyMeasurable)
  let X := Ω × Marks H C × ℝ × ℝ
  let ixs (x : X) := revealedIndices P H C x.2.1 x.1 x.2.2.1 x.2.2.2
  have hi : Measurable ixs := by
    apply measurable_finset_iff.mpr
    intro i
    have ht : Measurable (fun x : X => x.2.2.2) := measurable_snd.snd.snd
    let k : X → Marks H C × ProfiniteInt := fun x => (x.2.1, P.z x.1 + (i : ProfiniteInt))
    have hk₁ : Measurable (fun x : X => x.2.1) := measurable_snd.fst
    have hk₂ : Measurable (fun x : X => P.z x.1 + (i : ProfiniteInt)) :=
      (P.measurable_z.comp measurable_fst).add_const _
    have hk : Measurable k := hk₁.prodMk hk₂
    have hscore : Measurable (fun x : X => positionScore P H C x.2.1 x.1 i) := by
      change Measurable ((fun x : Marks H C × ProfiniteInt => score H C x.1 x.2) ∘ k)
      exact (CodingDraws.measurable_score H C).comp hk
    have hu : Measurable (fun x : X => (H : ℝ) * P.u x.1) :=
      (P.measurable_u.comp measurable_fst).const_mul _
    have hx : Measurable (fun x : X => x.2.2.1) := measurable_snd.snd.fst
    have heq : (fun x : X => i ∈ ixs x) = (fun x : X =>
        (-((H : ℝ) * P.u x.1) * x.2.2.1 ≤ (i : ℝ) ∧
          (i : ℝ) < (H : ℝ) * P.u x.1 * (1 - x.2.2.1)) ∧
        x.2.2.2 ≤ positionScore P H C x.2.1 x.1 i) := by
      funext x
      exact propext (Finset.mem_filter.trans
        (and_congr (CodingRisk.mem_window P H x.1 x.2.2.1 i) Iff.rfl))
    rw [heq]
    exact (((hu.neg.mul hx).le' measurable_const).and
      (measurable_const.lt (hu.mul (measurable_const.sub hx)))).and (ht.le' hscore)
  let F (x : X) := max 0 (min 1 (g (ixs x) x.1))
  have hF : Measurable (fun x : X => g (ixs x) x.1) :=
    measurable_from_finset _ hi _ (fun A => (hg A).comp measurable_fst)
  refine ⟨F, measurable_const.max (measurable_const.min hF), ?_, ?_⟩
  · intro x
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · filter_upwards [ae_all_iff.mpr he, CodingVersions.riskComparisons O H] with y hy hy'
    intro w ξ s
    have hb := (hy' 0).1 (ixs (y, w, ξ, s))
    change max 0 (min 1 (g (ixs (y, w, ξ, s)) y)) = finiteRisk O H 0 (ixs (y, w, ξ, s)) y
    rw [← hy, min_eq_right hb.2, max_eq_right hb.1]

private theorem integral_gap_test (s : WindowSeed O η) (b d : ℕ+)
    (w : Marks H C) {t : ℝ} (ht : 0 ≤ t)
    {q : (pool H C → WithTop ℤ) → Set.Icc (0 : ℝ) 1}
    (hq : Measurable (residueTest H C q)) {E : ℝ} (hE : 0 ≤ E)
    (h : ∀ s', |integralRisk s H C (b * d) w s' (residueTest H C q)| ≤ E) :
    let W := residueTest H C q
    let a := ∫ z, W z ∂ProfiniteInt.haar
    |∫ x : Ω × ℝ, s.rho (P.z x.1) * (W (P.z x.1) - a) *
      (dilatedRisk O H C b d w x.1 x.2 t -
        dilatedRisk O H C b d w x.1 x.2 (t - 1 / 2))
      ∂((P.M unitCutoff).prod offsetLaw)| ≤ E / 2 := by
  dsimp only
  let μ := (P.M unitCutoff).prod offsetLaw
  let l := max (t - 1 / 2) 0
  let W := residueTest H C q
  let a := ∫ z, W z ∂ProfiniteInt.haar
  let k (x : Ω × ℝ) := s.rho (P.z x.1) * (W (P.z x.1) - a)
  haveI := P.toPrefixData.probability unitCutoff
  haveI := CodingRisk.offsetLaw_probability
  haveI : IsFiniteMeasure (volume.restrict (Set.Ioc l t)) := Real.isFiniteMeasure_restrict_Ioc _ _
  have hk : Measurable k :=
    ((CodingWeight.measurable_weight s.π₀ s.wIn).comp (P.measurable_z.comp measurable_fst)).mul
      ((hq.comp (P.measurable_z.comp measurable_fst)).sub measurable_const)
  have hW (z : ProfiniteInt) : W z ∈ Set.Icc (0 : ℝ) 1 := (q _).property
  have hWi : Integrable W ProfiniteInt.haar :=
    (integrable_const (1 : ℝ)).mono' hq.aestronglyMeasurable
      (ae_of_all _ fun z => by simpa [Real.norm_of_nonneg (hW z).1] using (hW z).2)
  have ha : a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨integral_nonneg (fun z => (hW z).1),
      by simpa using integral_mono hWi (integrable_const (1 : ℝ)) (fun z => (hW z).2)⟩
  have hkb (x : Ω × ℝ) : ‖k x‖ ≤ s.M₀ := by
    unfold k
    rw [norm_mul, Real.norm_of_nonneg (s.weight_bounds (P.z x.1)).1]
    have hdiff : ‖W (P.z x.1) - a‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hW (P.z x.1)).1, (hW (P.z x.1)).2, ha.1, ha.2]
    exact (mul_le_of_le_one_right (s.weight_bounds (P.z x.1)).1 hdiff).trans
      (s.weight_bounds (P.z x.1)).2
  obtain ⟨F, hF, hFb, hFe⟩ := risk_representative O H C
  let G (x : Ω × ℝ) (r : ℝ) := F (P.D (b * d) x.1, w, x.2, r)
  have hG : Measurable (Function.uncurry G) := hF.comp
    ((((P.measurable_D _).comp measurable_fst.fst).prodMk
      (measurable_const.prodMk (measurable_fst.snd.prodMk measurable_snd))))
  have hGae : ∀ᵐ x ∂μ, ∀ r, G x r = risk O H C w (P.D (b * d) x.1) x.2 r :=
    Measure.quasiMeasurePreserving_fst.ae
      ((CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff).ae_le
        ((CodingObservable.dilation_nonsingular P (b * d)).ae hFe)) |>.mono
          (fun x hx r => hx w x.2 r)
  have hmon : ∀ᵐ x ∂μ, Monotone (risk O H C w (P.D (b * d) x.1) x.2) ∧
      ∀ r, risk O H C w (P.D (b * d) x.1) x.2 r ∈ Set.Icc (0 : ℝ) 1 := by
    have h₁ := (CodingObservable.dilation_nonsingular P (b * d)).ae
      (CodingVersions.riskComparisons O H)
    have h₂ := (CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff).ae_le h₁
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := offsetLaw)).ae h₂] with x hx
    exact ⟨((hx 0).2.2.2.2 C w w x.2).1, fun r => (hx 0).1 _⟩
  have hGi : Integrable (Function.uncurry fun x r => k x * G x r)
      (μ.prod (volume.restrict (Set.Ioc l t))) := by
    apply (integrable_const s.M₀).mono' ((hk.comp measurable_fst).mul hG).aestronglyMeasurable
    exact ae_of_all _ fun x => by
      change ‖k x.1 * G x.1 x.2‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (hFb _).1]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hFb _).2).trans (hkb x.1)
  have hlt : l ≤ t := max_le (by linarith) ht
  have heq : (∫ x, k x * (dilatedRisk O H C b d w x.1 x.2 t -
        dilatedRisk O H C b d w x.1 x.2 (t - 1 / 2)) ∂μ) =
        ∫ r in Set.Ioc l t, integralRisk s H C (b * d) w r W := by
    calc
      _ = ∫ x, (∫ r in Set.Ioc l t, k x * G x r) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hGae, hmon] with x hx hm
        rw [integral_const_mul]
        congr 1
        rw [show dilatedRisk O H C b d w x.1 x.2 t -
          dilatedRisk O H C b d w x.1 x.2 (t - 1 / 2) =
          ∫ r in l..t, risk O H C w (P.D (b * d) x.1) x.2 r from
            interval_gap hm.1 ht, intervalIntegral.integral_of_le hlt]
        exact integral_congr_ae (ae_of_all _ fun r => (hx r).symm)
      _ = ∫ r in Set.Ioc l t, ∫ x, k x * G x r ∂μ := integral_integral_swap hGi
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ fun r => integral_congr_ae (hGae.mono fun x hx => by
          simp [coefficient, k, W, a, hx r])
  change |∫ x, k x * _ ∂μ| ≤ E / 2
  rw [heq]
  calc
    _ ≤ ∫ _ in Set.Ioc l t, E := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le (integrable_const E)
        (ae_of_all _ fun r => by simpa [Real.norm_eq_abs] using h r)
    _ ≤ E / 2 := by
      have hl : t - l ≤ 1 / 2 := by dsimp [l]; linarith [le_max_left (t - 1 / 2) (0 : ℝ)]
      simp only [integral_const, measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hlt), smul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right hl hE]

private theorem gainWeight_le_exchange (x : Ω) (hx : P.u x ≤ 1) (b : ℕ) :
    gainWeight H C b (P.z x) ≤
      ∑ e ∈ admissiblePairExchanges H C b, exchangeWeight P e.1 e.2 x := by
  classical
  unfold gainWeight
  rw [Finset.sum_div]
  let T := admissiblePairExchanges H C b
  let U := T.filter fun e => pairProduct e.1 < pairProduct e.2
  have he (e : PrimePair H C × PrimePair H C) (he : e ∈ U) :
      (if PairDivides e.2 (P.z x) then pairCoefficient e.1 e.2 else 0) /
        (totalValuationAtLeastOne H C (P.z x) : ℝ) ^ 2 =
      exchangeWeight P e.1 e.2 x := by
    have hlt := (Finset.mem_filter.mp he).2
    have hcut : P.u x * (pairProduct e.1 : ℝ) ≤ (pairProduct e.2 : ℝ) :=
      (mul_le_of_le_one_left (Nat.cast_nonneg _) hx).trans (by exact_mod_cast hlt.le)
    by_cases hq : PairDivides e.2 (P.z x) <;> simp [exchangeWeight, hq, hcut]
  rw [Finset.sum_congr rfl (fun e he' => he e he')]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun e _ _ => by
    unfold exchangeWeight pairCoefficient
    split
    · split <;> positivity
    · exact le_rfl)

private theorem exchangeGain_lower_pointwise (O : Observable P) (b d : ℕ+)
    (w : Marks H C) (x : Ω) (ξ t : ℝ) (hu : P.u x ≤ 1)
    (hz : ∀ p ∈ pool H C, P.z x p ≠ 0)
    (hg : 0 ≤ dilatedRisk O H C b d w x ξ t - dilatedRisk O H C b d w x ξ (t - 1 / 2)) :
    CodingPairGainSpec.boundedGainWeight H C b.val (P.z x) *
      (dilatedRisk O H C b d w x ξ t - dilatedRisk O H C b d w x ξ (t - 1 / 2)) ≤
      exchangeGain O H C b d x w ξ t := by
  rw [CodingPairGainSpec.boundedGainWeight, ite_eq_left hz, exchangeGain, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (gainWeight_le_exchange x hu b.val) hg

open private weightedPrefix_le_one from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSlots

private theorem gap_representative (O : Observable P) (b d : ℕ+) {t : ℝ} (ht : 0 ≤ t) :
    ∃ G : Ω × Marks H C × ℝ → ℝ, Measurable G ∧
      (∀ x, G x ∈ Set.Icc (0 : ℝ) (1 / 2)) ∧
      ∀ᵐ x ∂P.toPrefixData.reference, ∀ (w : Marks H C) ξ,
        G (x, w, ξ) = dilatedRisk O H C b d w x ξ t -
          dilatedRisk O H C b d w x ξ (t - 1 / 2) := by
  obtain ⟨F, hF, hFb, hFe⟩ := risk_representative O H C
  let l := max (t - 1 / 2) 0
  let f (x : Ω × Marks H C × ℝ) (r : ℝ) := F (P.D (b * d) x.1, x.2.1, x.2.2, r)
  have hfm : Measurable (Function.uncurry f) :=
    hF.comp (((P.measurable_D _).comp measurable_fst.fst).prodMk
      (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd)))
  let G (x : Ω × Marks H C × ℝ) := ∫ r in Set.Ioc l t, f x r
  have hlt : l ≤ t := max_le (by linarith) ht
  have hlen : t - l ≤ 1 / 2 := by dsimp [l]; linarith [le_max_left (t - 1 / 2) (0 : ℝ)]
  refine ⟨G, hfm.stronglyMeasurable.integral_prod_right'.measurable, ?_, ?_⟩
  · intro x
    have hi : IntegrableOn (f x) (Set.Ioc l t) :=
      (integrable_const (1 : ℝ)).mono'
        (hfm.comp measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (hFb _).1]; exact (hFb _).2)
    refine ⟨integral_nonneg (fun r => (hFb _).1), ?_⟩
    calc
      _ ≤ ∫ _ in Set.Ioc l t, (1 : ℝ) :=
        integral_mono hi (integrable_const _) (fun r => (hFb _).2)
      _ = t - l := by simp [hlt]
      _ ≤ _ := hlen
  · have hD := CodingObservable.dilation_nonsingular P (b * d)
    filter_upwards [hD.ae hFe, hD.ae (CodingVersions.riskComparisons O H)] with x hx hr
    intro w ξ
    have hm := ((hr 0).2.2.2.2 C w w ξ).1
    rw [show dilatedRisk O H C b d w x ξ t -
      dilatedRisk O H C b d w x ξ (t - 1 / 2) =
      ∫ r in l..t, risk O H C w (P.D (b * d) x) ξ r from interval_gap hm ht,
      intervalIntegral.integral_of_le hlt]
    exact integral_congr_ae (ae_of_all _ (hx w ξ))

private theorem integral_centered_to_weighted (s : WindowSeed O η)
    (b d : ℕ+) (w : Marks H C) {t : ℝ} (ht : 0 ≤ t)
    (W : ProfiniteInt → ℝ) (hW : Measurable W)
    (hWb : ∀ z, W z ∈ Set.Icc (0 : ℝ) 1) (a : ℝ) :
    let Δ (x : Ω × ℝ) := dilatedRisk O H C b d w x.1 x.2 t -
      dilatedRisk O H C b d w x.1 x.2 (t - 1 / 2)
    let ν := (weightedPrefix P s.π₀ s.wIn).prod offsetLaw
    (∫ x : Ω × ℝ, s.rho (P.z x.1) * (W (P.z x.1) - a) * Δ x
      ∂((P.M unitCutoff).prod offsetLaw)) =
      (∫ x, W (P.z x.1) * Δ x ∂ν) - a * (∫ x, Δ x ∂ν) := by
  dsimp only
  let Δ (x : Ω × ℝ) := dilatedRisk O H C b d w x.1 x.2 t -
    dilatedRisk O H C b d w x.1 x.2 (t - 1 / 2)
  let ν := (weightedPrefix P s.π₀ s.wIn).prod offsetLaw
  let ρ (x : Ω) := s.rho (P.z x)
  have hρ : Measurable ρ := (CodingWeight.measurable_weight s.π₀ s.wIn).comp P.measurable_z
  haveI := CodingRisk.offsetLaw_probability
  have hνeq : ν = ((P.M unitCutoff).prod offsetLaw).withDensity
      (fun x => ((Real.toNNReal (ρ x.1) : ℝ≥0) : ℝ≥0∞)) := by
    unfold ν weightedPrefix
    rw [prod_withDensity_left (hρ.ennreal_ofReal)]
    rfl
  haveI : IsFiniteMeasure (weightedPrefix P s.π₀ s.wIn) :=
    ⟨lt_of_le_of_lt (weightedPrefix_le_one s.π₀ s.wIn) ENNReal.one_lt_top⟩
  obtain ⟨G, hG, hGb, hGe⟩ := gap_representative O b d ht
  have hΔ : Δ =ᵐ[ν] fun x => G (x.1, w, x.2) :=
    (Measure.quasiMeasurePreserving_fst.ae
      (((withDensity_absolutelyContinuous _ _).trans
        (CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff)).ae_le hGe)).mono
      (fun x hx => (hx w x.2).symm)
  have hm : AEMeasurable Δ ν := (hG.comp (measurable_fst.prodMk
    (measurable_const.prodMk measurable_snd))).aemeasurable.congr hΔ.symm
  have hb : ∀ᵐ x ∂ν, Δ x ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    hΔ.mono fun x hx => hx ▸ hGb _
  have hi₁ : Integrable Δ ν := (integrable_const (1 / 2 : ℝ)).mono'
    hm.aestronglyMeasurable (hb.mono fun x hx => by simpa [Real.norm_of_nonneg hx.1] using hx.2)
  have hi₂ : Integrable (fun x : Ω × ℝ => W (P.z x.1) * Δ x) ν := by
    apply (integrable_const (1 / 2 : ℝ)).mono'
      (((hW.comp (P.measurable_z.comp measurable_fst)).aemeasurable.mul hm).aestronglyMeasurable)
    filter_upwards [hb] with x hx
    change ‖W (P.z x.1) * Δ x‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (hWb _).1 hx.1)]
    exact (mul_le_of_le_one_left hx.1 (hWb _).2).trans hx.2
  change (∫ x : Ω × ℝ, ρ x.1 * (W (P.z x.1) - a) * Δ x
    ∂((P.M unitCutoff).prod offsetLaw)) = (∫ x, W (P.z x.1) * Δ x ∂ν) -
      a * (∫ x, Δ x ∂ν)
  have hf : Measurable (fun x : Ω × ℝ => Real.toNNReal (ρ x.1)) :=
    hρ.real_toNNReal.comp measurable_fst
  rw [← integral_const_mul, ← integral_sub hi₂ (hi₁.const_mul a), hνeq,
    integral_withDensity_eq_integral_smul hf]
  congr 1
  funext x
  rw [NNReal.smul_def, Real.coe_toNNReal _ (s.weight_bounds (P.z x.1)).1]
  ring

section SampleIntegral

variable {A : Type*} {B : Type*} {U : Type*} {X : Type*} {I : Type*}
  [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace U] [MeasurableSpace X]
  [MeasurableSpace I]
  (α : Measure A) (β : Measure B) (ω : Measure U) (μ : Measure X) (ι : Measure I)
  [IsFiniteMeasure α] [IsFiniteMeasure β] [IsFiniteMeasure ω] [IsFiniteMeasure μ]
  [IsFiniteMeasure ι]

private def sampleOrder :
    (X × ((A × B × U) × I)) ≃ᵐ (A × B × U × X × I) :=
  let e₁ : (X × ((A × B × U) × I)) ≃ᵐ X × I × (A × B × U) :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl X) MeasurableEquiv.prodComm
  let e₂ : (X × I × (A × B × U)) ≃ᵐ (X × I) × (A × B × U) :=
    MeasurableEquiv.prodAssoc.symm
  let e₃ : ((X × I) × (A × B × U)) ≃ᵐ (A × B × U) × (X × I) :=
    MeasurableEquiv.prodComm
  let e₄ : ((A × B × U) × (X × I)) ≃ᵐ A × (B × U) × (X × I) :=
    MeasurableEquiv.prodAssoc
  let e₅ : (A × (B × U) × (X × I)) ≃ᵐ A × B × U × X × I :=
    MeasurableEquiv.prodCongr (MeasurableEquiv.refl A) MeasurableEquiv.prodAssoc
  e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅)))

private theorem sampleOrder_preserving :
    MeasurePreserving (sampleOrder (A := A) (B := B) (U := U) (X := X) (I := I))
      (μ.prod (((α.prod (β.prod ω))).prod ι))
      (α.prod (β.prod (ω.prod (μ.prod ι)))) := by
  have h₁ := (MeasurePreserving.id μ).prod
    (Measure.measurePreserving_swap (μ := α.prod (β.prod ω)) (ν := ι))
  have h₂ := (measurePreserving_prodAssoc μ ι (α.prod (β.prod ω))).symm
  have h₃ := Measure.measurePreserving_swap (μ := μ.prod ι) (ν := α.prod (β.prod ω))
  have h₄ := measurePreserving_prodAssoc α (β.prod ω) (μ.prod ι)
  have h₅ := (MeasurePreserving.id α).prod (measurePreserving_prodAssoc β ω (μ.prod ι))
  exact h₅.comp (h₄.comp (h₃.comp (h₂.comp h₁)))

private theorem integral_sampleOrder (f : A × B × U × X × I → ℝ)
    (hf : Integrable f (α.prod (β.prod (ω.prod (μ.prod ι))))) :
    (∫ y, f (y.2.1.1, y.2.1.2.1, y.2.1.2.2, y.1, y.2.2)
      ∂(μ.prod ((α.prod (β.prod ω)).prod ι))) =
      ∫ a, ∫ b, ∫ w, ∫ x, f (a, b, w, x.1, x.2) ∂(μ.prod ι) ∂ω ∂β ∂α := by
  calc
    _ = ∫ y, f y ∂(α.prod (β.prod (ω.prod (μ.prod ι)))) :=
      (sampleOrder_preserving α β ω μ ι).integral_comp' f
    _ = _ := by
      rw [integral_prod _ hf]
      apply integral_congr_ae
      filter_upwards [hf.prod_right_ae] with a ha
      rw [integral_prod _ ha]
      apply integral_congr_ae
      filter_upwards [ha.prod_right_ae] with b hb
      exact integral_prod _ hb

end SampleIntegral

private theorem fixed_gain_lower (s : WindowSeed O η) (b d : ℕ+)
    (w : Marks H C) {t : ℝ} (ht : 0 ≤ t)
    {E c : ℝ} (hE : 0 ≤ E)
    (hhaar : c ≤ ∫ z, CodingPairGainSpec.boundedGainWeight H C b.val z ∂ProfiniteInt.haar)
    (hsingle : ∀ r, |integralRisk s H C (b * d) w r
      (residueTest H C (gainTest H C b.val))| ≤ E) :
    let ν := (weightedPrefix P s.π₀ s.wIn).prod offsetLaw
    let Δ (x : Ω × ℝ) := dilatedRisk O H C b d w x.1 x.2 t -
      dilatedRisk O H C b d w x.1 x.2 (t - 1 / 2)
    c * (∫ x, Δ x ∂ν) - E / 2 ≤
      ∫ x, CodingPairGainSpec.boundedGainWeight H C b.val (P.z x.1) * Δ x ∂ν := by
  dsimp only
  let W := CodingPairGainSpec.boundedGainWeight H C b.val
  let ν := (weightedPrefix P s.π₀ s.wIn).prod offsetLaw
  let Δ (x : Ω × ℝ) := dilatedRisk O H C b d w x.1 x.2 t -
    dilatedRisk O H C b d w x.1 x.2 (t - 1 / 2)
  let a := ∫ z, W z ∂ProfiniteInt.haar
  have ⟨hW, hWb, _⟩ := CodingPairGain.gainPointwise H C b.val
  have he := residueTest_gain H C b.val
  have h := integral_gap_test s b d w ht (he.symm ▸ hW) hE hsingle
  dsimp only at h
  rw [he, integral_centered_to_weighted s b d w ht W hW hWb a] at h
  obtain ⟨G, _, hGb, hGe⟩ := gap_representative O b d ht
  haveI := CodingRisk.offsetLaw_probability
  have hac : weightedPrefix P s.π₀ s.wIn ≪ P.toPrefixData.reference :=
    (withDensity_absolutelyContinuous _ _).trans
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff)
  have hnonneg : 0 ≤ ∫ x, Δ x ∂ν := integral_nonneg_of_ae
    ((Measure.quasiMeasurePreserving_fst.ae (hac.ae_le hGe)).mono fun x hx => by
      change 0 ≤ Δ x
      exact (show G (x.1, w, x.2) = Δ x from hx w x.2) ▸ (hGb (x.1, w, x.2)).1)
  have hmul := mul_le_mul_of_nonneg_right hhaar hnonneg
  linarith [(abs_le.mp h).1]

open private leaders drop cost_as_sum cost_bounds from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMarkChange

private theorem cost_representative (O : Observable P) (p : PoolPrime H C) :
    ∃ F : Ω × Marks H C × ℝ → ℝ, Measurable F ∧
      (∀ x, F x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ᵐ y ∂P.toPrefixData.reference, ∀ (w : Marks H C) ξ, F (y, w, ξ) =
        markCost O H C w p y ξ := by
  classical
  have hfin (A : Finset ℤ) : Measurable[initial P H] (finiteRisk O H 0 A) :=
    stronglyMeasurable_condExp.measurable
  choose g hg he using fun A => CodingModel.borel_version P.toPrefixData
    (CodingModel.information_le_completed P.toPrefixData (H : ℝ))
    (show P.toPrefixData.Readable (initial P H) (finiteRisk O H 0 A) from
      (hfin A).eventuallyMeasurable)
  let X := Ω × Marks H C × ℝ
  let W (x : X) := window P H x.1 x.2.2
  let f (i : ℤ) (x : X) := positionScore P H C x.2.1 x.1 i
  have hW (i : ℤ) : Measurable (fun x => i ∈ W x) := by
    have hu : Measurable (fun x : X => (H : ℝ) * P.u x.1) :=
      (P.measurable_u.comp measurable_fst).const_mul _
    have hξ : Measurable (fun x : X => x.2.2) := measurable_snd.snd
    have heq : (fun x : X => i ∈ W x) = (fun x : X =>
        -((H : ℝ) * P.u x.1) * x.2.2 ≤ (i : ℝ) ∧
        (i : ℝ) < (H : ℝ) * P.u x.1 * (1 - x.2.2)) :=
      funext fun x => propext (CodingRisk.mem_window P H x.1 x.2.2 i)
    rw [heq]
    exact ((hu.neg.mul hξ).le' measurable_const).and
      (measurable_const.lt (hu.mul (measurable_const.sub hξ)))
  have hf (i : ℤ) : Measurable (f i) := by
    let k : X → Marks H C × ProfiniteInt := fun x => (x.2.1, P.z x.1 + (i : ProfiniteInt))
    have hk₁ : Measurable (fun x : X => x.2.1) := measurable_snd.fst
    have hk₂ : Measurable (fun x : X => P.z x.1 + (i : ProfiniteInt)) :=
      (P.measurable_z.comp measurable_fst).add_const _
    have hk : Measurable k := hk₁.prodMk hk₂
    change Measurable ((fun x : Marks H C × ProfiniteInt => score H C x.1 x.2) ∘ k)
    exact (CodingDraws.measurable_score H C).comp hk
  let L (x : X) := leaders (W x) (fun i => f i x)
  have hL : Measurable L := by
    apply measurable_finset_iff.mpr
    intro i
    simp only [L, leaders, Finset.mem_filter]
    exact (hW i).and (Measurable.forall fun j =>
      (hW j).imp (((hf j).eq (hf i)).imp measurable_const))
  let R (x : X) (A : Finset ℤ) := g A x.1
  let δ (i : ℤ) (x : X) := drop (W x) (R x) (fun j => f j x) (f i x)
  have hδ (i : ℤ) : Measurable (δ i) := by
    unfold δ drop
    apply Measurable.sub
    · exact measurable_from_finset
        (fun x => (W x).filter fun j => f i x < f j x)
        (measurable_finset_iff.mpr fun j => by
          simpa only [Finset.mem_filter] using (hW j).and ((hf i).lt (hf j)))
        (fun A x => R x A) (fun A => (hg A).comp measurable_fst)
    · exact measurable_from_finset
        (fun x => (W x).filter fun j => f i x ≤ f j x)
        (measurable_finset_iff.mpr fun j => by
          simpa only [Finset.mem_filter] using (hW j).and ((hf i).le' (hf j)))
        (fun A x => R x A) (fun A => (hg A).comp measurable_fst)
  let K (i : ℤ) (x : X) := 0 < x.2.1 p ∧
    ProfiniteInt.Divides p.val.val (P.z x.1 + (i : ProfiniteInt))
  have hK (i : ℤ) : MeasurableSet {x | K i x} := by
    have hdiv : MeasurableSet {z | ProfiniteInt.Divides p.val.val z} :=
      (ProfiniteInt.isClopen_residue_fiber p.val.val 0).1.measurableSet
    exact (measurableSet_lt measurable_const ((measurable_pi_apply p).comp measurable_snd.fst)).inter
      (hdiv.preimage ((P.measurable_z.comp measurable_fst).add_const _))
  let F (x : X) := ∑ i ∈ L x, if K i x then δ i x else 0
  have hF : Measurable F := measurable_from_finset _ hL _ fun A =>
    Finset.measurable_sum A fun i _ => (hδ i).ite (hK i) measurable_const
  refine ⟨fun x => max 0 (min 1 (F x)), measurable_const.max (measurable_const.min hF),
    fun x => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ?_⟩
  filter_upwards [ae_all_iff.mpr he, CodingVersions.riskComparisons O H] with y hy hr
  intro w ξ
  have hgood : CodingMarkChangeSpec.GoodPoint O H y :=
    ⟨(hr 0).1, (hr 0).2.1, fun A B hAB => ((hr 0).2.2.1 A B hAB).1⟩
  have hbounds := cost_bounds O H C p y hgood ξ w
  have hFe : F (y, w, ξ) = markCost O H C w p y ξ := by
    rw [cost_as_sum]
    simp only [F, L, W, f, R, δ, drop, K, ← hy]
  rw [hFe, min_eq_right hbounds.2, max_eq_right hbounds.1]

private abbrev Kernel (Ω : Type v) (H : ℕ) (C : ℝ) :=
  ℕ+ → ℕ+ → Ω × Marks H C × ℝ → ℝ

private def averageIntegrand (f : Kernel Ω H C)
    (a : ℕ × ℕ × Marks H C × Ω × ℝ) : ℝ :=
  if hb : 0 < a.1 then if hd : 0 < a.2.1 then
    f ⟨a.1, hb⟩ ⟨a.2.1, hd⟩ (a.2.2.2.1, a.2.2.1, a.2.2.2.2)
  else 0 else 0

private def sampleMean {primes : Finset Nat.Primes} (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) (j : ℕ) (f : Kernel Ω H C) : ℝ :=
  ∫ a, averageIntegrand f (a.2.1.1, a.2.1.2.1, a.2.1.2.2, a.1, a.2.2)
    ∂weightedSampleLaw P π wIn H C D j

private def HasRepresentative (P : PrefixModel Ω) (f : Kernel Ω H C) : Prop :=
  ∃ g : Kernel Ω H C, ∃ M : ℝ, 0 ≤ M ∧
    (∀ b d, Measurable (g b d)) ∧ (∀ b d x, ‖g b d x‖ ≤ M) ∧
    ∀ᵐ x ∂P.toPrefixData.reference, ∀ b d (w : Marks H C) ξ, g b d (x, w, ξ) = f b d (x, w, ξ)

open private measurable_from_pieces from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions

private theorem measurable_averageIntegrand {g : Kernel Ω H C} (hg : ∀ b d, Measurable (g b d)) :
    Measurable (averageIntegrand g) := by
  classical
  let X := ℕ × ℕ × Marks H C × Ω × ℝ
  let k (a : X) : Ω × Marks H C × ℝ := (a.2.2.2.1, a.2.2.1, a.2.2.2.2)
  have hk : Measurable k :=
    measurable_snd.snd.snd.fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd.snd)
  apply measurable_from_pieces (ι := ℕ × ℕ) _ (fun bd a =>
    if hb : 0 < bd.1 then if hd : 0 < bd.2 then g ⟨bd.1, hb⟩ ⟨bd.2, hd⟩ (k a) else 0 else 0)
      (fun bd => {a : X | (a.1, a.2.1) = bd})
  · intro bd
    split_ifs <;> first | exact measurable_const | exact (hg _ _).comp hk
  · intro bd
    exact (measurable_fst.prodMk measurable_snd.fst) (measurableSet_singleton bd)
  · exact fun a => ⟨(a.1, a.2.1), rfl⟩
  · intro bd a ha
    have ha' : (a.1, a.2.1) = bd := ha
    subst bd
    rfl

private theorem averageIntegrand_bound {g : Kernel Ω H C} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ b d x, ‖g b d x‖ ≤ M)
    (a : ℕ × ℕ × Marks H C × Ω × ℝ) : ‖averageIntegrand g a‖ ≤ M := by
  unfold averageIntegrand
  split_ifs <;> first | exact h _ _ _ | simpa using hM

section Averages
variable {primes : Finset Nat.Primes} (π : CodingWeightSpec.DivisorLaw)
  (wIn : CodingWeightSpec.Cutoff primes) (j : ℕ)
  [IsProbabilityMeasure (multiplierLaw H C j)] [IsProbabilityMeasure (auxiliaryLaw H)]
  [IsProbabilityMeasure (marksLaw H C D)]

private theorem sampleMean_rep {f g : Kernel Ω H C}
    (h : ∀ᵐ x ∂P.toPrefixData.reference, ∀ b d (w : Marks H C) ξ,
      g b d (x, w, ξ) = f b d (x, w, ξ)) :
    sampleMean (P := P) (D := D) π wIn j f = sampleMean (P := P) (D := D) π wIn j g := by
  haveI := CodingRisk.offsetLaw_probability
  haveI : IsProbabilityMeasure (jointLaw H C D j) := by unfold jointLaw; infer_instance
  have hac : weightedPrefix P π wIn ≪ P.toPrefixData.reference :=
    (withDensity_absolutelyContinuous _ _).trans
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff)
  unfold sampleMean
  apply integral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst
    (ν := (jointLaw H C D j).prod offsetLaw)).ae (hac.ae_le h)] with a ha
  unfold averageIntegrand
  split_ifs <;> first | exact (ha _ _ _ _).symm | rfl

private theorem sampleMean_nested {f : Kernel Ω H C} (hf : HasRepresentative P f) :
    sampleMean (P := P) (D := D) π wIn j f =
      ∫ b, ∫ d, ∫ w, ∫ x : Ω × ℝ, averageIntegrand f (b, d, w, x.1, x.2)
        ∂((weightedPrefix P π wIn).prod offsetLaw) ∂marksLaw H C D ∂auxiliaryLaw H
        ∂multiplierLaw H C j := by
  obtain ⟨g, M, hM, hg, hgb, he⟩ := hf
  haveI := CodingRisk.offsetLaw_probability
  let μ := weightedPrefix P π wIn
  haveI : IsFiniteMeasure μ := ⟨(weightedPrefix_le_one π wIn).trans_lt ENNReal.one_lt_top⟩
  have hac : μ ≪ P.toPrefixData.reference :=
    (withDensity_absolutelyContinuous _ _).trans
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff)
  rw [sampleMean_rep π wIn j he]
  have hi : Integrable (averageIntegrand g)
      ((multiplierLaw H C j).prod ((auxiliaryLaw H).prod ((marksLaw H C D).prod
        (μ.prod offsetLaw)))) :=
    (integrable_const M).mono' (measurable_averageIntegrand hg).aestronglyMeasurable
      (ae_of_all _ (averageIntegrand_bound hM hgb))
  unfold sampleMean weightedSampleLaw jointLaw
  rw [integral_sampleOrder _ _ _ _ _ _ hi]
  apply integral_congr_ae
  refine ae_of_all _ fun b => integral_congr_ae ?_
  refine ae_of_all _ fun d => integral_congr_ae ?_
  refine ae_of_all _ fun w => integral_congr_ae ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := offsetLaw)).ae (hac.ae_le he)]
    with x hx
  unfold averageIntegrand
  split_ifs <;> first | exact hx _ _ _ _ | rfl

end Averages

open private exchangeWeight_measurable exchangeWeight_bounds from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSlots

private theorem area_hasRepresentative (O : Observable P) (t : ℝ) :
    HasRepresentative P (H := H) (C := C) (fun b d x => dilatedRisk O H C b d x.2.1 x.1 x.2.2 t) := by
  obtain ⟨F, hF, hFb, hFe⟩ := risk_representative O H C
  let f (b d : ℕ+) (x : Ω × Marks H C × ℝ) (r : ℝ) :=
    F (P.D (b * d) x.1, x.2.1, x.2.2, r)
  let G (b d : ℕ+) (x : Ω × Marks H C × ℝ) := ∫ r in Set.Ioc 0 (max t 0), f b d x r
  have hfm (b d : ℕ+) : Measurable (Function.uncurry (f b d)) :=
    hF.comp (((P.measurable_D _).comp measurable_fst.fst).prodMk
      (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd)))
  refine ⟨G, max t 0, le_max_right _ _, fun b d =>
    (hfm b d).stronglyMeasurable.integral_prod_right'.measurable, ?_, ?_⟩
  · intro b d x
    have hi : IntegrableOn (f b d x) (Set.Ioc 0 (max t 0)) :=
      (integrable_const (1 : ℝ)).mono'
        ((hfm b d).comp measurable_prodMk_left).aestronglyMeasurable
        (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (hFb _).1]; exact (hFb _).2)
    rw [Real.norm_of_nonneg (show 0 ≤ G b d x from integral_nonneg fun r => (hFb _).1)]
    calc
      _ ≤ ∫ _ in Set.Ioc 0 (max t 0), (1 : ℝ) :=
        integral_mono hi (integrable_const _) (fun r => (hFb _).2)
      _ = _ := by simp
  · refine ae_all_iff.mpr fun b => ae_all_iff.mpr fun d => ?_
    filter_upwards [(CodingObservable.dilation_nonsingular P (b * d)).ae hFe] with x hx
    intro w ξ
    unfold G dilatedRisk integratedRisk
    rw [intervalIntegral.integral_of_le (le_max_right _ _)]
    exact integral_congr_ae (ae_of_all _ (hx w ξ))

private theorem HasRepresentative.sub {f g : Kernel Ω H C}
    (hf : HasRepresentative P f) (hg : HasRepresentative P g) :
    HasRepresentative P (fun b d x => f b d x - g b d x) := by
  obtain ⟨F, M, hM, hF, hFb, hFe⟩ := hf
  obtain ⟨G, N, hN, hG, hGb, hGe⟩ := hg
  refine ⟨fun b d x => F b d x - G b d x, M + N, add_nonneg hM hN,
    fun b d => (hF b d).sub (hG b d), fun b d x =>
      (norm_sub_le _ _).trans (add_le_add (hFb b d x) (hGb b d x)), ?_⟩
  filter_upwards [hFe, hGe] with x hFx hGx using fun b d w ξ => by rw [hFx, hGx]

private theorem HasRepresentative.add {f g : Kernel Ω H C}
    (hf : HasRepresentative P f) (hg : HasRepresentative P g) :
    HasRepresentative P (fun b d x => f b d x + g b d x) := by
  obtain ⟨F, M, hM, hF, hFb, hFe⟩ := hf
  obtain ⟨G, N, hN, hG, hGb, hGe⟩ := hg
  refine ⟨fun b d x => F b d x + G b d x, M + N, add_nonneg hM hN,
    fun b d => (hF b d).add (hG b d), fun b d x =>
      (norm_add_le _ _).trans (add_le_add (hFb b d x) (hGb b d x)), ?_⟩
  filter_upwards [hFe, hGe] with x hFx hGx using fun b d w ξ => by rw [hFx, hGx]

private theorem weighted_exchange_hasRepresentative (hJ : 0 < binCount H C)
    (f : (PrimePair H C × PrimePair H C) → Kernel Ω H C)
    (hf : ∀ e, HasRepresentative P (f e)) :
    HasRepresentative P (fun b d x => ∑ e ∈ admissiblePairExchanges H C b.val,
      exchangeWeight P e.1 e.2 x.1 * f e b d x) := by
  classical
  choose g M hM hg hgb he using hf
  refine ⟨fun b d x => ∑ e ∈ admissiblePairExchanges H C b.val,
    exchangeWeight P e.1 e.2 x.1 * g e b d x,
    ∑ e, M e, Finset.sum_nonneg (fun e _ => hM e), ?_, ?_, ?_⟩
  · intro b d
    exact Finset.measurable_sum _ fun e _ =>
      ((exchangeWeight_measurable P e.1 e.2).comp measurable_fst).mul (hg e b d)
  · intro b d x
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun e _ => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ => hM e)))
    have hW := exchangeWeight_bounds P e.1 e.2 x.1 hJ
    rw [norm_mul, Real.norm_of_nonneg hW.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hW.2).trans (hgb e b d x)
  · filter_upwards [ae_all_iff.mpr he] with x hx
    exact fun b d w ξ => Finset.sum_congr rfl (fun e _ => by rw [hx e])

private theorem cost_hasRepresentative (O : Observable P) (r q : PrimePair H C) :
    HasRepresentative P (fun b d x =>
      markCost O H C x.2.1 q.1 (P.D ((b * pairMultiplier r) * d) x.1) x.2.2 /
        markProbability H D) := by
  obtain ⟨F, hF, hb, he⟩ := cost_representative O q.1
  let g (b d : ℕ+) (x : Ω × Marks H C × ℝ) :=
    F (P.D ((b * pairMultiplier r) * d) x.1, x.2) / markProbability H D
  refine ⟨g, ‖(markProbability H D)⁻¹‖, norm_nonneg _, ?_, ?_, ?_⟩
  · intro b d
    exact (hF.comp (((P.measurable_D _).comp measurable_fst).prodMk measurable_snd)).div_const _
  · intro b d x
    unfold g
    rw [div_eq_mul_inv, norm_mul, Real.norm_of_nonneg (hb _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb _).2
  · refine ae_all_iff.mpr fun b => ae_all_iff.mpr fun d => ?_
    filter_upwards [(CodingObservable.dilation_nonsingular P ((b * pairMultiplier r) * d)).ae he]
      with x hx using fun w ξ => by dsimp only [g]; rw [hx]

section SampleBounds

variable {primes : Finset Nat.Primes} (π : CodingWeightSpec.DivisorLaw)
  (wIn : CodingWeightSpec.Cutoff primes) (j : ℕ)
  [IsProbabilityMeasure (multiplierLaw H C j)] [IsProbabilityMeasure (auxiliaryLaw H)]
  [IsProbabilityMeasure (marksLaw H C D)]

private theorem sample_integrable {f : Kernel Ω H C} (hf : HasRepresentative P f) :
    Integrable (fun a => averageIntegrand f (a.2.1.1, a.2.1.2.1, a.2.1.2.2, a.1, a.2.2))
      (weightedSampleLaw P π wIn H C D j) := by
  obtain ⟨g, M, hM, hg, hgb, he⟩ := hf
  haveI := CodingRisk.offsetLaw_probability
  haveI : IsProbabilityMeasure (jointLaw H C D j) := by unfold jointLaw; infer_instance
  let μ := weightedPrefix P π wIn
  haveI : IsFiniteMeasure μ := ⟨(weightedPrefix_le_one π wIn).trans_lt ENNReal.one_lt_top⟩
  have hac : μ ≪ P.toPrefixData.reference :=
    (withDensity_absolutelyContinuous _ _).trans
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff)
  haveI : IsFiniteMeasure (weightedSampleLaw P π wIn H C D j) := by
    unfold weightedSampleLaw
    infer_instance
  have hg' := (measurable_averageIntegrand hg).comp
    (sampleOrder (A := ℕ) (B := ℕ) (U := Marks H C) (X := Ω) (I := ℝ)).measurable
  refine ((integrable_const M).mono' hg'.aestronglyMeasurable
    (ae_of_all _ fun a => averageIntegrand_bound hM hgb _)).congr ?_
  filter_upwards [(Measure.quasiMeasurePreserving_fst
      (ν := (jointLaw H C D j).prod offsetLaw)).ae (hac.ae_le he)] with a ha
  change averageIntegrand g (a.2.1.1, a.2.1.2.1, a.2.1.2.2, a.1, a.2.2) =
    averageIntegrand f (a.2.1.1, a.2.1.2.1, a.2.1.2.2, a.1, a.2.2)
  unfold averageIntegrand
  split_ifs <;> first | exact ha _ _ _ _ | rfl

private theorem sampleMean_sub {f g : Kernel Ω H C}
    (hf : HasRepresentative P f) (hg : HasRepresentative P g) :
    sampleMean (P := P) (D := D) π wIn j (fun b d x => f b d x - g b d x) =
      sampleMean (P := P) (D := D) π wIn j f - sampleMean (P := P) (D := D) π wIn j g := by
  unfold sampleMean
  rw [← integral_sub (sample_integrable π wIn j hf) (sample_integrable π wIn j hg)]
  apply integral_congr_ae
  exact ae_of_all _ fun a => by dsimp [averageIntegrand]; split_ifs <;> simp

private theorem sampleMean_add {f g : Kernel Ω H C}
    (hf : HasRepresentative P f) (hg : HasRepresentative P g) :
    sampleMean (P := P) (D := D) π wIn j (fun b d x => f b d x + g b d x) =
      sampleMean (P := P) (D := D) π wIn j f + sampleMean (P := P) (D := D) π wIn j g := by
  unfold sampleMean
  rw [← integral_add (sample_integrable π wIn j hf) (sample_integrable π wIn j hg)]
  apply integral_congr_ae
  exact ae_of_all _ fun a => by dsimp [averageIntegrand]; split_ifs <;> simp

end SampleBounds

section Outer

variable {primes : Finset Nat.Primes} (π : CodingWeightSpec.DivisorLaw)
  (wIn : CodingWeightSpec.Cutoff primes) (j : ℕ)
  [IsProbabilityMeasure (multiplierLaw H C j)] [IsProbabilityMeasure (auxiliaryLaw H)]
  [IsProbabilityMeasure (marksLaw H C D)]

private def innerMean {primes : Finset Nat.Primes} (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) (f : Kernel Ω H C)
    (a : ℕ × ℕ × Marks H C) : ℝ :=
  ∫ x : Ω × ℝ, averageIntegrand f (a.1, a.2.1, a.2.2, x.1, x.2)
    ∂((weightedPrefix P π wIn).prod offsetLaw)

private theorem sampleMean_outer {f : Kernel Ω H C} (hf : HasRepresentative P f) :
    Integrable (innerMean (P := P) π wIn f) (jointLaw H C D j) ∧
      sampleMean (P := P) (D := D) π wIn j f =
        ∫ a, innerMean (P := P) π wIn f a ∂jointLaw H C D j := by
  obtain ⟨g, M, hM, hg, hgb, he⟩ := hf
  haveI := CodingRisk.offsetLaw_probability
  haveI : IsProbabilityMeasure (jointLaw H C D j) := by unfold jointLaw; infer_instance
  let μ := weightedPrefix P π wIn
  let mb := multiplierLaw H C j
  let md := auxiliaryLaw H
  let mw := marksLaw H C D
  let ν := μ.prod offsetLaw
  haveI : IsFiniteMeasure μ := ⟨(weightedPrefix_le_one π wIn).trans_lt ENNReal.one_lt_top⟩
  have hac : μ ≪ P.toPrefixData.reference :=
    (withDensity_absolutelyContinuous _ _).trans
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff)
  have hp : MeasurePreserving
      (MeasurableEquiv.prodAssoc.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℕ)
        MeasurableEquiv.prodAssoc))
      ((mb.prod (md.prod mw)).prod ν) (mb.prod (md.prod (mw.prod ν))) :=
    ((MeasurePreserving.id mb).prod (measurePreserving_prodAssoc md mw ν)).comp
      (measurePreserving_prodAssoc mb (md.prod mw) ν)
  have hi : Integrable (averageIntegrand g) (mb.prod (md.prod (mw.prod ν))) :=
    (integrable_const M).mono' (measurable_averageIntegrand hg).aestronglyMeasurable
      (ae_of_all _ (averageIntegrand_bound hM hgb))
  have hi' : Integrable (fun a : (ℕ × ℕ × Marks H C) × (Ω × ℝ) =>
      averageIntegrand g (a.1.1, a.1.2.1, a.1.2.2, a.2.1, a.2.2))
      ((jointLaw H C D j).prod ν) := hp.integrable_comp_of_integrable hi
  have he' (a : ℕ × ℕ × Marks H C) :
      innerMean (P := P) π wIn g a = innerMean (P := P) π wIn f a := by
    apply integral_congr_ae
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := offsetLaw)).ae (hac.ae_le he)]
      with x hx
    unfold averageIntegrand
    split_ifs <;> first | exact hx _ _ _ _ | rfl
  have hpres := (sampleOrder_preserving mb md mw μ offsetLaw)
  refine ⟨hi'.integral_prod_left.congr (ae_of_all _ he'), ?_⟩
  rw [sampleMean_rep π wIn j he]
  calc
    _ = ∫ a, averageIntegrand g a ∂(mb.prod (md.prod (mw.prod ν))) :=
      hpres.integral_comp' _
    _ = ∫ a : (ℕ × ℕ × Marks H C) × (Ω × ℝ),
          averageIntegrand g (a.1.1, a.1.2.1, a.1.2.2, a.2.1, a.2.2)
          ∂((jointLaw H C D j).prod ν) := (hp.integral_comp' _).symm
    _ = ∫ a, innerMean (P := P) π wIn g a ∂jointLaw H C D j := integral_prod _ hi'
    _ = _ := integral_congr_ae (ae_of_all _ he')

private theorem sampleMean_comparison_order {f : Kernel Ω H C} (hf : HasRepresentative P f) :
    sampleMean (P := P) (D := D) π wIn j f =
      ∫ b, ∫ d, ∫ ξ, ∫ x, ∫ w, averageIntegrand f (b, d, w, x, ξ) ∂marksLaw H C D
        ∂weightedPrefix P π wIn ∂offsetLaw ∂auxiliaryLaw H ∂multiplierLaw H C j := by
  obtain ⟨g, M, hM, hg, hgb, he⟩ := hf
  haveI := CodingRisk.offsetLaw_probability
  let μ := weightedPrefix P π wIn
  let ω := marksLaw H C D
  haveI : IsFiniteMeasure μ := ⟨(weightedPrefix_le_one π wIn).trans_lt ENNReal.one_lt_top⟩
  have hac : μ ≪ P.toPrefixData.reference :=
    (withDensity_absolutelyContinuous _ _).trans
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff)
  rw [sampleMean_nested π wIn j ⟨g, M, hM, hg, hgb, he⟩]
  refine integral_congr_ae (ae_of_all _ fun b => integral_congr_ae (ae_of_all _ fun d => ?_))
  let G (x : Marks H C × Ω × ℝ) := averageIntegrand g (b, d, x.1, x.2.1, x.2.2)
  have hG : Measurable G := (measurable_averageIntegrand hg).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hGb : ∀ x, ‖G x‖ ≤ M := fun _ => averageIntegrand_bound hM hgb _
  have hGae : ∀ᵐ x ∂μ, ∀ w ξ, averageIntegrand f (b, d, w, x, ξ) =
      averageIntegrand g (b, d, w, x, ξ) := by
    filter_upwards [hac.ae_le he] with x hx
    intro w ξ
    unfold averageIntegrand
    split_ifs <;> first | exact (hx _ _ _ _).symm | rfl
  let G' (x : (Marks H C × Ω) × ℝ) := G (x.1.1, x.1.2, x.2)
  have hi : Integrable G (ω.prod (μ.prod offsetLaw)) :=
    (integrable_const M).mono' hG.aestronglyMeasurable (ae_of_all _ hGb)
  have hi' : Integrable G' ((ω.prod μ).prod offsetLaw) :=
    (measurePreserving_prodAssoc ω μ offsetLaw).integrable_comp_of_integrable hi
  calc
    _ = ∫ w, ∫ x : Ω × ℝ, G (w, x) ∂(μ.prod offsetLaw) ∂ω := by
      apply integral_congr_ae
      exact ae_of_all _ fun w => integral_congr_ae
        ((Measure.quasiMeasurePreserving_fst (ν := offsetLaw)).ae hGae |>.mono fun x hx => hx w x.2)
    _ = ∫ y, G y ∂(ω.prod (μ.prod offsetLaw)) := (integral_prod _ hi).symm
    _ = ∫ y, G' y ∂((ω.prod μ).prod offsetLaw) :=
      ((measurePreserving_prodAssoc ω μ offsetLaw).integral_comp' G).symm
    _ = ∫ ξ, ∫ y : Marks H C × Ω, G' (y, ξ) ∂(ω.prod μ) ∂offsetLaw :=
      integral_prod_symm _ hi'
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hi'.swap.prod_right_ae] with ξ hξ
      change Integrable (fun y : Marks H C × Ω => G' (y, ξ)) (ω.prod μ) at hξ
      rw [integral_prod_symm _ hξ]
      exact integral_congr_ae (hGae.mono fun x hx =>
        integral_congr_ae (ae_of_all _ fun w => (hx w ξ).symm))

end Outer

private def areaKernel (O : Observable P) (t : ℝ) : Kernel Ω H C :=
  fun b d x => dilatedRisk O H C b d x.2.1 x.1 x.2.2 t

private def gapKernel (O : Observable P) (t : ℝ) : Kernel Ω H C :=
  fun b d x => areaKernel O t b d x - areaKernel O (t - 1 / 2) b d x

private def residueGainKernel (O : Observable P) (t : ℝ) : Kernel Ω H C :=
  fun b d x => CodingPairGainSpec.boundedGainWeight H C b.val (P.z x.1) * gapKernel O t b d x

private def gainKernel (O : Observable P) (t : ℝ) : Kernel Ω H C :=
  fun b d x => exchangeGain O H C b d x.1 x.2.1 x.2.2 t

private def lossKernel (O : Observable P) (t : ℝ) : Kernel Ω H C :=
  fun b d x => ∑ e ∈ admissiblePairExchanges H C b.val, exchangeWeight P e.1 e.2 x.1 *
    (areaKernel O t b d x - areaKernel O t (b * pairMultiplier e.1) d x)

private def forceKernel (O : Observable P) : Kernel Ω H C :=
  fun b d x => ∑ e ∈ admissiblePairExchanges H C b.val, exchangeWeight P e.1 e.2 x.1 *
    (markCost O H C x.2.1 e.2.1 (P.D ((b * pairMultiplier e.1) * d) x.1) x.2.2 /
      markProbability H D)

private theorem residueGain_hasRepresentative (O : Observable P) (t : ℝ) :
    HasRepresentative P (residueGainKernel (H := H) (C := C) O t) := by
  obtain ⟨g, M, hM, hg, hb, he⟩ :=
    (area_hasRepresentative (H := H) (C := C) O t).sub (area_hasRepresentative O (t - 1 / 2))
  let W (b : ℕ+) (x : Ω × Marks H C × ℝ) :=
    CodingPairGainSpec.boundedGainWeight H C b.val (P.z x.1)
  have hW (b : ℕ+) := CodingPairGain.gainPointwise H C b.val
  refine ⟨fun b d x => W b x * g b d x, M, hM, fun b d =>
    ((hW b).1.comp (P.measurable_z.comp measurable_fst)).mul (hg b d), ?_, ?_⟩
  · intro b d x
    have hw := (hW b).2.1 (P.z x.1)
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ W b x from hw.1)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw.2).trans (hb b d x)
  · filter_upwards [he] with x hx using fun b d w ξ => by
      unfold residueGainKernel gapKernel areaKernel
      rw [hx]

private theorem gap_bounds (O : Observable P) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ x ∂P.toPrefixData.reference, ∀ (b d : ℕ+) (w : Marks H C) ξ,
      gapKernel O t b d (x, w, ξ) ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  refine ae_all_iff.mpr fun b => ae_all_iff.mpr fun d => ?_
  obtain ⟨G, _, hb, he⟩ := gap_representative O b d ht
  exact he.mono fun x hx w ξ =>
    (show G (x, w, ξ) = gapKernel O t b d (x, w, ξ) from hx w ξ) ▸ hb _

open private prefix_supported from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw

private theorem sample_gap_and_gain
    (s : WindowSeed O η) (j : ℕ) [IsProbabilityMeasure (multiplierLaw H C j)]
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)]
    (hJ : 0 < binCount H C) {t : ℝ} (ht : 0 ≤ t) :
    let avg := sampleMean (P := P) (H := H) (C := C) (D := D) s.π₀ s.wIn j
    let h := meanDilatedRisk O s.π₀ s.wIn H C D j
    (h t - h (t - 1 / 2) ∈ Set.Icc (0 : ℝ) (1 / 2)) ∧
    avg (residueGainKernel O t) ≤ avg (gainKernel O t) := by
  dsimp only
  let μ := weightedPrefix P s.π₀ s.wIn
  let ν := weightedSampleLaw P s.π₀ s.wIn H C D j
  haveI := CodingRisk.offsetLaw_probability
  haveI : IsProbabilityMeasure (jointLaw H C D j) := by unfold jointLaw; infer_instance
  haveI : IsFiniteMeasure μ := ⟨(weightedPrefix_le_one s.π₀ s.wIn).trans_lt ENNReal.one_lt_top⟩
  haveI : IsFiniteMeasure ν := by unfold ν weightedSampleLaw; infer_instance
  have hac₀ : μ ≪ P.M unitCutoff := withDensity_absolutelyContinuous _ _
  have hac := hac₀.trans (CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff)
  have hgb := (Measure.quasiMeasurePreserving_fst (ν := (jointLaw H C D j).prod offsetLaw)).ae
    (hac.ae_le (gap_bounds (H := H) (C := C) O ht))
  have hgr : HasRepresentative P (gapKernel (H := H) (C := C) O t) :=
    (area_hasRepresentative O t).sub (area_hasRepresentative O (t - 1 / 2))
  have hgainr : HasRepresentative P (gainKernel (H := H) (C := C) O t) :=
    weighted_exchange_hasRepresentative hJ (fun _ => gapKernel O t) (fun _ => hgr)
  have havg := sampleMean_sub (H := H) (C := C) (D := D) s.π₀ s.wIn j
    (area_hasRepresentative O t) (area_hasRepresentative O (t - 1 / 2))
  constructor
  · change _ - _ ∈ Set.Icc _ _
    rw [← show sampleMean (P := P) (D := D) s.π₀ s.wIn j (gapKernel O t) =
        meanDilatedRisk O s.π₀ s.wIn H C D j t -
          meanDilatedRisk O s.π₀ s.wIn H C D j (t - 1 / 2) from havg]
    have hk : ∀ᵐ a ∂ν, averageIntegrand (gapKernel O t)
        (a.2.1.1, a.2.1.2.1, a.2.1.2.2, a.1, a.2.2) ∈ Set.Icc (0 : ℝ) (1 / 2) := by
      filter_upwards [hgb] with a ha
      dsimp [averageIntegrand]
      split_ifs <;> first | exact ha _ _ _ _ | norm_num
    refine ⟨integral_nonneg_of_ae (hk.mono fun _ h => h.1), ?_⟩
    have hm : ν Set.univ ≤ 1 := by
      change (μ.prod ((jointLaw H C D j).prod offsetLaw)) Set.univ ≤ 1
      rw [← @Set.univ_prod_univ Ω ((ℕ × ℕ × Marks H C) × ℝ), Measure.prod_prod]
      simp only [measure_univ, mul_one]
      exact weightedPrefix_le_one s.π₀ s.wIn
    calc
      _ ≤ ∫ _ : Ω × ((ℕ × ℕ × Marks H C) × ℝ), (1 / 2 : ℝ) ∂ν :=
        integral_mono_ae (sample_integrable s.π₀ s.wIn j hgr) (integrable_const _)
          (hk.mono fun _ h => h.2)
      _ ≤ 1 / 2 := by
        rw [integral_const, measureReal_def, smul_eq_mul]
        exact mul_le_of_le_one_left (by norm_num)
          (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hm)
  · have hu : ∀ᵐ x ∂P.M unitCutoff, P.u x ≤ 1 := by
      have hs : (P.M unitCutoff).restrict (P.toPrefixData.cutoffEvent unitCutoff) =
          P.M unitCutoff := prefix_supported P.toPrefixData unitCutoff
      rw [← hs]
      exact ae_restrict_mem (measurableSet_le P.measurable_u measurable_const)
    have hz : ∀ᵐ x ∂P.M unitCutoff, ∀ p, P.z x p ≠ 0 := by
      refine ae_of_ae_map (p := fun z : ProfiniteInt => ∀ p, z p ≠ 0) P.measurable_z.aemeasurable ?_
      rw [prefix_map_residue]
      exact CodingDraws.translatedCoordinatesNonzero.mono fun z hz p => by simpa using hz 0 p
    have hfst := Measure.quasiMeasurePreserving_fst (μ := μ)
      (ν := (jointLaw H C D j).prod offsetLaw)
    apply integral_mono_ae (sample_integrable s.π₀ s.wIn j (residueGain_hasRepresentative O t))
      (sample_integrable s.π₀ s.wIn j hgainr)
    filter_upwards [hfst.ae (hac₀.ae_le hu), hfst.ae (hac₀.ae_le hz), hgb] with a hau haz hag
    dsimp [averageIntegrand]
    split_ifs with hb hd
    · exact exchangeGain_lower_pointwise O ⟨_, hb⟩ ⟨_, hd⟩ _ _ _ _ hau
        (fun p _ => haz p) (hag _ _ _ _).1
    · exact le_rfl
    · exact le_rfl

private theorem admissible_pos {b : ℕ} (hb : AdmissibleMultiplier H C b) : 0 < b := by
  obtain ⟨k, _, steps, rfl⟩ := hb
  exact Finset.prod_pos fun i _ => (steps i).val.property.pos

private theorem auxiliary_pos {d : ℕ} (hd : d ∈ auxiliaryFactors H) : 0 < d := by
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hd
  exact Finset.prod_pos fun p _ => p.property.pos

section MoveEstimates

variable (s : WindowSeed O η) (j : ℕ)
  [IsProbabilityMeasure (multiplierLaw H C j)] [IsProbabilityMeasure (auxiliaryLaw H)]
  [IsProbabilityMeasure (marksLaw H C D)]

private theorem mean_gain_lower {t c E : ℝ} (ht : 0 ≤ t) (hE : 0 ≤ E)
    (hb : ∀ᵐ b ∂multiplierLaw H C j, AdmissibleMultiplier H C b)
    (hhaar : ∀ b, AdmissibleMultiplier H C b →
      c ≤ ∫ z, CodingPairGainSpec.boundedGainWeight H C b z ∂ProfiniteInt.haar)
    (hsingle : ∀ (b d : ℕ+) (w : Marks H C) (r : ℝ)
      (q : (pool H C → WithTop ℤ) → Set.Icc (0 : ℝ) 1),
      AdmissibleMultiplier H C b.val → d.val ∈ auxiliaryFactors H →
      |integralRisk s H C (b * d) w r (residueTest H C q)| ≤ E) :
    let h := meanDilatedRisk O s.π₀ s.wIn H C D j
    c * (h t - h (t - 1 / 2)) - E / 2 ≤
      sampleMean (P := P) (H := H) (C := C) (D := D) s.π₀ s.wIn j (residueGainKernel O t) := by
  dsimp only
  have hgapR : HasRepresentative P (gapKernel (H := H) (C := C) O t) :=
    (area_hasRepresentative O t).sub (area_hasRepresentative O (t - 1 / 2))
  obtain ⟨hgi, hge⟩ := sampleMean_outer (D := D) s.π₀ s.wIn j hgapR
  obtain ⟨hri, hre⟩ := sampleMean_outer (D := D) s.π₀ s.wIn j
    (residueGain_hasRepresentative (H := H) (C := C) O t)
  haveI : IsProbabilityMeasure (jointLaw H C D j) := by unfold jointLaw; infer_instance
  have hd : ∀ᵐ d ∂auxiliaryLaw H, d ∈ auxiliaryFactors H := by
    refine ae_iff_of_countable.mpr fun d hd => ?_
    by_contra he
    exact hd ((CodingDraws.auxiliaryLawSingleton H d).trans (ite_eq_right he))
  have hb' : ∀ᵐ a ∂jointLaw H C D j, AdmissibleMultiplier H C a.1 :=
    Measure.quasiMeasurePreserving_fst.ae hb
  have hd' : ∀ᵐ a ∂jointLaw H C D j, a.2.1 ∈ auxiliaryFactors H :=
    (Measure.quasiMeasurePreserving_snd.fst).ae hd
  have hh : sampleMean (P := P) (D := D) s.π₀ s.wIn j (gapKernel (H := H) (C := C) O t) =
      meanDilatedRisk O s.π₀ s.wIn H C D j t - meanDilatedRisk O s.π₀ s.wIn H C D j (t - 1 / 2) :=
    sampleMean_sub s.π₀ s.wIn j (area_hasRepresentative O t) (area_hasRepresentative O (t - 1 / 2))
  have hconst : (∫ _ : ℕ × ℕ × Marks H C, E / 2 ∂jointLaw H C D j) = E / 2 := by simp
  rw [← hh, hge, hre, ← integral_const_mul, ← hconst]
  rw [← integral_sub (hgi.const_mul c) (integrable_const _)]
  apply integral_mono_ae ((hgi.const_mul c).sub (integrable_const _)) hri
  filter_upwards [hb', hd'] with a ha hd
  have hposb := admissible_pos ha
  have hposd := auxiliary_pos hd
  simpa only [Pi.sub_apply, innerMean, averageIntegrand, dite_eq_left hposb, dite_eq_left hposd,
    gapKernel, areaKernel, residueGainKernel] using fixed_gain_lower s ⟨a.1, hposb⟩ ⟨a.2.1, hposd⟩ a.2.2 ht hE (hhaar a.1 ha)
    (fun r => hsingle _ _ _ r _ ha hd)

private theorem mean_compare (hcompare : MeanComparison.{v})
    (hH : 0 < H) (hpool : PoolReadable H C) (hθ : markProbability H D ∈ Set.Ioc 0 1)
    (hsep : SeedSeparated s.π₀ H C s.primes)
    (hb : (bins H C).Nonempty) (hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty)
    (hd : (auxiliaryFactors H).Nonempty) (hj : j + 2 ≤ walkLength H C) (t : ℝ) :
    sampleMean (P := P) (D := D) s.π₀ s.wIn j (gainKernel (H := H) (C := C) O t) ≤
      CodingSlotsSpec.exchangeLoss O s.π₀ s.wIn H C D j t +
        CodingForceCostSpec.forcedMarkMean O s.π₀ s.wIn H C D j := by
  have hJ : 0 < binCount H C := Finset.card_pos.mpr hb
  have hA := area_hasRepresentative (H := H) (C := C) O t
  have hA' := area_hasRepresentative (H := H) (C := C) O (t - 1 / 2)
  have hG : HasRepresentative P (gainKernel (H := H) (C := C) O t) :=
    weighted_exchange_hasRepresentative hJ (fun _ => gapKernel O t) (fun _ => hA.sub hA')
  have hL : HasRepresentative P (lossKernel (H := H) (C := C) O t) :=
    weighted_exchange_hasRepresentative hJ (fun e b d x =>
      areaKernel O t b d x - areaKernel O t (b * pairMultiplier e.1) d x) (fun e => by
        apply hA.sub
        obtain ⟨g, M, hM, hg, hgb, he⟩ := hA
        exact ⟨fun b d => g (b * pairMultiplier e.1) d, M, hM, fun b d => hg _ d,
          fun b d x => hgb _ d x, he.mono fun x hx b d w ξ => hx _ d w ξ⟩)
  have hF : HasRepresentative P (forceKernel (H := H) (C := C) (D := D) O) :=
    weighted_exchange_hasRepresentative hJ _ (fun e => cost_hasRepresentative O e.1 e.2)
  have hc := hcompare O s.π₀ s.wIn H C D hH hpool hθ hsep hb hp hd j hj t
  dsimp only at hc
  have heq (b d : ℕ+) (x : Ω) (w : Marks H C) (ξ : ℝ) :
      exchangeLoss O H C D b d x w ξ t = lossKernel O t b d (x, w, ξ) +
        forceKernel (D := D) O b d (x, w, ξ) := by
    simp only [exchangeLoss, lossKernel, forceKernel, mul_add, Finset.sum_add_distrib]
    rfl
  have hsum := sampleMean_add (D := D) s.π₀ s.wIn j hL hF
  rw [← show _ = CodingSlotsSpec.exchangeLoss O s.π₀ s.wIn H C D j t +
      CodingForceCostSpec.forcedMarkMean O s.π₀ s.wIn H C D j from hsum]
  rw [sampleMean_comparison_order s.π₀ s.wIn j hG,
    sampleMean_comparison_order s.π₀ s.wIn j (hL.add hF)]
  have horder (f : Kernel Ω H C) :
      (∫ b, ∫ d, ∫ ξ, ∫ x, ∫ w, averageIntegrand f (b, d, w, x, ξ) ∂marksLaw H C D
        ∂weightedPrefix P s.π₀ s.wIn ∂offsetLaw ∂auxiliaryLaw H ∂multiplierLaw H C j) =
      (∫ b, ∫ d, if hb : 0 < b then if hd : 0 < d then
        (∫ ξ, ∫ x, ∫ w, f ⟨b, hb⟩ ⟨d, hd⟩ (x, w, ξ) ∂marksLaw H C D
          ∂weightedPrefix P s.π₀ s.wIn ∂offsetLaw)
        else 0 else 0 ∂auxiliaryLaw H ∂multiplierLaw H C j) := by
    refine integral_congr_ae (ae_of_all _ fun b => integral_congr_ae (ae_of_all _ fun d => ?_))
    dsimp only [averageIntegrand]
    split_ifs <;> simp
  rw [horder, horder]
  have hint (b d : ℕ+) :
      (∫ ξ, ∫ x, ∫ w, exchangeLoss O H C D b d x w ξ t ∂marksLaw H C D
        ∂weightedPrefix P s.π₀ s.wIn ∂offsetLaw) =
      (∫ ξ, ∫ x, ∫ w, lossKernel O t b d (x, w, ξ) + forceKernel (D := D) O b d (x, w, ξ)
        ∂marksLaw H C D ∂weightedPrefix P s.π₀ s.wIn ∂offsetLaw) :=
    integral_congr_ae (ae_of_all _ fun ξ => integral_congr_ae (ae_of_all _ fun x =>
      integral_congr_ae (ae_of_all _ fun w => heq b d x w ξ)))
  refine hc.trans (le_of_eq ?_)
  refine integral_congr_ae (ae_of_all _ fun b => integral_congr_ae (ae_of_all _ fun d => ?_))
  by_cases hbpos : 0 < b
  · by_cases hdpos : 0 < d
    · simp only [dite_eq_left hbpos, dite_eq_left hdpos]
      exact hint ⟨b, hbpos⟩ ⟨d, hdpos⟩
    · simp only [dite_eq_left hbpos, dite_eq_right hdpos]
  · simp only [dite_eq_right hbpos]

end MoveEstimates

private theorem slot_error_eventually (C D : ℝ) (hD : 1 < D) (hCD : D + 20 < C)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ j, walkLength H C / 2 ≤ j →
      (binCount H C : ℝ) * walkLength H C *
        CodingSlotsSpec.slotTail (2 * Real.log 2 - 1) H C j ≤ δ := by
  have hc := CodingSlots.occupancyExponent_pos
  have hd := CodingSlots.exceptionalDecay _ C D hc hD hCD
  have hlog : Tendsto logHeight atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hd.eventually (eventually_lt_nhds hδ), hlog.eventually_ge_atTop 1]
    with H hh hL j hj
  have hθ : 0 ≤ markProbability H D := (CodingDraws.markProbability_mem_Icc hL hD).1
  refine le_trans ?_ (le_of_lt hh)
  apply mul_le_mul
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (inv_nonneg.mpr hθ)) (Nat.cast_nonneg _)
  · exact CodingSlots.slotTail_antitone hc.le H C hj
  · unfold CodingSlotsSpec.slotTail
    positivity
  · exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hθ))

set_option maxHeartbeats 1000000 in
theorem move_conditional (hanti : MeanAntitone.{v}) (hcomparison : MeanComparison.{v})
    (hforce : CodingForceCostSpec.forcedMarkBoundStatement.{v})
    (hsingle : CodingSingleSpec.SingleStatement.{v}) : CodingMoveSpec.MoveStatement.{v} := by
  obtain ⟨c₃, hc₃, hc₃lower⟩ := CodingPairGain.boundedGainWeight_lower
  let c : ℝ := min (1 / 2) (c₃ / 2)
  refine ⟨c, 8, lt_min (by norm_num) (by positivity),
    (min_le_left _ _).trans_lt (by norm_num), by norm_num, ?_⟩
  intro Ω mΩ P O η s
  obtain ⟨Q, hQ, O', hV, hχ, hl, hforced⟩ := hforce O s
  refine ⟨Q, hQ, O', hV, hχ, hl, ?_⟩
  let a := windowSeed s hQ hl
  have ha := windowSeed_entropy s hQ hl
  intro C D hD hCD ε hε
  let δ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlog : Tendsto logHeight atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [CodingBins.validDraws C D hD hCD,
    CodingBins.separatedPrimes C D hD hCD s.primes,
    hlog.eventually_ge_atTop 1, eventually_gt_atTop (0 : ℕ),
    hforced C D hD hCD δ hδ,
    hsingle a ha C D hD hCD δ hδ,
    CodingSlots.exchangeLossBound O' s.π₀ s.wIn C D hD hCD,
    hc₃lower C D hD hCD,
    slot_error_eventually C D hD hCD hδ] with H hvalid hsep hL hH hcost htest hloss hhaar htail
  obtain ⟨hb, hp, hd, _, hbLaw, hdLaw, hwLaw, _⟩ := hvalid
  haveI := hdLaw
  haveI := hwLaw
  haveI : IsProbabilityMeasure (marksLaw H C D) := by unfold marksLaw; infer_instance
  have hpool : PoolReadable H C := fun p hp => by
    exact_mod_cast hsep.2.2 p (Finset.mem_union_left _ hp)
  have hseed : SeedSeparated s.π₀ H C s.primes :=
    ⟨s.divisor_primes, (Finset.disjoint_union_left.mp hsep.2.1).1.symm⟩
  have hθ : markProbability H D ∈ Set.Ioc 0 1 :=
    ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _, (CodingDraws.markProbability_mem_Icc hL hD).2⟩
  intro j hj hj' t ht ht'
  haveI := hbLaw j
  let h := meanDilatedRisk O' s.π₀ s.wIn H C D
  have hJ : 0 < binCount H C := Finset.card_pos.mpr hb
  have hadm := CodingDraws.multiplierLaw_ae_admissible (by omega : j ≤ walkLength H C) hb hp
  have ⟨hgap, hgain⟩ := sample_gap_and_gain (D := D) a j hJ ht
  have hlower := mean_gain_lower (D := D) a j ht
    (show 0 ≤ 8 * Real.sqrt η + δ by positivity) hadm hhaar htest
  have hcompare := mean_compare (D := D) a j hcomparison hH hpool hθ hseed hb hp hd hj' t
  have hanti' := hanti O' s.π₀ s.wIn H C D hH hb hp hd hθ hpool t
  have hj₁ : j ≤ j + 1 := by omega
  have hj₂ : j ≤ j + 2 := by omega
  have hm : h (j + 1) t ≤ h j t := hanti' (show j ∈ Set.Iic _ from by
    change j ≤ walkLength H C; omega) (show j + 1 ∈ Set.Iic _ from by
    change j + 1 ≤ walkLength H C; omega) hj₁
  have hn : h (j + 2) t ≤ h j t := hanti' (show j ∈ Set.Iic _ from by
    change j ≤ walkLength H C; omega) hj' hj₂
  have htail' := htail j hj
  have hloss' := hloss j hj hj' t ht ht'
  have hcost' := hcost j hj hj'
  change h (j + 2) t ≤ (1 - c) * h j t + c * h j (t - 1 / 2) + 8 * Real.sqrt η + ε
  have hwalk := walk_arithmetic hm hn hgap.1 hgap.2 s.eta_pos hδ hc₃
    (show c₃ * (h j t - h j (t - 1 / 2)) - (4 * Real.sqrt η + δ) ≤
      sampleMean (P := Q) (D := D) s.π₀ s.wIn j (gainKernel O' t) by
        dsimp only at hlower
        have hh := hlower.trans hgain
        change c₃ * (h j t - h j (t - 1 / 2)) - (8 * Real.sqrt η + δ) / 2 ≤
          sampleMean (P := Q) (D := D) s.π₀ s.wIn j (gainKernel O' t) at hh
        linarith only [hh, hδ])
    hcompare
    (show CodingSlotsSpec.exchangeLoss O' s.π₀ s.wIn H C D j t ≤
      (h j t - h (j + 1) t) + 2 * (h (j + 1) t - h (j + 2) t) + δ by
      dsimp only at hloss'
      linarith)
    hcost'
  change h (j + 2) t ≤ (1 - c) * h j t + c * h j (t - 1 / 2) +
    8 * Real.sqrt η + 2 * δ at hwalk
  rwa [show 2 * δ = ε by dsimp [δ]; ring] at hwalk

end
end OrdinaryV89.CodingMove

universe v8_closure_903fedecf4f220f7_u0
theorem _root_.«OrdinaryV89».«CodingMove».«move» : _root_.«OrdinaryV89».«CodingMoveSpec».«MoveStatement».{v8_closure_903fedecf4f220f7_u0} :=
  @_root_.«OrdinaryV89».«CodingMove».«move_conditional».{v8_closure_903fedecf4f220f7_u0} (@_root_.«OrdinaryV89».«CodingExchange».«meanAntitone».{v8_closure_903fedecf4f220f7_u0}) (@_root_.«OrdinaryV89».«CodingExchange».«meanComparison».{v8_closure_903fedecf4f220f7_u0}) (@_root_.«OrdinaryV89».«CodingForceCost».«forcedMarkBound».{v8_closure_903fedecf4f220f7_u0}) (@_root_.«OrdinaryV89».«CodingSingle».«single».{v8_closure_903fedecf4f220f7_u0})
