import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingExchange
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPairData
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBounds
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDilate
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMarkChange
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace OrdinaryV89.CodingExchange

open CodingModelSpec CodingObservableSpec CodingDrawsSpec CodingRiskSpec CodingPairDataSpec
  CodingVersionsSpec CodingMarkChangeSpec CodingRawSpec CodingExchangeSpec

noncomputable section

open private inverse_preserving from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
open private time_positive coordinates_nonzero from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDilate
open private valuation_mul_prime prime_mul_coord_ne from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingScores
open private area_bounds cost_bounds upperProbability singleMark_support
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMarkChange

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : PrefixModel Ω}
variable {H : ℕ} {C₀ D₀ : ℝ} {primes : Finset Nat.Primes}

private theorem reference_dilate (P : PrefixModel Ω) (a : ℕ+) :
    QuasiMeasurePreserving (P.D a) P.toPrefixData.reference P.toPrefixData.reference :=
  (CodingRaw.dilationNonsingular P.toPrefixData a (P.dilation_law a)).2

private theorem measurable_exchangeDomain (P : PrefixModel Ω) (r q : PrimePair H C₀) :
    MeasurableSet (exchangeDomain P r q) := by
  exact (CodingModel.measurable_phase P.toPrefixData (pairMultiplier q)).inter
    (measurableSet_le (P.measurable_u.mul_const _) measurable_const)

private def commonCutoff (r q : PrimePair H C₀) : Cutoff :=
  ⟨min (1 / (pairProduct r : ℝ)) (1 / (pairProduct q : ℝ)), by
    exact lt_min (one_div_pos.mpr (Nat.cast_pos.mpr (pairProduct_pos r)))
      (one_div_pos.mpr (Nat.cast_pos.mpr (pairProduct_pos q)))⟩

private theorem cutoff_preimage (P : PrefixModel Ω) (r q : PrimePair H C₀) :
    P.D (pairMultiplier q) ⁻¹' (P.toPrefixData.cutoffEvent unitCutoff ∩
      {x | P.u x * (pairProduct r : ℝ) ≤ (pairProduct q : ℝ)}) =
        P.toPrefixData.cutoffEvent (commonCutoff r q) := by
  ext x
  have hr : (0 : ℝ) < pairProduct r := Nat.cast_pos.mpr (pairProduct_pos r)
  have hq : (0 : ℝ) < pairProduct q := Nat.cast_pos.mpr (pairProduct_pos q)
  change (P.u (P.D (pairMultiplier q) x) ≤ 1 ∧
    P.u (P.D (pairMultiplier q) x) * (pairProduct r : ℝ) ≤ (pairProduct q : ℝ)) ↔
    P.u x ≤ min (1 / (pairProduct r : ℝ)) (1 / (pairProduct q : ℝ))
  rw [P.dilate_u, le_min_iff, le_div_iff₀ hr, le_div_iff₀ hq]
  change ((pairProduct q : ℝ) * P.u x ≤ 1 ∧
    (pairProduct q : ℝ) * P.u x * (pairProduct r : ℝ) ≤ (pairProduct q : ℝ)) ↔ _
  rw [mul_assoc, mul_le_iff_le_one_right hq, mul_comm (pairProduct q : ℝ) (P.u x), and_comm]

private theorem lower_dilation (P : PrefixModel Ω) (r q : PrimePair H C₀) :
    MeasurePreserving (P.D (pairMultiplier q))
      ((raw P.toPrefixData).restrict (P.toPrefixData.cutoffEvent (commonCutoff r q)))
      ((P.M unitCutoff).restrict (exchangeDomain P r q)) := by
  let A : Set Ω := {x | P.u x * (pairProduct r : ℝ) ≤ (pairProduct q : ℝ)}
  have hA : MeasurableSet A :=
    measurableSet_le (P.measurable_u.mul_const _) measurable_const
  have hcut : MeasurableSet (P.toPrefixData.cutoffEvent unitCutoff) :=
    measurableSet_le P.measurable_u measurable_const
  have hp := CodingRaw.dilationRestriction P.toPrefixData (pairMultiplier q)
    (P.dilation_law _) (P.toPrefixData.cutoffEvent unitCutoff ∩ A) (hcut.inter hA)
  rw [cutoff_preimage P r q] at hp
  rw [show (P.toPrefixData.cutoffEvent unitCutoff ∩ A) ∩
      P.toPrefixData.phase (pairMultiplier q) =
      exchangeDomain P r q ∩ P.toPrefixData.cutoffEvent unitCutoff by
        ext x
        change (_ ∧ _ ) ∧ _ ↔ (_ ∧ _) ∧ _
        tauto] at hp
  rw [← Measure.restrict_restrict (measurable_exchangeDomain P r q),
    CodingRaw.restrictRaw P.toPrefixData unitCutoff] at hp
  simpa [unitCutoff] using hp

private theorem inverse_left_raw (P : PrefixModel Ω) (a : ℕ+) :
    (inverse P.toPrefixData a (P.dilationInverse a)) ∘ P.D a =ᵐ[raw P.toPrefixData] id := by
  classical
  filter_upwards [(CodingRaw.nullEquivalence P.toPrefixData).1.ae_le
    (P.dilationInverse a).left_inverse] with x hx
  obtain ⟨hx, he⟩ := hx
  simpa only [Function.comp_apply, id_eq, inverse, dite_eq_left hx] using he

private theorem unweighted_exchange (P : PrefixModel Ω) (r q : PrimePair H C₀) :
    MeasurePreserving (exchangeMap P r q) ((P.M unitCutoff).restrict (exchangeDomain P r q))
      ((P.M unitCutoff).restrict (exchangeDomain P q r)) := by
  let ν := (raw P.toPrefixData).restrict (P.toPrefixData.cutoffEvent (commonCutoff r q))
  have hq : MeasurePreserving (P.D (pairMultiplier q)) ν _ := lower_dilation P r q
  have hr : MeasurePreserving (P.D (pairMultiplier r)) ν
      ((P.M unitCutoff).restrict (exchangeDomain P q r)) := by
    simpa only [ν, commonCutoff, min_comm] using lower_dilation P q r
  have hi := inverse_preserving P.toPrefixData (pairMultiplier q)
    (P.dilation_law _) (P.dilationInverse _)
  have hm : Measurable (exchangeMap P r q) := (P.measurable_D _).comp hi.measurable
  refine ⟨hm, ?_⟩
  rw [← hq.map_eq, Measure.map_map hm hq.measurable, ← hr.map_eq]
  apply Measure.map_congr
  filter_upwards [(Measure.absolutelyContinuous_restrict (s := P.toPrefixData.cutoffEvent (commonCutoff r q))).ae_le
    (inverse_left_raw P (pairMultiplier q))]
    with y hy
  exact congrArg (P.D (pairMultiplier r)) hy

private theorem pairSeedStable (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) (hs : SeedSeparated π H C₀ primes)
    (r : PrimePair H C₀) (z : ProfiniteInt) :
    CodingWeightSpec.weight π wIn (((pairProduct r : ℕ) : ProfiniteInt) * z) =
      CodingWeightSpec.weight π wIn z := by
  apply (CodingBounds.dilation π wIn hs.1 (pairMultiplier r) _).1
  intro p hp hd
  change p.val ∣ r.1.val.val * r.2.val.val at hd
  have he := (Nat.Prime.dvd_mul p.property).mp hd
  apply Finset.disjoint_left.mp hs.2 hp
  rcases he with h | h
  · have e : p = r.1.val := Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq p.property r.1.val.property).mp h)
    exact e ▸ r.1.property
  · have e : p = r.2.val := Subtype.ext
      ((Nat.prime_dvd_prime_iff_eq p.property r.2.val.property).mp h)
    exact e ▸ r.2.property

private theorem weighted_map {μ ν : Measure Ω} {f : Ω → Ω}
    (h : MeasurePreserving f μ ν) {g : Ω → ℝ≥0∞} (hg : Measurable g) :
    MeasurePreserving f (μ.withDensity (g ∘ f)) (ν.withDensity g) := by
  refine ⟨h.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply h.measurable hA, withDensity_apply _ (h.measurable hA),
    withDensity_apply _ hA, ← h.map_eq, Measure.restrict_map h.measurable hA,
    lintegral_map hg h.measurable]
  rfl

private theorem valuation_pair (r : PrimePair H C₀) (z : ProfiniteInt)
    (hz : ∀ p : Nat.Primes, z p ≠ 0) :
    totalValuation H C₀ (((pairProduct r : ℕ) : ProfiniteInt) * z) =
      totalValuation H C₀ z + 2 := by
  classical
  have h (p : pool H C₀) :
      valuationNat p.val (((pairProduct r : ℕ) : ProfiniteInt) * z) =
        valuationNat p.val z + (if r.2 = p then 1 else 0) +
          (if r.1 = p then 1 else 0) := by
    unfold pairProduct
    rw [Nat.cast_mul, mul_assoc, valuation_mul_prime r.1.val p.val _
      (prime_mul_coord_ne r.2.val p.val z (hz _)), valuation_mul_prime r.2.val p.val z (hz _)]
    simp only [Subtype.coe_inj]
  unfold totalValuation
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem exchanged_dilation (P : PrefixModel Ω) (b d : ℕ+) (r q : PrimePair H C₀) :
    ∀ᵐ x ∂P.toPrefixData.reference.restrict (exchangeDomain P r q),
      P.D (pairMultiplier q) (P.D (b * d) (exchangeMap P r q x)) =
        P.D ((b * pairMultiplier r) * d) x := by
  have hsub : exchangeDomain P r q ⊆ P.toPrefixData.phase (pairMultiplier q) :=
    fun _ hx => hx.1
  filter_upwards [Measure.restrict_mono hsub le_rfl |> Measure.absolutelyContinuous_of_le |>.ae_le
    (P.dilationInverse (pairMultiplier q)).right_inverse,
    ae_restrict_mem (μ := P.toPrefixData.reference) (measurable_exchangeDomain P r q)]
    with x he hx
  have hxq := hsub hx
  have hright : P.D (pairMultiplier q)
      (inverse P.toPrefixData (pairMultiplier q) (P.dilationInverse _) x) = x := by
    simpa only [inverse, dite_eq_left hxq] using he hxq
  have hmul (a c : ℕ+) (y : Ω) : P.D a (P.D c y) = P.D (a * c) y :=
    congrFun (P.dilate_mul a c) y
  simp only [exchangeMap, Function.comp_apply, hmul]
  rw [show pairMultiplier q * (b * d * pairMultiplier r) =
    (b * pairMultiplier r * d) * pairMultiplier q by ac_rfl, ← hmul, hright]

set_option maxHeartbeats 1000000 in
theorem exchangeTransport : ExchangeTransport := by
  intro Ω _ P primes π wIn H C₀ hs b r q _
  let μ := (P.M unitCutoff).restrict (exchangeDomain P r q)
  let ν := (P.M unitCutoff).restrict (exchangeDomain P q r)
  let g := fun x => ENNReal.ofReal (CodingWeightSpec.weight π wIn (P.z x))
  have h := unweighted_exchange P r q
  have hg : Measurable g := ((CodingWeight.measurable_weight π wIn).comp P.measurable_z).ennreal_ofReal
  have hq := lower_dilation P r q
  have hp : ∀ᵐ y ∂(raw P.toPrefixData).restrict
      (P.toPrefixData.cutoffEvent (commonCutoff r q)),
      exchangeMap P r q (P.D (pairMultiplier q) y) = P.D (pairMultiplier r) y := by
    filter_upwards [(Measure.absolutelyContinuous_restrict (s := P.toPrefixData.cutoffEvent (commonCutoff r q))).ae_le
      (inverse_left_raw P (pairMultiplier q))]
      with y hy
    exact congrArg (P.D (pairMultiplier r)) hy
  have he : ∀ᵐ x ∂μ, g (exchangeMap P r q x) = g x ∧
      totalValuation H C₀ (P.z (exchangeMap P r q x)) = totalValuation H C₀ (P.z x) := by
    change ∀ᵐ x ∂((P.M unitCutoff).restrict (exchangeDomain P r q)), _
    rw [← hq.map_eq]
    apply (ae_map_iff hq.measurable.aemeasurable
      ((MeasurableSet.inter
        (measurableSet_eq_fun (hg.comp h.measurable) hg)
        (measurableSet_eq_fun ((CodingDraws.measurable_totalValuation H C₀).comp
          (P.measurable_z.comp h.measurable)) ((CodingDraws.measurable_totalValuation H C₀).comp
            P.measurable_z))))).mpr
    have hn := (CodingRaw.nullEquivalence P.toPrefixData).1.ae_le (coordinates_nonzero P)
    filter_upwards [hp, (Measure.absolutelyContinuous_restrict
      (s := P.toPrefixData.cutoffEvent (commonCutoff r q))).ae_le hn] with y hy hny
    have hn' (p : Nat.Primes) : P.z y p ≠ 0 := by simpa using hny 0 p
    change g (exchangeMap P r q (P.D (pairMultiplier q) y)) = g (P.D (pairMultiplier q) y) ∧
      totalValuation H C₀ (P.z (exchangeMap P r q (P.D (pairMultiplier q) y))) =
        totalValuation H C₀ (P.z (P.D (pairMultiplier q) y))
    rw [hy]
    constructor
    · dsimp only [g]
      rw [P.toPrefixData.dilate_z, P.toPrefixData.dilate_z]
      exact congrArg ENNReal.ofReal ((pairSeedStable π wIn hs r _).trans
        (pairSeedStable π wIn hs q _).symm)
    · rw [P.toPrefixData.dilate_z, P.toPrefixData.dilate_z]
      exact (valuation_pair r _ hn').trans (valuation_pair q _ hn').symm
  have hwt : MeasurePreserving (exchangeMap P r q)
      (μ.withDensity (fun x => g (exchangeMap P r q x))) (ν.withDensity g) := weighted_map h hg
  rw [withDensity_congr_ae (he.mono fun _ hx => hx.1)] at hwt
  have heq (r q : PrimePair H C₀) :
      (weightedPrefix P π wIn).restrict (exchangeDomain P r q) =
        ((P.M unitCutoff).restrict (exchangeDomain P r q)).withDensity g :=
    restrict_withDensity (measurable_exchangeDomain P r q) g
  dsimp only
  rw [heq r q, heq q r]
  refine ⟨hwt, ?_⟩
  have hout : ∀ᵐ x ∂ν, x ∈ exchangeDomain P q r :=
    ae_restrict_mem (measurable_exchangeDomain P q r)
  have hin : ∀ᵐ x ∂μ, x ∈ exchangeDomain P r q :=
    ae_restrict_mem (measurable_exchangeDomain P r q)
  apply (withDensity_absolutelyContinuous μ g).ae_le
  filter_upwards [he, hin, h.quasiMeasurePreserving.ae hout] with x hx hxr hxq
  refine ⟨hx.2, ?_⟩
  classical
  unfold exchangeWeight
  rw [ite_eq_left (show PairDivides r (P.z (exchangeMap P r q x)) ∧
    P.u (exchangeMap P r q x) * (pairProduct q : ℝ) ≤ (pairProduct r : ℝ) from hxq),
    ite_eq_left (show PairDivides q (P.z x) ∧ P.u x * (pairProduct r : ℝ) ≤
      (pairProduct q : ℝ) from hxr)]
  congr 1
  · unfold pairCoefficient
    by_cases hh : pairBinIndex q = pairBinIndex r
    · simp only [hh, ite_true, max_comm]
    · simp only [hh, Ne.symm hh, ite_false]
  · unfold totalValuationAtLeastOne
    rw [hx.2]

private theorem markLaw_support (H : ℕ) (C₀ D₀ : ℝ)
    (hθ : markProbability H D₀ ∈ Ioc 0 1) :
    ∀ᵐ w ∂marksLaw H C₀ D₀, ∀ p, w p ∈ Icc (0 : ℝ) 1 := by
  letI := CodingDraws.singleMarkLawProbability H D₀ ⟨hθ.1.le, hθ.2⟩
  exact ae_all_iff.mpr fun p =>
    (measurePreserving_eval (fun _ : pool H C₀ => singleMarkLaw H D₀) p).quasiMeasurePreserving.ae
      (singleMark_support H D₀)

private theorem upperLaw_support (p : pool H C₀) (hθ : markProbability H D₀ ∈ Ioc 0 1) :
    (∀ᵐ w ∂upperMarksLaw H C₀ D₀ p, ∀ q, w q ∈ Icc (0 : ℝ) 1 ∧ (q = p → 1 / 2 ≤ w q)) := by
  classical
  let ν (q : pool H C₀) := if q = p then upperMarkLaw else singleMarkLaw H D₀
  letI : ∀ q, IsProbabilityMeasure (ν q) := fun q => by
    by_cases he : q = p
    · simpa [ν, he] using upperProbability
    · simpa [ν, he] using CodingDraws.singleMarkLawProbability H D₀ ⟨hθ.1.le, hθ.2⟩
  apply ae_all_iff.mpr
  intro q
  change ∀ᵐ w ∂Measure.pi ν, _
  exact (measurePreserving_eval ν q).quasiMeasurePreserving.ae (p := fun z =>
    z ∈ Icc (0 : ℝ) 1 ∧ (q = p → 1 / 2 ≤ z)) (by
  by_cases he : q = p
  · simp only [ν, he, ite_true, true_implies]
    have hh : ∀ᵐ y ∂upperMarkLaw, y ∈ Icc (1 / 2 : ℝ) 1 :=
      Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
    exact hh.mono fun y hy => ⟨⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hy.1, hy.2⟩, hy.1⟩
  · simpa [ν, he] using singleMark_support H D₀)

private theorem area_time_mono (O : Observable P) (y : Ω) (hy : GoodPoint O H y)
    (w : Marks H C₀) (ξ : ℝ) :
    Monotone (integratedRisk O H C₀ w y ξ) := by
  intro s t hst
  have hm : Monotone (risk O H C₀ w y ξ) := by
    intro a b hab
    exact hy.2.2 (Finset.monotone_filter_right _ fun _ _ h => hab.trans h)
  simpa only [integratedRisk] using
    intervalIntegral.integral_mono_interval
      (μ := volume) (f := risk O H C₀ w y ξ)
      le_rfl (le_max_right s 0) (max_le_max_right 0 hst)
      (Eventually.of_forall (fun _ => (hy.1 _).1)) hm.intervalIntegrable

theorem differenceNonnegative : DifferenceNonnegative := by
  intro Ω _ P O H C₀ hH hpool
  let G := fun y => GoodPoint O H y ∧
    ∀ (p : pool H C₀) (w : Marks H C₀), (∀ q, w q ∈ Icc 0 1) →
      ∀ ξ ∈ Ico (0 : ℝ) 1, ∀ t, integratedRisk O H C₀ w
        (P.D ⟨p.val.val, p.val.property.pos⟩ y) ξ t ≤ integratedRisk O H C₀ w y ξ (t - w p)
  have hg : ∀ᵐ y ∂P.toPrefixData.reference, G y := by
    filter_upwards [CodingMarkChange.goodPoints O H, CodingDilate.dilationComparisons O H hH]
      with y hy hd
    exact ⟨hy, fun p w hw ξ hξ => (hd C₀ hpool p w hw ξ hξ).2⟩
  have hall := ae_all_iff.mpr fun a : ℕ+ => (reference_dilate P a).ae hg
  filter_upwards [hall] with x hx b d r w hw ξ hξ t
  let a (p : pool H C₀) : ℕ+ := ⟨p.val.val, p.val.property.pos⟩
  have hmul (c e : ℕ+) (y : Ω) : P.D c (P.D e y) = P.D (c * e) y :=
    congrFun (P.dilate_mul c e) y
  have h := ((hx (b * d)).2 r.2 w hw ξ hξ t).trans
    (area_time_mono O _ (hx (b * d)).1 w ξ (sub_le_self _ (hw r.2).1))
  have h' := ((hx (a r.2 * (b * d))).2 r.1 w hw ξ hξ t).trans
    (area_time_mono O _ (hx (a r.2 * (b * d))).1 w ξ (sub_le_self _ (hw r.1).1))
  change 0 ≤ _ - _
  apply sub_nonneg.mpr
  unfold dilatedRisk
  change integratedRisk O H C₀ w (P.D (a r.2) (P.D (b * d) x)) ξ t ≤ _ at h
  change integratedRisk O H C₀ w (P.D (a r.1) (P.D (a r.2 * (b * d)) x)) ξ t ≤ _ at h'
  rw [hmul] at h
  rw [hmul] at h'
  have he : a r.1 * (a r.2 * (b * d)) = (b * pairMultiplier r) * d := by
    have : pairMultiplier r = a r.1 * a r.2 := rfl
    rw [this]
    ac_rfl
  rw [he] at h'
  exact h'.trans h

theorem forcedComparison : ForcedComparison := by
  intro Ω _ P O H C₀ D₀ hH hpool hθ b d r q
  let A := exchangeDomain P r q
  let y (x : Ω) := P.D (b * d) (exchangeMap P r q x)
  let z (x : Ω) := P.D ((b * pairMultiplier r) * d) x
  have hs : A ⊆ P.toPrefixData.phase (pairMultiplier q) := fun _ hx => hx.1
  have hi := (CodingRaw.inverseNonsingular P.toPrefixData (pairMultiplier q)
    (P.dilation_law _) (P.dilationInverse _)).2
  have hy : QuasiMeasurePreserving y (P.toPrefixData.reference.restrict A)
      P.toPrefixData.reference :=
    ((reference_dilate P (b * d)).comp ((reference_dilate P (pairMultiplier r)).comp hi)).mono_left
      (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hs le_rfl))
  have hz := (reference_dilate P ((b * pairMultiplier r) * d)).mono_left
    (Measure.absolutelyContinuous_restrict (s := A))
  have hd := hy.ae (CodingDilate.dilationComparisons O H hH)
  let c : ℕ+ := ⟨q.2.val.val, q.2.val.property.pos⟩
  have hdc := hy.ae ((reference_dilate P c).ae (CodingDilate.dilationComparisons O H hH))
  filter_upwards [hd, hdc, hy.ae (CodingMarkChange.goodPoints O H),
    hz.ae (CodingMarkChange.goodPoints O H), hy.ae (time_positive P), hz.ae (time_positive P),
    exchanged_dilation P b d r q] with x hdx hdcx hyx hzx huy huz hex ξ hξ t
  change (∫ w, integratedRisk O H C₀ w (z x) ξ t ∂marksLaw H C₀ D₀) ≤
    (∫ w, integratedRisk O H C₀ w (y x) ξ (t - 1 / 2) ∂marksLaw H C₀ D₀) +
      (∫ w, markCost O H C₀ w q.1 (z x) ξ ∂marksLaw H C₀ D₀) / markProbability H D₀
  have hL := CodingMarkChange.markChange O H C₀ D₀ q.1 (z x) hzx ξ t hH huz hξ hθ
  have hR := CodingMarkChange.markChange O H C₀ D₀ q.1 (y x) hyx ξ (t - 1 / 2) hH huy hξ hθ
  have hmid := integral_mono_ae hL.2.1 hR.2.1 (by
    filter_upwards [upperLaw_support (H := H) (D₀ := D₀) q.1 hθ] with w hw
    have he : (⟨q.1.val.val, q.1.val.property.pos⟩ : ℕ+) *
        ⟨q.2.val.val, q.2.val.property.pos⟩ = pairMultiplier q := rfl
    let a : ℕ+ := ⟨q.1.val.val, q.1.val.property.pos⟩
    have he' : P.D a (P.D c (y x)) = z x := by
      have hm : P.D a (P.D c (y x)) = P.D (a * c) (y x) :=
        congrFun (P.dilate_mul a c) (y x)
      exact hm.trans (by rw [show a * c = pairMultiplier q from he]; exact hex)
    have h1 := (hdcx C₀ hpool q.1 w (fun p => (hw p).1) ξ hξ).2 t
    have h2 := (hdx C₀ hpool q.2 w (fun p => (hw p).1) ξ hξ).2 (t - w q.1)
    change integratedRisk O H C₀ w (z x) ξ t ≤ _
    rw [← he']
    exact (h1.trans h2).trans (area_time_mono O _ hyx w ξ (by
      linarith [(hw q.1).2 rfl, (hw q.2).1.1])))
  have hL' := hL.2.2.2.2
  have hR' := hR.2.2.2.1
  simp only [div_eq_inv_mul, mul_one] at hL' hR' hmid ⊢
  linarith only [hL', hR', hmid]

private theorem weighted_ac (P : PrefixModel Ω) (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) :
    weightedPrefix P π wIn ≪ P.toPrefixData.reference :=
  (withDensity_absolutelyContinuous _ _).trans
    (CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff)

private theorem weighted_mass (P : PrefixModel Ω) (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) : weightedPrefix P π wIn univ ≤ 1 := by
  rw [CodingPairData.weightedPrefix_mass]
  have h := (CodingBounds.integral_weight π wIn).1
  have hm := (CodingBounds.integral_weight π wIn).2
  have hg := CodingWeight.measurable_weight π wIn
  have hl : ∫⁻ z, ENNReal.ofReal (CodingWeightSpec.weight π wIn z) ∂ProfiniteInt.haar =
      ENNReal.ofReal (∫ z, CodingWeightSpec.weight π wIn z ∂ProfiniteInt.haar) := by
    apply (ofReal_integral_eq_lintegral_ofReal _ (Eventually.of_forall
      (CodingBounds.nonnegative π wIn))).symm
    refine Integrable.of_bound hg.aestronglyMeasurable
      (∑ a ∈ π.mass.support, ((a : ℕ) : ℝ) * π.mass a) (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (CodingBounds.nonnegative π wIn z)]
    unfold CodingWeightSpec.weight
    apply Finset.sum_le_sum
    intro a _
    split
    · exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (π.nonneg _)) (wIn.bounds _).2
    · exact mul_nonneg (Nat.cast_nonneg _) (π.nonneg _)
  rw [hl, h]
  simpa using ENNReal.ofReal_le_ofReal hm

private theorem prod_completion_le {Y : Type*} [mY : MeasurableSpace Y]
    (μ : Measure Ω) (ν : Measure Y) [SFinite ν] :
    (inferInstance : MeasurableSpace (NullMeasurableSpace Ω μ)).prod mY ≤
      (inferInstance : MeasurableSpace (NullMeasurableSpace (Ω × Y) (μ.prod ν))) := by
  apply sup_le
  · intro s hs
    obtain ⟨a, ha, rfl⟩ := hs
    change @NullMeasurableSet (Ω × Y) (mΩ.prod mY) (Prod.fst ⁻¹' a) (μ.prod ν)
    have hq : @QuasiMeasurePreserving (Ω × Y) Ω mΩ (mΩ.prod mY) Prod.fst (μ.prod ν) μ :=
      Measure.quasiMeasurePreserving_fst
    exact (show @NullMeasurableSet Ω mΩ a μ from ha).preimage hq
  · intro s hs
    obtain ⟨a, ha, rfl⟩ := hs
    change @NullMeasurableSet (Ω × Y) (mΩ.prod mY) (Prod.snd ⁻¹' a) (μ.prod ν)
    exact (measurable_snd ha).nullMeasurableSet

private theorem measurable_param_integral {X : Type*} [MeasurableSpace X]
    (f : X × ℝ → ℝ) (hf : Measurable f) (t : ℝ) :
    Measurable (fun x => ∫ s in (0 : ℝ)..max t 0, f (x, s)) := by
  simp_rw [intervalIntegral.integral_of_le (le_max_right t 0)]
  exact (hf.stronglyMeasurable.integral_prod_right').measurable

open private measurable_from_pieces measurable_from_finset measurable_revealed from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions

private theorem measurable_param_integral_assoc
    {A B C : Type*} [mA : MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    {f : A × B × C × ℝ → ℝ} (hf : Measurable f) (t : ℝ) :
    Measurable (fun x : A × B × C => ∫ s in (0 : ℝ)..max t 0, f (x.1, x.2.1, x.2.2, s)) := by
  refine measurable_param_integral (fun z : (A × B × C) × ℝ =>
    f (z.1.1, z.1.2.1, z.1.2.2, z.2)) ?_ t
  exact hf.comp (measurable_fst.fst.prodMk
    (measurable_fst.snd.fst.prodMk (measurable_fst.snd.snd.prodMk measurable_snd)))

private theorem measurable_finiteRisk (O : Observable P) (H : ℕ) (A : Finset ℤ) :
    Measurable[initial P H] (finiteRisk O H 0 A) := stronglyMeasurable_condExp.measurable

private theorem measurable_joint_risk (O : Observable P) (hpool : PoolReadable H C₀) :
    Measurable[(initial P H).prod inferInstance]
      (fun x : Ω × Marks H C₀ × ℝ × ℝ => risk O H C₀ x.2.1 x.1 x.2.2.1 x.2.2.2) := by
  let X := Ω × Marks H C₀ × ℝ × ℝ
  letI : MeasurableSpace X := (initial P H).prod inferInstance
  unfold risk
  exact @measurable_from_finset X ℝ ‹MeasurableSpace X› _ _ (measurable_revealed P H C₀ hpool)
    _ (fun A => (measurable_finiteRisk O H A).comp measurable_fst)

private theorem measurable_area (O : Observable P) (hpool : PoolReadable H C₀) (t : ℝ) :
    Measurable[(initial P H).prod inferInstance]
      (fun p : Ω × Marks H C₀ × ℝ => integratedRisk O H C₀ p.2.1 p.1 p.2.2 t) :=
  @measurable_param_integral_assoc Ω (Marks H C₀) ℝ (initial P H) _ _
    _ (measurable_joint_risk O hpool) t

private theorem risk_integral_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} {M : ℝ}
    (h : ∀ᵐ x ∂μ, f x ∈ Icc 0 M) :
    (∫ x, f x ∂μ) ∈ Icc 0 (M * (μ univ).toReal) := by
  refine ⟨integral_nonneg_of_ae (h.mono fun _ hx => hx.1), ?_⟩
  have hi := integral_mono_of_nonneg (h.mono fun _ hx => hx.1)
    (integrable_const M) (h.mono fun _ hx => hx.2)
  simpa [integral_const, measureReal_def, mul_comm] using hi

private def sampleRisk (O : Observable P) (H : ℕ) (C₀ : ℝ) (t : ℝ)
    (a : Ω × (ℕ × ℕ × Marks H C₀) × ℝ) : ℝ :=
  if hb : 0 < a.2.1.1 then
    if hd : 0 < a.2.1.2.1 then
      dilatedRisk O H C₀ ⟨_, hb⟩ ⟨_, hd⟩ a.2.1.2.2 a.1 a.2.2 t
    else 0
  else 0

private instance offsetProbability : IsProbabilityMeasure offsetLaw := ⟨by
  rw [offsetLaw, Measure.restrict_apply_univ, Real.volume_Ico]
  norm_num⟩

private theorem sampleRisk_good (O : Observable P)
    (π : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes)
    (j : ℕ) (t : ℝ) [SFinite (jointLaw H C₀ D₀ j)] :
    ∀ᵐ x ∂weightedSampleLaw P π wIn H C₀ D₀ j, sampleRisk O H C₀ t x ∈ Icc 0 (max t 0) := by
  have hg : ∀ᵐ x ∂weightedPrefix P π wIn, ∀ a : ℕ+, GoodPoint O H (P.D a x) :=
    (weighted_ac P π wIn).ae_le <| ae_all_iff.mpr fun a =>
      (reference_dilate P a).ae (CodingMarkChange.goodPoints O H)
  have hh := (Measure.quasiMeasurePreserving_fst (μ := weightedPrefix P π wIn)
    (ν := (jointLaw H C₀ D₀ j).prod offsetLaw)).ae hg
  filter_upwards [hh] with x hx
  unfold sampleRisk
  split
  · split
    · exact area_bounds O H C₀ _ (hx _) _ _ _
    · exact ⟨le_rfl, le_max_right _ _⟩
  · exact ⟨le_rfl, le_max_right _ _⟩

theorem meanBounds : MeanBounds := by
  intro Ω _ P O primes π wIn H C₀ D₀ j _ hb hp ha hθ hpool t
  letI : IsFiniteMeasure (weightedPrefix P π wIn) :=
    ⟨(weighted_mass P π wIn).trans_lt ENNReal.one_lt_top⟩
  letI := CodingDraws.jointLawProbability (j := j) hb hp ha
    (show markProbability H D₀ ∈ Icc 0 1 from ⟨hθ.1.le, hθ.2⟩)
  letI : IsFiniteMeasure (weightedSampleLaw P π wIn H C₀ D₀ j) :=
    inferInstanceAs (IsFiniteMeasure ((weightedPrefix P π wIn).prod
      ((jointLaw H C₀ D₀ j).prod offsetLaw)))
  have hs := risk_integral_bound (sampleRisk_good (H := H) (C₀ := C₀) (D₀ := D₀) O π wIn j t)
  change (∫ x, sampleRisk O H C₀ t x ∂weightedSampleLaw P π wIn H C₀ D₀ j) ∈ _
  refine ⟨hs.1, hs.2.trans ?_⟩
  have hm : (weightedSampleLaw P π wIn H C₀ D₀ j) univ = (weightedPrefix P π wIn) univ := by
    change ((weightedPrefix P π wIn).prod ((jointLaw H C₀ D₀ j).prod offsetLaw)) univ = _
    rw [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := (jointLaw H C₀ D₀ j).prod offsetLaw), mul_one]
  rw [hm]
  simpa using mul_le_mul_of_nonneg_left
    (show ((weightedPrefix P π wIn) univ).toReal ≤ 1 by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (weighted_mass P π wIn))
    (le_max_right t 0)

open private cost_as_sum leaders drop measurable_fixed_filter from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingMarkChange

open scoped Classical in
private theorem measurable_profile_charge {X : Type*} [MeasurableSpace X]
    (W : X → Finset ℤ) (f : ℤ → X → ℝ) (R : Finset ℤ → X → ℝ) (Q : ℤ → X → Prop)
    (hW : Measurable W) (hf : ∀ i, Measurable (f i)) (hR : ∀ A, Measurable (R A))
    (hQ : ∀ i, MeasurableSet {x | Q i x}) :
    Measurable (fun x => ∑ i ∈ leaders (W x) (fun j => f j x),
      if Q i x then drop (W x) (fun A => R A x) (fun j => f j x) (f i x) else 0) := by
  classical
  have hleaders (A : Finset ℤ) : Measurable (fun x : X => leaders A (fun i => f i x)) := by
    unfold leaders
    apply measurable_fixed_filter
    intro i _
    simp only [Set.ofPred_forall]
    exact A.measurableSet_biInter fun j _ => by
      by_cases hh : i ≤ j
      · simp [hh]
      · simp only [hh, imp_false]
        exact (measurableSet_eq_fun (hf j) (hf i)).compl
  have hdrop (A : Finset ℤ) (i : ℤ) :
      Measurable (fun x : X => drop A (fun B => R B x) (fun j => f j x) (f i x)) := by
    unfold drop
    exact (measurable_from_finset _ (measurable_fixed_filter A _ (fun j _ =>
      measurableSet_lt (hf i) (hf j))) _ hR).sub
        (measurable_from_finset _ (measurable_fixed_filter A _ (fun j _ =>
          measurableSet_le (hf i) (hf j))) _ hR)
  exact measurable_from_finset W hW _ (fun A =>
    measurable_from_finset _ (hleaders A) _ (fun B =>
      Finset.measurable_sum B fun i _ => (hdrop A i).ite (hQ i) measurable_const))

set_option maxHeartbeats 1200000 in
private theorem measurable_cost (O : Observable P) (hpool : PoolReadable H C₀)
    (p : pool H C₀) :
    Measurable[P.toPrefixData.completedSpace.prod inferInstance]
      (fun x : Ω × Marks H C₀ × ℝ => markCost O H C₀ x.2.1 p x.1 x.2.2) := by
  classical
  let X := Ω × Marks H C₀ × ℝ
  letI : MeasurableSpace X := P.toPrefixData.completedSpace.prod inferInstance
  let W (x : X) := window P H x.1 x.2.2
  let f (i : ℤ) (x : X) := positionScore P H C₀ x.2.1 x.1 i
  let R (A : Finset ℤ) (x : X) := finiteRisk O H 0 A x.1
  let Q (i : ℤ) (x : X) := 0 < x.2.1 p ∧ ProfiniteInt.Divides p.val.val (P.z x.1 + (i : ProfiniteInt))
  have hfst : @Measurable X Ω ‹MeasurableSpace X› P.toPrefixData.completedSpace Prod.fst :=
    @measurable_fst Ω (Marks H C₀ × ℝ) P.toPrefixData.completedSpace _
  have hsnd : Measurable (Prod.snd : X → Marks H C₀ × ℝ) :=
    @measurable_snd Ω (Marks H C₀ × ℝ) P.toPrefixData.completedSpace _
  have hbor : mΩ ≤ P.toPrefixData.completedSpace := fun _ hs => hs.nullMeasurableSet
  have hz : Measurable (fun x : X => P.z x.1) :=
    (P.measurable_z.mono hbor le_rfl).comp hfst
  have hf (i : ℤ) : Measurable (f i) := by
    have hin : Measurable (fun x : X => (x.2.1, P.z x.1 + (i : ProfiniteInt))) :=
      hsnd.fst.prodMk (hz.add_const (i : ProfiniteInt))
    change Measurable (fun x : X => CodingDraws.score H C₀ x.2.1
      (P.z x.1 + (i : ProfiniteInt)))
    exact @Measurable.comp X (Marks H C₀ × ProfiniteInt) ℝ ‹MeasurableSpace X› _ _
      (fun a => CodingDraws.score H C₀ a.1 a.2)
      (fun x => (x.2.1, P.z x.1 + (i : ProfiniteInt)))
      (CodingDraws.measurable_score H C₀) hin
  have hR (A : Finset ℤ) : Measurable (R A) := by
    have hh : Measurable[initial P H] (finiteRisk O H 0 A) :=
      stronglyMeasurable_condExp.measurable
    exact (hh.mono (CodingModel.information_le_completed P.toPrefixData H) le_rfl).comp hfst
  have hu : Measurable (fun x : X => P.u x.1) :=
    (P.measurable_u.mono hbor le_rfl).comp hfst
  have hξ : Measurable (fun x : X => x.2.2) := hsnd.snd
  have hW : Measurable W := by
    apply measurable_finset_iff.mpr
    intro i
    have he : (fun x : X => i ∈ W x) =
        (fun x : X => -((H : ℝ) * P.u x.1) * x.2.2 ≤ (i : ℝ) ∧
          (i : ℝ) < (H : ℝ) * P.u x.1 * (1 - x.2.2)) :=
      funext fun x => propext (CodingRisk.mem_window P H x.1 x.2.2 i)
    rw [he]
    exact (((hu.const_mul (H : ℝ)).neg.mul hξ).le' measurable_const).and
      (measurable_const.lt ((hu.const_mul (H : ℝ)).mul (measurable_const.sub hξ)))
  have hQ (i : ℤ) : MeasurableSet {x | Q i x} :=
    (measurableSet_lt measurable_const ((measurable_pi_apply p).comp hsnd.fst)).inter
      ((ProfiniteInt.isClopen_residue_fiber (p.val.val) 0).1.measurableSet.preimage (hz.add_const _))
  have he : (fun x : X => markCost O H C₀ x.2.1 p x.1 x.2.2) =
      (fun x => ∑ i ∈ leaders (W x) (fun j => f j x),
        @ite ℝ (Q i x) (Classical.propDecidable _) (drop (W x) (fun A => R A x)
          (fun j => f j x) (f i x)) 0) := by
    funext x
    rw [cost_as_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : Q i x
    · dsimp only [Q] at hi
      simp only [Q, W, R, f, ite_eq_left hi]
    · dsimp only [Q] at hi
      simp only [Q, W, R, f, ite_eq_right hi]
  rw [he]
  exact @measurable_profile_charge X ‹MeasurableSpace X› W f R Q hW hf hR hQ

private theorem completed_param_ae {Y B C : Type*} [MeasurableSpace Y]
    [MeasurableSpace B] [MeasurableSpace C] {μ : Measure Ω} (ν : Measure Y) [SFinite ν]
    (f : Ω × B × C → ℝ)
    (hf : Measurable[(inferInstance : MeasurableSpace (NullMeasurableSpace Ω μ)).prod inferInstance] f)
    {b : Y → B} (hb : Measurable b) {c : Y → C} (hc : Measurable c) :
    AEMeasurable (fun x : Ω × Y => f (x.1, b x.2, c x.2)) (μ.prod ν) := by
  apply NullMeasurable.aemeasurable
  let m : MeasurableSpace Ω := inferInstanceAs (MeasurableSpace (NullMeasurableSpace Ω μ))
  have hm : @Measurable (Ω × Y) (Ω × B × C) (m.prod inferInstance) (m.prod inferInstance)
      (fun x => (x.1, b x.2, c x.2)) :=
    (@measurable_fst Ω Y m _).prodMk ((hb.prodMk hc).comp (@measurable_snd Ω Y m _))
  have hcomp : @Measurable (Ω × Y) ℝ (m.prod inferInstance) _
      (fun x => f (x.1, b x.2, c x.2)) :=
    @Measurable.comp (Ω × Y) (Ω × B × C) ℝ (m.prod inferInstance) (m.prod inferInstance)
      _ _ _ hf hm
  intro S hS
  exact (@prod_completion_le Ω mΩ Y _ μ ν _) _ (hcomp hS)

private theorem area_param_ae {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    (O : Observable P) (hpool : PoolReadable H C₀) {w : Y → Marks H C₀} (hw : Measurable w)
    {ξ : Y → ℝ} (hξ : Measurable ξ) (t : ℝ) :
    AEMeasurable (fun z : Ω × Y => integratedRisk O H C₀ (w z.2) z.1 (ξ z.2) t)
      (P.toPrefixData.reference.prod ν) :=
  completed_param_ae ν (fun z => integratedRisk O H C₀ z.2.1 z.1 z.2.2 t)
    ((measurable_area O hpool t).mono
      (sup_le_sup (MeasurableSpace.comap_mono
        (CodingModel.information_le_completed P.toPrefixData H)) le_rfl) le_rfl) hw hξ

private theorem cost_param_ae {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SFinite ν]
    (O : Observable P) (hpool : PoolReadable H C₀) {w : Y → Marks H C₀} (hw : Measurable w)
    {ξ : Y → ℝ} (hξ : Measurable ξ) (p : pool H C₀) :
    AEMeasurable (fun z : Ω × Y => markCost O H C₀ (w z.2) p z.1 (ξ z.2))
      (P.toPrefixData.reference.prod ν) :=
  completed_param_ae ν _ (measurable_cost O hpool p) hw hξ

private theorem integrable_ae_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} {M : ℝ} (hf : AEMeasurable f μ)
    (h : ∀ᵐ x ∂μ, f x ∈ Icc 0 M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (h.mono fun _ hx => by
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2)

set_option maxHeartbeats 1000000 in
private theorem area_integrable {Y : Type*} [MeasurableSpace Y] {μ : Measure Ω} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : Ω → Ω}
    (hg : QuasiMeasurePreserving g μ P.toPrefixData.reference)
    (O : Observable P) (hpool : PoolReadable H C₀)
    {w : Y → Marks H C₀} (hw : Measurable w) {ξ : Y → ℝ} (hξ : Measurable ξ) (t : ℝ) :
    Integrable (fun z : Ω × Y => integratedRisk O H C₀ (w z.2) (g z.1) (ξ z.2) t)
      (μ.prod ν) := by
  have hmap : QuasiMeasurePreserving (Prod.map g id) (μ.prod ν) (P.toPrefixData.reference.prod ν) :=
    hg.prodMap (QuasiMeasurePreserving.id ν)
  have hm : AEMeasurable (fun z : Ω × Y => integratedRisk O H C₀ (w z.2) z.1 (ξ z.2) t)
      (P.toPrefixData.reference.prod ν) := area_param_ae ν O hpool hw hξ t
  have hgood : ∀ᵐ z : Ω × Y ∂μ.prod ν, GoodPoint O H (g z.1) :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (hg.ae (CodingMarkChange.goodPoints O H))
  have hgood' : ∀ᵐ z : Ω × Y ∂μ.prod ν,
      integratedRisk O H C₀ (w z.2) (g z.1) (ξ z.2) t ∈ Icc 0 (max t 0) :=
    hgood.mono fun z hz => area_bounds O H C₀ (g z.1) hz (ξ z.2) t (w z.2)
  refine @integrable_ae_bound (Ω × Y) _ (μ.prod ν) _
    (fun z => integratedRisk O H C₀ (w z.2) (g z.1) (ξ z.2) t) (max t 0) ?_ hgood'
  change AEMeasurable ((fun z : Ω × Y => integratedRisk O H C₀ (w z.2) z.1 (ξ z.2) t) ∘
    Prod.map g id) (μ.prod ν)
  exact hm.comp_quasiMeasurePreserving hmap

set_option maxHeartbeats 1000000 in
private theorem cost_integrable {Y : Type*} [MeasurableSpace Y] {μ : Measure Ω} {ν : Measure Y}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : Ω → Ω}
    (hg : QuasiMeasurePreserving g μ P.toPrefixData.reference)
    (O : Observable P) (hpool : PoolReadable H C₀)
    {w : Y → Marks H C₀} (hw : Measurable w) {ξ : Y → ℝ} (hξ : Measurable ξ) (p : pool H C₀) :
    Integrable (fun z : Ω × Y => markCost O H C₀ (w z.2) p (g z.1) (ξ z.2))
      (μ.prod ν) := by
  have hmap : QuasiMeasurePreserving (Prod.map g id) (μ.prod ν) (P.toPrefixData.reference.prod ν) :=
    hg.prodMap (QuasiMeasurePreserving.id ν)
  have hm : AEMeasurable (fun z : Ω × Y => markCost O H C₀ (w z.2) p z.1 (ξ z.2))
      (P.toPrefixData.reference.prod ν) := cost_param_ae ν O hpool hw hξ p
  have hgood : ∀ᵐ z : Ω × Y ∂μ.prod ν, GoodPoint O H (g z.1) :=
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae (hg.ae (CodingMarkChange.goodPoints O H))
  have hgood' : ∀ᵐ z : Ω × Y ∂μ.prod ν,
      markCost O H C₀ (w z.2) p (g z.1) (ξ z.2) ∈ Icc 0 1 :=
    hgood.mono fun z hz => cost_bounds O H C₀ p (g z.1) hz (ξ z.2) (w z.2)
  refine @integrable_ae_bound (Ω × Y) _ (μ.prod ν) _
    (fun z => markCost O H C₀ (w z.2) p (g z.1) (ξ z.2)) 1 ?_ hgood'
  change AEMeasurable ((fun z : Ω × Y => markCost O H C₀ (w z.2) p z.1 (ξ z.2)) ∘
    Prod.map g id) (μ.prod ν)
  exact hm.comp_quasiMeasurePreserving hmap

private theorem exchangeWeight_nonneg (P : PrefixModel Ω) (r q : PrimePair H C₀) (x : Ω) :
    0 ≤ exchangeWeight P r q x := by
  unfold exchangeWeight pairCoefficient
  split <;> positivity

private theorem exchangeWeight_bound (P : PrefixModel Ω) (r q : PrimePair H C₀) (x : Ω) :
    ‖exchangeWeight P r q x‖ ≤ |pairCoefficient r q| := by
  classical
  unfold exchangeWeight
  split
  · rw [Real.norm_eq_abs, abs_div]
    apply div_le_self (abs_nonneg _)
    rw [abs_of_nonneg (by positivity)]
    have hh : (1 : ℝ) ≤ (totalValuationAtLeastOne H C₀ (P.z x) : ℝ) := by
      exact_mod_cast le_max_left 1 (totalValuation H C₀ (P.z x))
    nlinarith [sq_nonneg ((totalValuationAtLeastOne H C₀ (P.z x) : ℝ) - 1)]
  · simp

private theorem measurable_exchangeWeight (P : PrefixModel Ω) (r q : PrimePair H C₀) :
    Measurable (exchangeWeight P r q) := by
  classical
  exact Measurable.ite (measurable_exchangeDomain P r q)
    (measurable_const.div ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      ((CodingDraws.measurable_totalValuationAtLeastOne H C₀).comp P.measurable_z) |>.pow_const 2))
    measurable_const

private theorem restrict_pair_integral (P : PrefixModel Ω) (r q : PrimePair H C₀)
    (μ : Measure Ω) (f : Ω → ℝ) :
    (∫ x, exchangeWeight P r q x * f x ∂μ) =
      ∫ x in exchangeDomain P r q, exchangeWeight P r q x * f x ∂μ := by
  rw [← integral_indicator (measurable_exchangeDomain P r q)]
  apply congrArg (fun h : Ω → ℝ => ∫ x, h x ∂μ)
  funext x
  classical
  by_cases hx : x ∈ exchangeDomain P r q
  · simp [hx]
  · rw [indicator_of_notMem hx, show exchangeWeight P r q x = 0 from ite_eq_right hx, zero_mul]

private theorem swap_admissible (b : ℕ) (r q : PrimePair H C₀) :
    AdmissiblePairExchange b r q ↔ AdmissiblePairExchange b q r := by
  unfold AdmissiblePairExchange
  constructor <;> intro h <;> aesop

private theorem sum_swap_pairs (b : ℕ) (f : PrimePair H C₀ × PrimePair H C₀ → ℝ) :
    (∑ a ∈ admissiblePairExchanges H C₀ b, f a.swap) =
      ∑ a ∈ admissiblePairExchanges H C₀ b, f a := by
  classical
  apply Finset.sum_bij (fun a _ => a.swap)
  · intro a ha
    simp only [admissiblePairExchanges, Finset.mem_filter, Finset.mem_univ, true_and] at *
    exact (swap_admissible b a.1 a.2).mp ha
  · intro a _ c _ he
    exact Prod.swap_injective he
  · intro a ha
    refine ⟨a.swap, ?_, Prod.swap_swap a⟩
    simp only [admissiblePairExchanges, Finset.mem_filter, Finset.mem_univ, true_and] at *
    exact (swap_admissible b a.1 a.2).mp ha
  · simp

private theorem pair_integral_comparison (O : Observable P)
    (π : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes)
    (hH : 0 < H) (hpool : PoolReadable H C₀) (hθ : markProbability H D₀ ∈ Ioc 0 1)
    (hs : SeedSeparated π H C₀ primes)
    (b d : ℕ+) (r q : PrimePair H C₀) (ha : AdmissiblePairExchange b.val r q)
    (ξ : ℝ) (hξ : ξ ∈ Ico 0 1) (t : ℝ) :
    let μ := weightedPrefix P π wIn
    let ν := marksLaw H C₀ D₀
    let A (c : ℕ+) (x : Ω) (s : ℝ) := ∫ w, dilatedRisk O H C₀ c d w x ξ s ∂ν
    let K x := (∫ w, markCost O H C₀ w q.1 (P.D ((b * pairMultiplier r) * d) x) ξ ∂ν) /
      markProbability H D₀
    (∫ x, exchangeWeight P r q x * (A (b * pairMultiplier r) x t - K x) ∂μ) ≤
      ∫ x, exchangeWeight P q r x * A b x (t - 1 / 2) ∂μ := by
  let μ := weightedPrefix P π wIn
  let μr := μ.restrict (exchangeDomain P r q)
  let μq := μ.restrict (exchangeDomain P q r)
  let ν := marksLaw H C₀ D₀
  let A (c : ℕ+) (x : Ω) (s : ℝ) := ∫ w, dilatedRisk O H C₀ c d w x ξ s ∂ν
  let K x := (∫ w, markCost O H C₀ w q.1 (P.D ((b * pairMultiplier r) * d) x) ξ ∂ν) /
    markProbability H D₀
  let f := exchangeMap P r q
  letI : IsFiniteMeasure μ := ⟨(weighted_mass P π wIn).trans_lt ENNReal.one_lt_top⟩
  letI : IsProbabilityMeasure (singleMarkLaw H D₀) :=
    CodingDraws.singleMarkLawProbability H D₀ ⟨hθ.1.le, hθ.2⟩
  letI : IsProbabilityMeasure ν := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : pool H C₀ => singleMarkLaw H D₀))
  have hμ := weighted_ac P π wIn
  have haint (c : ℕ+) (s : ℝ) : Integrable (fun x => A c x s) μ :=
    (area_integrable (ν := ν) ((reference_dilate P (c * d)).mono_left hμ)
      O hpool measurable_id (measurable_const (a := ξ)) s).integral_prod_left
  have hkint : Integrable K μ := by
    apply Integrable.div_const
    exact (cost_integrable (ν := ν) ((reference_dilate P ((b * pairMultiplier r) * d)).mono_left hμ)
      O hpool measurable_id (measurable_const (a := ξ)) q.1).integral_prod_left
  have hL : Integrable (fun x => exchangeWeight P r q x *
      (A (b * pairMultiplier r) x t - K x)) μr :=
    (((haint _ _).sub hkint).bdd_mul (measurable_exchangeWeight P r q).aestronglyMeasurable
      (Eventually.of_forall (exchangeWeight_bound P r q))).restrict
  have hR : Integrable (fun x => exchangeWeight P q r x * A b x (t - 1 / 2)) μq :=
    ((haint _ _).bdd_mul (measurable_exchangeWeight P q r).aestronglyMeasurable
      (Eventually.of_forall (exchangeWeight_bound P q r))).restrict
  obtain ⟨hmap, hinv⟩ := exchangeTransport P π wIn hs b.val r q ha
  change MeasurePreserving f μr μq at hmap
  have hfc := ((weighted_ac P π wIn).restrict _).ae_le
    (forcedComparison O H C₀ D₀ hH hpool hθ b d r q)
  have hrcomp : Integrable (fun x => exchangeWeight P q r (f x) * A b (f x) (t - 1 / 2)) μr :=
    hmap.integrable_comp_of_integrable hR
  change (∫ x, exchangeWeight P r q x * (A (b * pairMultiplier r) x t - K x) ∂μ) ≤
    ∫ x, exchangeWeight P q r x * A b x (t - 1 / 2) ∂μ
  rw [restrict_pair_integral P r q μ (fun x => A (b * pairMultiplier r) x t - K x),
    restrict_pair_integral P q r μ (fun x => A b x (t - 1 / 2))]
  change (∫ x, exchangeWeight P r q x * (A (b * pairMultiplier r) x t - K x) ∂μr) ≤
    ∫ x, exchangeWeight P q r x * A b x (t - 1 / 2) ∂μq
  calc
    _ ≤ ∫ x, exchangeWeight P q r (f x) * A b (f x) (t - 1 / 2) ∂μr := by
      apply integral_mono_ae hL hrcomp
      filter_upwards [hfc, hinv] with x hx he
      rw [he.2]
      exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (hx ξ hξ t))
        (exchangeWeight_nonneg P r q x)
    _ = _ := by
      have hmeas := hR.aestronglyMeasurable
      rw [← hmap.map_eq] at hmeas
      rw [← integral_map hmap.measurable.aemeasurable hmeas, hmap.map_eq]

private theorem gainLoss_integrable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    [IsFiniteMeasure ν] (O : Observable P) (hpool : PoolReadable H C₀)
    (π : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes)
    (b d : ℕ+) {w : Y → Marks H C₀} (hw : Measurable w)
    {ξ : Y → ℝ} (hξ : Measurable ξ) (t : ℝ) :
    Integrable (fun a : Ω × Y => exchangeGain O H C₀ b d a.1 (w a.2) (ξ a.2) t)
      ((weightedPrefix P π wIn).prod ν) ∧
    Integrable (fun a : Ω × Y => exchangeLoss O H C₀ D₀ b d a.1 (w a.2) (ξ a.2) t)
      ((weightedPrefix P π wIn).prod ν) := by
  letI : IsFiniteMeasure (weightedPrefix P π wIn) := ⟨(weighted_mass P π wIn).trans_lt ENNReal.one_lt_top⟩
  have hm (a : ℕ+) := (reference_dilate P a).mono_left (weighted_ac P π wIn)
  have hA (c : ℕ+) (s : ℝ) : Integrable
      (fun a : Ω × Y => dilatedRisk O H C₀ c d (w a.2) a.1 (ξ a.2) s)
      ((weightedPrefix P π wIn).prod ν) :=
    area_integrable (hm (c * d)) O hpool hw hξ s
  have hW (a : PrimePair H C₀ × PrimePair H C₀) :
      AEStronglyMeasurable (fun z : Ω × Y => exchangeWeight P a.1 a.2 z.1)
        ((weightedPrefix P π wIn).prod ν) :=
    ((measurable_exchangeWeight P a.1 a.2).comp (measurable_fst : Measurable (Prod.fst : Ω × Y → Ω))).aestronglyMeasurable
  have hB (a : PrimePair H C₀ × PrimePair H C₀) : ∀ᵐ z ∂(weightedPrefix P π wIn).prod ν,
      ‖exchangeWeight P a.1 a.2 z.1‖ ≤ |pairCoefficient a.1 a.2| :=
    Eventually.of_forall fun z => exchangeWeight_bound P a.1 a.2 z.1
  constructor
  · unfold exchangeGain
    exact integrable_finsetSum _ (fun a _ => ((hA b t).sub (hA b (t - 1 / 2))).bdd_mul (hW a) (hB a))
  · unfold exchangeLoss
    apply integrable_finsetSum
    intro a _
    refine (((hA b t).sub (hA (b * pairMultiplier a.1) t)).add ?_).bdd_mul (hW a) (hB a)
    exact (cost_integrable (hm _) O hpool hw hξ a.2.1).div_const _

set_option maxHeartbeats 1600000 in
theorem fixedComparison : FixedComparison := by
  intro Ω _ P O primes π wIn H C₀ D₀ hH hpool hθ hs b d ξ hξ t
  classical
  let μ := weightedPrefix P π wIn
  let ν := marksLaw H C₀ D₀
  let κ := μ.prod ν
  letI : IsFiniteMeasure μ := ⟨(weighted_mass P π wIn).trans_lt ENNReal.one_lt_top⟩
  letI : IsProbabilityMeasure (singleMarkLaw H D₀) :=
    CodingDraws.singleMarkLawProbability H D₀ ⟨hθ.1.le, hθ.2⟩
  letI : IsProbabilityMeasure ν := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : pool H C₀ => singleMarkLaw H D₀))
  let S := admissiblePairExchanges H C₀ b.val
  let T := PrimePair H C₀ × PrimePair H C₀
  let h (c : ℕ+) (s : ℝ) (z : Ω × Marks H C₀) := dilatedRisk O H C₀ c d z.2 z.1 ξ s
  let k (a : T) (z : Ω × Marks H C₀) :=
    markCost O H C₀ z.2 a.2.1 (P.D ((b * pairMultiplier a.1) * d) z.1) ξ / markProbability H D₀
  let c (a : T) (z : Ω × Marks H C₀) := exchangeWeight P a.1 a.2 z.1
  let L (a : T) (z : Ω × Marks H C₀) := c a z * (h (b * pairMultiplier a.1) t z - k a z)
  let F (a : T) (s : ℝ) (z : Ω × Marks H C₀) := c a z * h b s z
  have hd (u : ℕ+) := (reference_dilate P u).mono_left (weighted_ac P π wIn)
  have hi (c : ℕ+) (s : ℝ) : Integrable (h c s) κ :=
    area_integrable (hd (c * d)) O hpool measurable_id measurable_const s
  have hik (a : T) : Integrable (k a) κ :=
    (cost_integrable (hd _) O hpool measurable_id measurable_const a.2.1).div_const _
  have hc (a : T) : Measurable (c a) := (measurable_exchangeWeight P a.1 a.2).comp measurable_fst
  have hcb (a : T) : ∀ᵐ z ∂κ, ‖c a z‖ ≤ |pairCoefficient a.1 a.2| :=
    Eventually.of_forall fun z => exchangeWeight_bound P a.1 a.2 z.1
  have hL (a : T) : Integrable (L a) κ :=
    ((hi _ _).sub (hik a)).bdd_mul (hc a).aestronglyMeasurable (hcb a)
  have hF (a : T) (s : ℝ) : Integrable (F a s) κ :=
    (hi _ _).bdd_mul (hc a).aestronglyMeasurable (hcb a)
  have hcompare (a : T) (ha : a ∈ S) :
      (∫ z, L a z ∂κ) ≤ ∫ z, F a.swap (t - 1 / 2) z ∂κ := by
    have hadm : AdmissiblePairExchange b.val a.1 a.2 :=
      (Finset.mem_filter.mp ha).2
    rw [integral_prod _ (hL a), integral_prod _ (hF a.swap _)]
    simp only [L, F, c, Prod.fst_swap, Prod.snd_swap, integral_const_mul]
    have hleft : ∀ᵐ x ∂μ,
        (∫ w, h (b * pairMultiplier a.1) t (x, w) - k a (x, w) ∂ν) =
          (∫ w, h (b * pairMultiplier a.1) t (x, w) ∂ν) -
            (∫ w, markCost O H C₀ w a.2.1 (P.D ((b * pairMultiplier a.1) * d) x) ξ ∂ν) /
              markProbability H D₀ := by
      filter_upwards [(hi (b * pairMultiplier a.1) t).prod_right_ae, (hik a).prod_right_ae]
        with x hx hk
      rw [integral_sub hx hk]
      simp only [k, integral_div]
    rw [integral_congr_ae (hleft.mono fun x hx => congrArg (exchangeWeight P a.1 a.2 x * ·) hx)]
    exact pair_integral_comparison O π wIn hH hpool hθ hs b d a.1 a.2 hadm ξ hξ t
  have hsum : (∑ a ∈ S, ∫ z, L a z ∂κ) ≤ ∑ a ∈ S, ∫ z, F a (t - 1 / 2) z ∂κ := by
    rw [← sum_swap_pairs b.val (fun a => ∫ z, F a (t - 1 / 2) z ∂κ)]
    exact Finset.sum_le_sum hcompare
  have hgain : (fun z : Ω × Marks H C₀ => exchangeGain O H C₀ b d z.1 z.2 ξ t) =
      (fun z => ∑ a ∈ S, (F a t z - F a (t - 1 / 2) z)) := by
    funext z
    unfold exchangeGain
    exact Finset.sum_congr rfl fun a _ => mul_sub _ _ _
  have hloss : (fun z : Ω × Marks H C₀ => exchangeLoss O H C₀ D₀ b d z.1 z.2 ξ t) =
      (fun z => ∑ a ∈ S, (F a t z - L a z)) := by
    funext z
    unfold exchangeLoss
    apply Finset.sum_congr rfl
    intro a _
    dsimp only [F, L, c, h, k]
    ring
  change (∫ x, ∫ w, exchangeGain O H C₀ b d x w ξ t ∂ν ∂μ) ≤
    (∫ x, ∫ w, exchangeLoss O H C₀ D₀ b d x w ξ t ∂ν ∂μ)
  have hint := gainLoss_integrable (ν := ν) (D₀ := D₀) O hpool π wIn b d
    measurable_id (measurable_const (a := ξ)) t
  change Integrable (fun z : Ω × Marks H C₀ => exchangeGain O H C₀ b d z.1 z.2 ξ t) (μ.prod ν) ∧
    Integrable (fun z : Ω × Marks H C₀ => exchangeLoss O H C₀ D₀ b d z.1 z.2 ξ t) (μ.prod ν) at hint
  rw [← integral_prod _ hint.1, ← integral_prod _ hint.2]
  change (∫ z, exchangeGain O H C₀ b d z.1 z.2 ξ t ∂κ) ≤
    ∫ z, exchangeLoss O H C₀ D₀ b d z.1 z.2 ξ t ∂κ
  have hgainInt := integral_finsetSum (μ := κ) S (f := fun a z => F a t z - F a (t - 1 / 2) z)
    (fun a _ => (hF a t).sub (hF a (t - 1 / 2)))
  have hlossInt := integral_finsetSum (μ := κ) S (f := fun a z => F a t z - L a z)
    (fun a _ => (hF a t).sub (hL a))
  rw [hgain, hloss, hgainInt, hlossInt]
  simp only [integral_sub (hF _ _) (hF _ _), integral_sub (hF _ _) (hL _), Finset.sum_sub_distrib]
  exact sub_le_sub_left hsum _

private theorem integrable_offset_average {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [SFinite μ] [SFinite ν] {f : A × B × ℝ → ℝ}
    (hf : Integrable f (μ.prod (ν.prod offsetLaw))) :
    Integrable (fun ξ => ∫ x, ∫ w, f (x, w, ξ) ∂ν ∂μ) offsetLaw := by
  have he := measurePreserving_prodAssoc μ ν offsetLaw
  have hn := (he.integrable_comp_of_integrable hf).integral_prod_right
  refine hn.congr ?_
  filter_upwards [(he.integrable_comp_of_integrable hf).prod_left_ae] with ξ hξ
  exact integral_prod _ hξ

private theorem integrable_finitely_supported {μ : Measure ℕ} [IsFiniteMeasure μ]
    {S : Finset ℕ} {f : ℕ → ℝ} (hS : ∀ᵐ n ∂μ, n ∈ S) : Integrable f μ := by
  classical
  rw [← Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ n ∂μ, n ∈ (S : Set ℕ) from hS)]
  change IntegrableOn f (S : Set ℕ) μ
  rw [show (S : Set ℕ) = ⋃ n ∈ S, ({n} : Set ℕ) by ext x; simp]
  exact integrableOn_finset_iUnion.mpr fun n _ => integrableOn_singleton

private theorem auxiliary_support (H : ℕ) : ∀ᵐ d ∂auxiliaryLaw H, d ∈ auxiliaryFactors H := by
  classical
  rw [ae_iff, auxiliaryLaw, Measure.smul_apply, Measure.finsetSum_apply]
  have he : (∑ d ∈ auxiliaryFactors H,
      ((d : ℝ≥0∞)⁻¹ • Measure.dirac d) {x | x ∉ auxiliaryFactors H}) = 0 :=
    Finset.sum_eq_zero fun d hd => by
      rw [Measure.smul_apply, Measure.dirac_apply' _ ((Set.to_countable _).measurableSet)]
      simp [hd]
  change (auxiliaryNormalizer H)⁻¹ * _ = 0
  rw [he, mul_zero]

open private stepLaw_ae_mem_pool measurable_multiplier from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDraws

private theorem multiplier_support (H : ℕ) (C₀ : ℝ) (j : ℕ)
    (hb : (bins H C₀).Nonempty) (hp : ∀ i ∈ bins H C₀, (binPrimes i).Nonempty) :
    ∀ᵐ b ∂multiplierLaw H C₀ j, b ∈
      (Finset.univ.image (fun p : Fin j → pool H C₀ => ∏ i, (p i).val.val)) := by
  classical
  letI := CodingDraws.stepLawProbability H C₀ hb hp
  have hall : ∀ᵐ p ∂stepsLaw H C₀ j, ∀ i, p i ∈ pool H C₀ :=
    ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin j => stepLaw H C₀) i).quasiMeasurePreserving.ae
      (stepLaw_ae_mem_pool H C₀)
  apply (ae_map_iff (measurable_multiplier j).aemeasurable ((Set.to_countable _).measurableSet)).mpr
  filter_upwards [hall] with p hp
  exact Finset.mem_image.mpr ⟨fun i => ⟨p i, hp i⟩, Finset.mem_univ _, rfl⟩

set_option maxHeartbeats 1200000 in
theorem meanComparison : MeanComparison := by
  intro Ω _ P O primes π wIn H C₀ D₀ hH hpool hθ hs hb hp ha j _ t
  let μ := weightedPrefix P π wIn
  let ν := marksLaw H C₀ D₀
  letI : IsFiniteMeasure μ := ⟨(weighted_mass P π wIn).trans_lt ENNReal.one_lt_top⟩
  letI : IsProbabilityMeasure (singleMarkLaw H D₀) :=
    CodingDraws.singleMarkLawProbability H D₀ ⟨hθ.1.le, hθ.2⟩
  letI : IsProbabilityMeasure ν := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : pool H C₀ => singleMarkLaw H D₀))
  letI := CodingDraws.multiplierLawProbability H C₀ j hb hp
  letI := CodingDraws.auxiliaryLawProbability H ha
  let G := exchangeGain O H C₀
  let L := exchangeLoss O H C₀ D₀
  let g (F : ℕ+ → ℕ+ → Ω → Marks H C₀ → ℝ → ℝ → ℝ) (b d : ℕ) :=
    if hb : 0 < b then if hd : 0 < d then
      ∫ ξ, ∫ x, ∫ w, F ⟨b, hb⟩ ⟨d, hd⟩ x w ξ t ∂ν ∂μ ∂offsetLaw else 0 else 0
  have hstep (b d : ℕ) : g G b d ≤ g L b d := by
    dsimp only [g]
    split
    · rename_i hbp
      split
      · rename_i hdp
        obtain ⟨hg, hl⟩ := gainLoss_integrable (ν := ν.prod offsetLaw) (D₀ := D₀) O hpool π wIn
          ⟨b, hbp⟩ ⟨d, hdp⟩ measurable_fst measurable_snd t
        apply integral_mono_ae (integrable_offset_average hg) (integrable_offset_average hl)
        filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ico (a := (0 : ℝ)) (b := 1))]
          with ξ hξ
        exact fixedComparison O π wIn H C₀ D₀ hH hpool hθ hs ⟨b, hbp⟩ ⟨d, hdp⟩ ξ hξ t
      · exact le_rfl
    · exact le_rfl
  change (∫ b, ∫ d, g G b d ∂auxiliaryLaw H ∂multiplierLaw H C₀ j) ≤
    ∫ b, ∫ d, g L b d ∂auxiliaryLaw H ∂multiplierLaw H C₀ j
  have hm (b : ℕ) : Integrable (g G b) (auxiliaryLaw H) :=
    integrable_finitely_supported (auxiliary_support H)
  have hl (b : ℕ) : Integrable (g L b) (auxiliaryLaw H) :=
    integrable_finitely_supported (auxiliary_support H)
  exact integral_mono_ae (integrable_finitely_supported (multiplier_support H C₀ j hb hp))
    (integrable_finitely_supported (multiplier_support H C₀ j hb hp))
    (Eventually.of_forall fun b => integral_mono (hm b) (hl b) (hstep b))

private theorem step_multiplier_map {H : ℕ} {C₀ : ℝ} (j : ℕ)
    [IsFiniteMeasure (stepLaw H C₀)] :
    MeasurePreserving (fun a : Nat.Primes × ℕ => a.1.val * a.2)
      ((stepLaw H C₀).prod (multiplierLaw H C₀ j)) (multiplierLaw H C₀ (j + 1)) := by
  let μ := stepLaw H C₀
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j + 1) => Nat.Primes) 0
  have hE : MeasurePreserving E (stepsLaw H C₀ (j + 1)) (μ.prod (stepsLaw H C₀ j)) :=
    measurePreserving_piFinSuccAbove (fun _ => μ) 0
  have hm : MeasurePreserving (multiplier (j := j)) (stepsLaw H C₀ j)
      (multiplierLaw H C₀ j) := ⟨measurable_multiplier j, rfl⟩
  have hf : Measurable (fun a : Nat.Primes × ℕ => a.1.val * a.2) :=
    (measurable_of_countable (fun p : Nat.Primes => p.val)).comp measurable_fst |>.mul measurable_snd
  refine ⟨hf, ?_⟩
  rw [← ((MeasurePreserving.id μ).prod hm).map_eq,
    Measure.map_map hf ((MeasurePreserving.id μ).prod hm).measurable,
    ← hE.map_eq, Measure.map_map (hf.comp ((MeasurePreserving.id μ).prod hm).measurable) hE.measurable]
  apply congrArg (fun g => Measure.map g (stepsLaw H C₀ (j + 1)))
  funext p
  change (p 0).val * (∏ i : Fin j, (p i.succ).val) = (∏ i : Fin (j + 1), (p i).val)
  exact (Fin.prod_univ_succ (fun i : Fin (j + 1) => (p i).val)).symm

private theorem prod_insert {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (ν : Measure B) (κ : Measure C)
    [SFinite μ] [SFinite ν] [SFinite κ] :
    MeasurePreserving (fun p : A × B × C => (p.2.1, p.1, p.2.2))
      (μ.prod (ν.prod κ)) (ν.prod (μ.prod κ)) :=
  (measurePreserving_prodAssoc ν μ κ).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id κ)).comp
      ((measurePreserving_prodAssoc μ ν κ).symm _))

private theorem prod_combine {A B C T : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace T] {μ : Measure A} {ν : Measure B}
    {κ : Measure C} {τ : Measure T} [SFinite μ] [SFinite ν] [SFinite κ]
    {f : A × B → T} (h : MeasurePreserving f (μ.prod ν) τ) :
    MeasurePreserving (fun z : A × B × C => (f (z.1, z.2.1), z.2.2))
      (μ.prod (ν.prod κ)) (τ.prod κ) :=
  (h.prod (MeasurePreserving.id κ)).comp ((measurePreserving_prodAssoc μ ν κ).symm _)

private theorem sample_advance (P : PrefixModel Ω) (π : CodingWeightSpec.DivisorLaw)
    (wIn : CodingWeightSpec.Cutoff primes) (j : ℕ)
    [IsFiniteMeasure (stepLaw H C₀)] [IsFiniteMeasure (multiplierLaw H C₀ j)]
    [IsFiniteMeasure ((auxiliaryLaw H).prod (marksLaw H C₀ D₀))] :
    MeasurePreserving
      (fun a : Nat.Primes × (Ω × (ℕ × ℕ × Marks H C₀) × ℝ) =>
        (a.2.1, (a.1.val * a.2.2.1.1, a.2.2.1.2), a.2.2.2))
      ((stepLaw H C₀).prod (weightedSampleLaw P π wIn H C₀ D₀ j))
      (weightedSampleLaw P π wIn H C₀ D₀ (j + 1)) := by
  let μ := stepLaw H C₀
  let β := multiplierLaw H C₀ j
  let γ := (auxiliaryLaw H).prod (marksLaw H C₀ D₀)
  let η := weightedPrefix P π wIn
  letI : IsFiniteMeasure η := ⟨(weighted_mass P π wIn).trans_lt ENNReal.one_lt_top⟩
  have hf := step_multiplier_map (H := H) (C₀ := C₀) j
  have h₁ := (measurePreserving_prodAssoc μ (β.prod γ) offsetLaw).symm _
  have h₂ := (prod_combine (κ := γ) hf).prod (MeasurePreserving.id offsetLaw)
  exact ((MeasurePreserving.id η).prod (h₂.comp h₁)).comp
    (prod_insert μ η ((β.prod γ).prod offsetLaw))

private def positiveOrOne (n : ℕ) : ℕ+ :=
  if h : 0 < n then ⟨n, h⟩ else 1

set_option maxHeartbeats 1200000 in
private theorem sampleRisk_aeMeasurable (O : Observable P) (hpool : PoolReadable H C₀)
    (π : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes)
    (j : ℕ) (t : ℝ) [IsFiniteMeasure (jointLaw H C₀ D₀ j)] :
    AEMeasurable (sampleRisk O H C₀ t) (weightedSampleLaw P π wIn H C₀ D₀ j) := by
  let Y := (ℕ × ℕ × Marks H C₀) × ℝ
  let ν := (jointLaw H C₀ D₀ j).prod offsetLaw
  let μ := weightedPrefix P π wIn
  let A (y : Y) := positiveOrOne y.1.1 * positiveOrOne y.1.2.1
  let g (z : Ω × Y) := (P.D (A z.2) z.1, z.2)
  letI : MeasurableSpace ℕ+ := ⊤
  letI : MeasurableSingletonClass ℕ+ := ⟨fun _ => trivial⟩
  have hmD : Measurable (Function.uncurry P.D) :=
    measurable_from_pieces _ (fun k z => P.D k z.2)
      (fun k => Prod.fst ⁻¹' {k})
      (fun k => (P.measurable_D k).comp measurable_snd)
      (fun k => measurable_fst (measurableSet_singleton k))
      (fun z => ⟨z.1, rfl⟩) (fun k z hz => by
        change z.1 = k at hz
        simp only [Function.uncurry, hz])
  have hA : Measurable A :=
    (measurable_of_countable (fun y : ℕ × ℕ => positiveOrOne y.1 * positiveOrOne y.2)).comp
      (measurable_fst.fst.prodMk measurable_fst.snd.fst)
  have hm : Measurable g :=
    (hmD.comp ((hA.comp measurable_snd).prodMk measurable_fst)).prodMk measurable_snd
  have hg : QuasiMeasurePreserving g (μ.prod ν) (P.toPrefixData.reference.prod ν) := by
    refine ⟨hm, Measure.AbsolutelyContinuous.mk fun s hs hz => ?_⟩
    rw [Measure.map_apply hm hs]
    have hnull : ∀ᵐ z ∂P.toPrefixData.reference.prod ν, z ∉ s := by
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hz
    have hall : ∀ᵐ z ∂μ.prod ν, ∀ a : ℕ+, (P.D a z.1, z.2) ∉ s :=
      ae_all_iff.mpr fun a => (((reference_dilate P a).mono_left (weighted_ac P π wIn)).prodMap
        (MeasurePreserving.id ν).quasiMeasurePreserving).ae hnull
    have he : ∀ᵐ z ∂μ.prod ν, g z ∉ s := hall.mono fun z hz => hz (A z.2)
    change (μ.prod ν) {z | g z ∈ s} = 0
    simpa only [ae_iff, not_not] using he
  have hArea := (area_param_ae ν O hpool (w := fun y : Y => y.1.2.2)
    measurable_fst.snd.snd (ξ := Prod.snd) measurable_snd t).comp_quasiMeasurePreserving hg
  have hcut : MeasurableSet {z : Ω × Y | 0 < z.2.1.1 ∧ 0 < z.2.1.2.1} :=
    (measurableSet_lt measurable_const measurable_snd.fst.fst).inter
      (measurableSet_lt measurable_const measurable_snd.fst.snd.fst)
  have he : sampleRisk O H C₀ t =
      ({z : Ω × Y | 0 < z.2.1.1 ∧ 0 < z.2.1.2.1} : Set _).indicator
        (fun z => integratedRisk O H C₀ (g z).2.1.2.2 (g z).1 (g z).2.2 t) := by
    funext z
    by_cases hb : 0 < z.2.1.1 <;> by_cases hd : 0 < z.2.1.2.1 <;>
      simp [sampleRisk, g, A, positiveOrOne, hb, hd, dilatedRisk]
  rw [he]
  exact hArea.indicator hcut

set_option maxHeartbeats 1600000 in
theorem meanAntitone : MeanAntitone := by
  intro Ω _ P O primes π wIn H C₀ D₀ hH hb hp ha hθ hpool t
  let μ := weightedPrefix P π wIn
  let ν := marksLaw H C₀ D₀
  let σ := stepLaw H C₀
  letI : IsFiniteMeasure μ := ⟨(weighted_mass P π wIn).trans_lt ENNReal.one_lt_top⟩
  letI := CodingDraws.stepLawProbability H C₀ hb hp
  letI := CodingDraws.auxiliaryLawProbability H ha
  letI : IsProbabilityMeasure (singleMarkLaw H D₀) :=
    CodingDraws.singleMarkLawProbability H D₀ ⟨hθ.1.le, hθ.2⟩
  letI : IsProbabilityMeasure ν := inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : pool H C₀ => singleMarkLaw H D₀))
  letI : ∀ j, IsProbabilityMeasure (multiplierLaw H C₀ j) :=
    fun j => CodingDraws.multiplierLawProbability H C₀ j hb hp
  letI : ∀ j, IsProbabilityMeasure (jointLaw H C₀ D₀ j) :=
    fun j => CodingDraws.jointLawProbability hb hp ha ⟨hθ.1.le, hθ.2⟩
  have hmono : Antitone (fun j => meanDilatedRisk O π wIn H C₀ D₀ j t) := by
    apply antitone_nat_of_succ_le
    intro j
    let κ := weightedSampleLaw P π wIn H C₀ D₀ j
    let κ' := weightedSampleLaw P π wIn H C₀ D₀ (j + 1)
    let Y := Ω × (ℕ × ℕ × Marks H C₀) × ℝ
    let f (z : Nat.Primes × Y) := (z.2.1, (z.1.val * z.2.2.1.1, z.2.2.1.2), z.2.2.2)
    have hf : MeasurePreserving f (σ.prod κ) κ' := sample_advance P π wIn j
    letI : ∀ j, IsFiniteMeasure (weightedSampleLaw P π wIn H C₀ D₀ j) := fun j =>
      inferInstanceAs (IsFiniteMeasure (μ.prod ((jointLaw H C₀ D₀ j).prod offsetLaw)))
    letI : IsFiniteMeasure κ := ‹∀ j, IsFiniteMeasure (weightedSampleLaw P π wIn H C₀ D₀ j)› j
    have hπ : MeasurePreserving (Prod.snd : Nat.Primes × Y → Y) (σ.prod κ) κ :=
      measurePreserving_snd
    have hint (j : ℕ) : Integrable (sampleRisk O H C₀ t) (weightedSampleLaw P π wIn H C₀ D₀ j) :=
      integrable_ae_bound (sampleRisk_aeMeasurable O hpool π wIn j t)
        (sampleRisk_good (H := H) (C₀ := C₀) (D₀ := D₀) O π wIn j t)
    have h1 := hf.integrable_comp_of_integrable (hint (j + 1))
    have h2 := hπ.integrable_comp_of_integrable (hint j)
    have hP := (Measure.quasiMeasurePreserving_fst (μ := σ) (ν := κ)).ae (stepLaw_ae_mem_pool H C₀)
    have hg : ∀ᵐ x ∂μ, ∀ a : ℕ+, GoodPoint O H (P.D a x) ∧
        ∀ (p : pool H C₀) (w : Marks H C₀), (∀ q, w q ∈ Icc 0 1) →
          ∀ ξ ∈ Ico (0 : ℝ) 1, ∀ s,
            integratedRisk O H C₀ w (P.D ⟨p.val.val, p.val.property.pos⟩ (P.D a x)) ξ s ≤
              integratedRisk O H C₀ w (P.D a x) ξ (s - w p) := by
      apply (weighted_ac P π wIn).ae_le
      apply ae_all_iff.mpr
      intro a
      apply (reference_dilate P a).ae (p := fun y => GoodPoint O H y ∧
        ∀ (p : pool H C₀) (w : Marks H C₀), (∀ q, w q ∈ Icc 0 1) →
          ∀ ξ ∈ Ico (0 : ℝ) 1, ∀ s,
            integratedRisk O H C₀ w (P.D ⟨p.val.val, p.val.property.pos⟩ y) ξ s ≤
              integratedRisk O H C₀ w y ξ (s - w p))
      filter_upwards [CodingMarkChange.goodPoints O H, CodingDilate.dilationComparisons O H hH]
        with y hy hd
      exact ⟨hy, fun p w hw ξ hξ => (hd C₀ hpool p w hw ξ hξ).2⟩
    have hgood := hπ.quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_fst (μ := μ)
        (ν := (jointLaw H C₀ D₀ j).prod offsetLaw)).ae hg)
    have hmproj : MeasurePreserving (fun x : ℕ × ℕ × Marks H C₀ => x.2.2)
        (jointLaw H C₀ D₀ j) ν :=
      (measurePreserving_snd (μ := auxiliaryLaw H) (ν := ν)).comp
        (measurePreserving_snd (μ := multiplierLaw H C₀ j) (ν := (auxiliaryLaw H).prod ν))
    have hwm := hπ.quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_snd (μ := μ)
        (ν := (jointLaw H C₀ D₀ j).prod offsetLaw)).ae
        ((Measure.quasiMeasurePreserving_fst (μ := jointLaw H C₀ D₀ j) (ν := offsetLaw)).ae
          (hmproj.quasiMeasurePreserving.ae (markLaw_support H C₀ D₀ hθ))))
    have hξ := hπ.quasiMeasurePreserving.ae
      ((Measure.quasiMeasurePreserving_snd (μ := μ)
        (ν := (jointLaw H C₀ D₀ j).prod offsetLaw)).ae
        ((Measure.quasiMeasurePreserving_snd (μ := jointLaw H C₀ D₀ j) (ν := offsetLaw)).ae
          (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ico (a := (0 : ℝ)) (b := 1)))))
    have hle : ∀ᵐ z ∂σ.prod κ, sampleRisk O H C₀ t (f z) ≤ sampleRisk O H C₀ t z.2 := by
      filter_upwards [hP, hgood, hwm, hξ] with z hzp hzg hzw hzξ
      rcases z with ⟨p, x, ⟨b, d, w⟩, ξ⟩
      let a : ℕ+ := ⟨p.val, p.property.pos⟩
      let pp : pool H C₀ := ⟨p, hzp⟩
      by_cases hb' : 0 < b
      · have hp' := Nat.mul_pos p.property.pos hb'
        by_cases hd' : 0 < d
        · let b' : ℕ+ := ⟨b, hb'⟩
          let d' : ℕ+ := ⟨d, hd'⟩
          have hx := hzg (b' * d')
          have hstep := (hx.2 pp w hzw ξ hzξ t).trans
            (area_time_mono O _ hx.1 w ξ (sub_le_self _ (hzw pp).1))
          have he : P.D a (P.D (b' * d') x) = P.D (a * b' * d') x := by
            have hm : P.D a (P.D (b' * d') x) = P.D (a * (b' * d')) x :=
              congrFun (P.dilate_mul a (b' * d')) x
            simpa only [mul_assoc] using hm
          change integratedRisk O H C₀ w (P.D a (P.D (b' * d') x)) ξ t ≤ _ at hstep
          rw [he] at hstep
          simp only [f, sampleRisk, dite_eq_left hp', dite_eq_left hb', dite_eq_left hd', dilatedRisk]
          exact hstep
        · simp [f, sampleRisk, hb', hp', hd']
      · have hp' : ¬ 0 < p.val * b := by simp [Nat.eq_zero_of_not_pos hb']
        simp [f, sampleRisk, hb', hp']
    change (∫ z, sampleRisk O H C₀ t z ∂κ') ≤ ∫ z, sampleRisk O H C₀ t z ∂κ
    have f_eq : (∫ z, sampleRisk O H C₀ t z ∂κ') =
        ∫ z, sampleRisk O H C₀ t (f z) ∂σ.prod κ := by
      have hfm : AEStronglyMeasurable (sampleRisk O H C₀ t) κ' :=
        (hint (j + 1)).aestronglyMeasurable
      rw [← hf.map_eq] at hfm
      have he := integral_map hf.measurable.aemeasurable hfm
      rw [hf.map_eq] at he
      exact he
    have snd_eq : (∫ z, sampleRisk O H C₀ t z ∂κ) =
        ∫ z, sampleRisk O H C₀ t z.2 ∂σ.prod κ := by
      have hsm : AEStronglyMeasurable (sampleRisk O H C₀ t) κ := (hint j).aestronglyMeasurable
      rw [← hπ.map_eq] at hsm
      have he := integral_map hπ.measurable.aemeasurable hsm
      rw [hπ.map_eq] at he
      exact he
    rw [f_eq, snd_eq]
    exact integral_mono_ae h1 h2 hle
  exact hmono.antitoneOn _

end
end OrdinaryV89.CodingExchange
