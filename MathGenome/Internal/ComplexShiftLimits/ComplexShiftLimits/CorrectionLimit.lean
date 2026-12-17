import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CorrectionLimit
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PowerCorrection
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Data.Nat.Squarefree
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace ComplexShiftLimits.CorrectionLimit

open CorrectionLimitSpec
noncomputable section
open Classical

set_option backward.isDefEq.respectTransparency false

abbrev cappedValuation := CorrectionLimitSpec.cappedValuation
abbrev cappedCorrection := CorrectionLimitSpec.cappedCorrection
abbrev correctionTail := CorrectionLimitSpec.correctionTail
abbrev capError := CorrectionLimitSpec.capError
abbrev shiftedCorrection := CorrectionLimitSpec.shiftedCorrection
abbrev observation := CorrectionLimitSpec.observation
abbrev squarefreeCorrection := CorrectionLimitSpec.squarefreeCorrection

private theorem mem_primesThrough (D : ℕ) (p : Nat.Primes) :
    p ∈ primesThrough D ↔ p.val ≤ D := by
  change p ∈ (Finset.range (D + 1)).subtype Nat.Prime ↔ _
  rw [Finset.mem_subtype, Finset.mem_range, Nat.lt_succ_iff]

private theorem square_reciprocals :
    Summable (fun p : Nat.Primes => 1 / (p.val : ℝ)^2) :=
  (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).comp_injective
    Subtype.val_injective

private def changeExponent (B : Set Nat.Primes) (p : Nat.Primes) : ℕ :=
  if p ∈ B then 1 else 2

private theorem correction_eq_one {B : Set Nat.Primes} {J : PrimePowerTable}
    (hJ : IsPowerCorrection B J) (p : Nat.Primes) (k : ℕ)
    (hk : k < changeExponent B p) : J p k = 1 := by
  by_cases hp : p ∈ B
  · have : k = 0 := by simpa [changeExponent, hp, Nat.lt_one_iff] using hk
    rw [this, hJ.1]
  · have hlt : k < 2 := by simpa [changeExponent, hp] using hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact hJ.1 p
    · simpa [hp] using hJ.2 p

private theorem change_reciprocals {B : Set Nat.Primes}
    (hB : Summable (fun p : B => 1 / (p.val.val : ℝ))) :
    Summable (fun p : Nat.Primes => 1 / (p.val : ℝ)^(changeExponent B p)) := by
  have hb : Summable (B.indicator (fun p : Nat.Primes => 1 / (p.val : ℝ))) :=
    summable_subtype_iff_indicator.mp hB
  apply (hb.add square_reciprocals).of_nonneg_of_le (fun _ => by positivity)
  intro p
  by_cases hp : p ∈ B
  · simp only [changeExponent, if_pos hp, pow_one, Pi.add_apply, indicator_of_mem hp]
    exact le_add_of_nonneg_right (by positivity)
  · simp [changeExponent, hp]

private theorem valuationTail_real (p : Nat.Primes) (h : ℤ) (j : ℕ) :
    residueHaar.real {z | j ≤ valuation p (translate h z)} = 1 / (p.val : ℝ)^j := by
  rw [measureReal_def, ResidueBasics.valuationTail p h j, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, one_div]

theorem finiteProduct : finiteProductStatement := by
  intro B J hJ hB
  apply ae_all_iff.mpr
  intro h
  let E (p : Nat.Primes) : Set ProfiniteInt :=
    {z | changeExponent B p ≤ valuation p (translate h z)}
  have hmass (p : Nat.Primes) :
      residueHaar (E p) = ENNReal.ofReal (1 / (p.val : ℝ)^(changeExponent B p)) := by
    rw [← valuationTail_real p h, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hsum : (∑' p, residueHaar (E p)) ≠ ∞ := by
    simp_rw [hmass]
    exact (change_reciprocals hB).tsum_ofReal_ne_top
  filter_upwards [ae_finite_setOfPred_mem hsum] with z hz
  let s := hz.toFinset
  have hs (p : Nat.Primes) (hp : p ∉ s) : J p (valuation p (translate h z)) = 1 := by
    apply correction_eq_one hJ
    exact lt_of_not_ge fun hv => hp (hz.mem_toFinset.mpr hv)
  exact ⟨s, hs, tprod_eq_prod hs⟩

theorem cappedValuationReading : cappedValuationReadingStatement := by
  intro p K
  obtain ⟨F, hF⟩ := ResidueSampling.valuationReading p K
  refine ⟨fun a => if a = 0 then K else F a, ?_⟩
  intro z
  have he := leExtendedValuationIffResidueZero p z K
  by_cases hz : (K : WithTop ℤ) ≤ extendedValuation p z
  · simp [CorrectionLimitSpec.cappedValuation, hz, he.mp hz]
  · simp [CorrectionLimitSpec.cappedValuation, hz, mt he.mpr hz, hF z hz]

theorem cappedCorrectionReading : cappedCorrectionReadingStatement := by
  intro J D K
  choose F hF using fun p : Nat.Primes => cappedValuationReading p K
  refine ⟨fun a => ∏ p : primesThrough D, J p.val (F p.val (a p)), ?_⟩
  intro z
  simp only [hF, CorrectionLimitSpec.cappedCorrection]
  exact Finset.prod_coe_sort _ (fun p => J p (cappedValuation p K z))

open private measurable_shifted_valuation valuation_mass from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueBasics

private theorem valuation_eq_mass (p : Nat.Primes) (h : ℤ) (ν : ℕ) :
    residueHaar.real {z | valuation p (translate h z) = ν} =
      ((p.val : ℝ)⁻¹)^ν * (1 - (p.val : ℝ)⁻¹) := by
  have he : {z | valuation p (translate h z) = ν} =
      (fun z => valuation p (translate h z)) ⁻¹' {ν} := rfl
  rw [he, ← map_measureReal_apply (measurable_shifted_valuation p h) (measurableSet_singleton ν)]
  exact valuation_mass p h ν

theorem squarefreeCorrectionFormula : squarefreeCorrectionStatement := by
  classical
  refine ⟨⟨by simp [CorrectionLimitSpec.squarefreeCorrection],
    by simp [CorrectionLimitSpec.squarefreeCorrection]⟩, ?_⟩
  intro n
  unfold PowerCorrectionSpec.extendPrimePowers Finsupp.prod
  by_cases hn : Squarefree n.val
  · rw [if_pos hn]
    apply Finset.prod_eq_one
    intro p hp
    simp only [CorrectionLimitSpec.squarefreeCorrection, if_pos (hn.natFactorization_le_one p),
      dite_eq_ite, ite_self]
  · rw [if_neg hn]
    have he := mt (Nat.squarefree_iff_factorization_le_one n.property.ne').mpr hn
    push_neg at he
    obtain ⟨p, hp⟩ := he
    have hp0 : n.val.factorization p ≠ 0 := (Nat.zero_lt_one.trans hp).ne'
    have hmem := Finsupp.mem_support_iff.mpr hp0
    have hpprime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n.val ▸ hmem)
    apply Finset.prod_eq_zero hmem
    simp only [dif_pos hpprime, CorrectionLimitSpec.squarefreeCorrection]
    exact if_neg (not_le.mpr hp)

theorem revival : revivalStatement := by
  intro B J p ν hJ hp _ hν
  refine ⟨?_, ?_, ?_⟩
  · have hh := extendPrimePowersAt J p 1 (hJ.1 p)
    let P : ℕ+ := ⟨p.val, p.property.pos⟩
    have hone : P ^ (1 : ℕ) = P :=
      Subtype.ext ((PNat.pow_coe P 1).trans (pow_one _))
    change extendPrimePowers J (P ^ (1 : ℕ)) = J p 1 at hh
    rw [hone, hJ.2 p, if_pos hp] at hh
    exact hh
  · rw [extendPrimePowersAt J p ν (hJ.1 p)]
    exact hν
  · intro h
    rw [valuation_eq_mass]
    have pp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
    exact mul_pos (by positivity) (sub_pos.mpr (inv_lt_one_of_one_lt₀ pp))

private theorem real_iUnion_le_of_summable {X I : Type*} [MeasurableSpace X] [Countable I]
    {μ : Measure X} [IsFiniteMeasure μ] (E : I → Set X) (a : I → ℝ)
    (ha : Summable a) (h₀ : ∀ i, 0 ≤ a i) (h : ∀ i, μ.real (E i) ≤ a i) :
    μ.real (⋃ i, E i) ≤ ∑' i, a i := by
  have he (i : I) : μ (E i) ≤ ENNReal.ofReal (a i) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E i))]
    exact ENNReal.ofReal_le_ofReal (h i)
  have ht := (measure_iUnion_le E).trans (ENNReal.tsum_le_tsum he)
  rw [← ENNReal.ofReal_tsum_of_nonneg h₀ ha] at ht
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr ht |>.trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg h₀))

private theorem extendedValuationTail_real (p : Nat.Primes) (h : ℤ) (j : ℕ) :
    residueHaar.real {z | (j : WithTop ℤ) ≤ extendedValuation p (translate h z)} =
      1 / (p.val : ℝ)^j := by
  rw [measureReal_def, ResidueBasics.extendedValuationTail p h j, ENNReal.toReal_inv,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, one_div]

theorem haarApproximation : haarApproximationStatement := by
  intro B J hJ hB D K h
  let I := {p : B // D < p.val.val}
  let T := {p : Nat.Primes // D < p.val}
  let E (p : I) := {z | 1 ≤ valuation p.val.val (translate h z)}
  let F (p : T) := {z | 2 ≤ valuation p.val (translate h z)}
  let G (p : Nat.Primes) := {z | (K : WithTop ℤ) ≤ extendedValuation p (translate h z)}
  have hE : residueHaar.real (⋃ p, E p) ≤ ∑' p : I, 1 / (p.val.val.val : ℝ) :=
    real_iUnion_le_of_summable E _ (hB.comp_injective Subtype.val_injective)
      (fun _ => by positivity) (fun p => by simpa [E] using (valuationTail_real p.val.val h 1).le)
  have hF : residueHaar.real (⋃ p, F p) ≤ ∑' p : T, 1 / (p.val.val : ℝ)^2 :=
    real_iUnion_le_of_summable F _ (square_reciprocals.comp_injective Subtype.val_injective)
      (fun _ => by positivity) (fun p => (valuationTail_real p.val h 2).le)
  have hG : residueHaar.real (⋃ p ∈ primesThrough D, G p) ≤ capError D K := by
    refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
    simp only [G, extendedValuationTail_real, CorrectionLimitSpec.capError]
  have sub : {z | observation (residueCorrection J (translate h z)) ≠
          observation (cappedCorrection J D K (translate h z))} ⊆
      ((⋃ p, E p) ∪ (⋃ p, F p)) ∪ (⋃ p ∈ primesThrough D, G p) := by
    intro z hz
    by_contra hn
    apply hz
    congr 1
    have hout (p : Nat.Primes) (hp : p ∉ primesThrough D) :
        J p (valuation p (translate h z)) = 1 := by
      have hD : D < p.val := not_le.mp (mt (mem_primesThrough D p).mpr hp)
      apply correction_eq_one hJ
      by_cases hb : p ∈ B
      · exact lt_of_not_ge fun hv => hn (Or.inl (Or.inl
          (mem_iUnion.mpr ⟨⟨⟨p, hb⟩, hD⟩, by simpa [changeExponent, hb, E, F] using hv⟩)))
      · exact lt_of_not_ge fun hv => hn (Or.inl (Or.inr
          (mem_iUnion.mpr ⟨⟨p, hD⟩, by simpa [changeExponent, hb, E, F] using hv⟩)))
    change (∏' p, J p (valuation p (translate h z))) = _
    rw [tprod_eq_prod hout]
    apply Finset.prod_congr rfl
    intro p hp
    have hnp : ¬ (K : WithTop ℤ) ≤ extendedValuation p (translate h z) :=
      fun hv => hn (Or.inr (mem_iUnion₂.mpr ⟨p, hp, hv⟩))
    simp [CorrectionLimitSpec.cappedValuation, hnp]
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  exact add_le_add ((measureReal_union_le _ _).trans (add_le_add hE hF)) hG

private def localLive (J : PrimePowerTable) (p : Nat.Primes) (h : ℤ) : Set ProfiniteInt :=
  {z | J p (valuation p (translate h z)) ≠ 0}

private theorem localLive_measurable (J : PrimePowerTable) (p : Nat.Primes) (h : ℤ) :
    MeasurableSet (localLive J p h) := by
  exact measurable_shifted_valuation p h ((Set.to_countable {ν : ℕ | J p ν ≠ 0}).measurableSet)

private theorem localLive_mass (J : PrimePowerTable) (p : Nat.Primes) (h : ℤ) :
    residueHaar.real (localLive J p h) = correctionLocalDensity J p := by
  let V := fun z => valuation p (translate h z)
  let S : Set ℕ := {ν | J p ν ≠ 0}
  have hm : (∑' ν : S, residueHaar (V ⁻¹' {ν.val})) = residueHaar (V ⁻¹' S) :=
    tsum_measure_preimage_singleton S.to_countable
      (fun n _ => measurable_shifted_valuation p h (measurableSet_singleton n))
  change (residueHaar (V ⁻¹' S)).toReal = _
  rw [← hm, ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _)]
  simp_rw [show ∀ ν : S, (residueHaar (V ⁻¹' {ν.val})).toReal =
      ((p.val : ℝ)⁻¹)^ν.val * (1 - (p.val : ℝ)⁻¹) from fun ν => valuation_eq_mass p h ν]
  rw [tsum_mul_right, tsum_subtype]
  simp only [S, Set.indicator, mem_setOf_eq, correctionLocalDensity,
    PowerCorrectionSpec.correctionLocalDensity, one_div]
  ring

private theorem haar_live (B : Set Nat.Primes) (J : PrimePowerTable)
    (hJ : IsPowerCorrection B J) (hB : Summable (fun p : B => 1 / (p.val.val : ℝ))) :
    0 < correctionDensity J ∧ ∀ h : ℤ,
      residueHaar.real {z | residueCorrection J (translate h z) ≠ 0} = correctionDensity J := by
  have hnonneg (p : Nat.Primes) : 0 ≤ 1 - correctionLocalDensity J p := by
    rw [← localLive_mass J p 0]
    exact sub_nonneg.mpr (measureReal_le_one)
  have hle (p : Nat.Primes) :
      1 - correctionLocalDensity J p ≤ 1 / (p.val : ℝ)^changeExponent B p := by
    have hc := measureReal_compl (μ := residueHaar) (localLive_measurable J p 0)
    rw [probReal_univ, localLive_mass] at hc
    rw [← hc, ← valuationTail_real p 0 (changeExponent B p)]
    refine measureReal_mono ?_ (measure_ne_top residueHaar _)
    intro z hz
    change changeExponent B p ≤ valuation p (translate 0 z)
    apply not_lt.mp
    intro hlt
    apply hz
    change J p (valuation p (translate 0 z)) ≠ 0
    rw [correction_eq_one hJ p _ hlt]
    exact one_ne_zero
  have hpos (p : Nat.Primes) : 0 < correctionLocalDensity J p := by
    rw [← localLive_mass J p 0]
    have hsub : {z | valuation p (translate 0 z) = 0} ⊆ localLive J p 0 := by
      intro z hz
      change J p (valuation p (translate 0 z)) ≠ 0
      rw [show valuation p (translate 0 z) = 0 from hz, hJ.1]
      exact one_ne_zero
    refine lt_of_lt_of_le ?_ (measureReal_mono hsub)
    rw [valuation_eq_mass, pow_zero, one_mul]
    apply sub_pos.mpr
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)
  let f := fun p : Nat.Primes => correctionLocalDensity J p - 1
  have hs : Summable (fun p => ‖f p‖) := by
    apply (change_reciprocals hB).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro p
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp (hnonneg p)))]
    simpa [f, neg_sub] using hle p
  have hf (p : Nat.Primes) : 1 + f p = correctionLocalDensity J p := by simp [f]
  have hm : Multipliable (correctionLocalDensity J) := by
    simpa only [hf] using multipliable_one_add_of_summable hs
  have hnz : correctionDensity J ≠ 0 := by
    have hh := tprod_one_add_ne_zero_of_summable (fun p => by rw [hf]; exact (hpos p).ne') hs
    simpa only [PowerCorrectionSpec.correctionDensity, hf] using hh
  refine ⟨lt_of_le_of_ne (tprod_nonneg fun p => (hpos p).le) hnz.symm, ?_⟩
  intro h
  let A (s : Finset Nat.Primes) := ⋂ p ∈ s, localLive J p h
  have hA (s : Finset Nat.Primes) : MeasurableSet (A s) :=
    MeasurableSet.biInter s.countable_toSet fun p _ => localLive_measurable J p h
  have hant : Antitone A := fun _ _ hst _ hz =>
    mem_iInter₂.mpr fun p hp => mem_iInter₂.mp hz p (hst hp)
  have hr : Tendsto (fun s => residueHaar.real (A s)) atTop
      (𝓝 (residueHaar.real (⋂ s, A s))) := by
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iInter_atTop (fun s => (hA s).nullMeasurableSet) hant
        ⟨∅, measure_ne_top _ _⟩)
  have hprod (s : Finset Nat.Primes) :
      residueHaar.real (A s) = ∏ p ∈ s, correctionLocalDensity J p := by
    have he (p : Nat.Primes) : localLive J p h =
        (fun z => valuation p (translate h z)) ⁻¹' {ν | J p ν ≠ 0} := rfl
    change (residueHaar (⋂ p ∈ s, localLive J p h)).toReal = _
    rw [show residueHaar (⋂ p ∈ s, localLive J p h) = ∏ p ∈ s, residueHaar (localLive J p h) by
      simp_rw [he]
      exact (ResidueBasics.valuationsIndependent h).measure_inter_preimage_eq_mul s
        (fun _ _ => (Set.to_countable _).measurableSet)]
    rw [ENNReal.toReal_prod]
    simp only [← measureReal_def, localLive_mass]
  have heq : residueHaar.real (⋂ s, A s) = correctionDensity J := by
    simp_rw [hprod] at hr
    exact tendsto_nhds_unique hr hm.hasProd
  rw [← heq, measureReal_def, measureReal_def]
  congr 1
  apply measure_congr
  filter_upwards [finiteProduct B J hJ hB] with z hz
  obtain ⟨s, hs, hsprod⟩ := hz h
  apply propext
  change (residueCorrection J (translate h z) ≠ 0) ↔ z ∈ ⋂ s, A s
  change (PowerCorrectionSpec.residueCorrection J (ResidueSpec.translate h z) ≠ 0) ↔ _
  rw [hsprod, Finset.prod_ne_zero_iff]
  constructor
  · intro hh
    refine mem_iInter.mpr fun t => mem_iInter₂.mpr fun p _ => ?_
    by_cases hp : p ∈ s
    · exact hh p hp
    · change J p (valuation p (translate h z)) ≠ 0
      rw [hs p hp]
      exact one_ne_zero
  · intro hh p hp
    exact mem_iInter₂.mp (mem_iInter.mp hh s) p hp

private abbrev prefixMeasure (N : Positive) : Measure ℕ := ShiftSpec.uniformPrefix N

private def prefixHits (N : Positive) (A : Set ℕ) : Finset ℕ :=
  (Finset.Icc 1 N.val).filter (· ∈ A)

private theorem mem_prefixHits {N : Positive} {A : Set ℕ} {n : ℕ} :
    n ∈ prefixHits N A ↔ (1 ≤ n ∧ n ≤ N.val) ∧ n ∈ A := by
  rw [prefixHits, Finset.mem_filter, Finset.mem_Icc]

private theorem prefix_mass (N : Positive) (A : Set ℕ) :
    (prefixMeasure N).real A = ((prefixHits N A).card : ℝ) / N.val := by
  have he : A ∩ Icc 1 N.val = ↑(prefixHits N A) := by
    ext n
    change (n ∈ A ∧ 1 ≤ n ∧ n ≤ N.val) ↔ n ∈ prefixHits N A
    rw [mem_prefixHits, and_comm]
  change (uniformOn (Icc 1 N.val) A).toReal = _
  rw [uniformOn, ProbabilityTheory.cond_apply measurableSet_Icc, inter_comm, he,
    Measure.count_apply_finset, ← Finset.coe_Icc, Measure.count_apply_finset]
  simp [Nat.card_Icc, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]

private theorem prefix_dvd (N : Positive) (q : ℕ) :
    (prefixMeasure N).real {n | q ∣ n} ≤ 1 / (q : ℝ) := by
  rw [prefix_mass]
  have ht : prefixHits N {n | q ∣ n} =
      ((Finset.range (N.val + 1)).filter (fun n => n ≠ 0 ∧ q ∣ n)) := by
    ext n
    rw [mem_prefixHits, Finset.mem_filter, Finset.mem_range]
    change ((1 ≤ n ∧ n ≤ N.val) ∧ q ∣ n) ↔ n < N.val + 1 ∧ n ≠ 0 ∧ q ∣ n
    omega
  rw [ht, Nat.card_multiples']
  by_cases hq : q = 0
  · simp [hq]
  · have hq' : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq
    have hN' : 0 < (N.val : ℝ) := by exact_mod_cast N.property
    rw [div_le_div_iff₀ hN' hq', one_mul, ← Nat.cast_mul]
    exact_mod_cast Nat.div_mul_le_self N.val q

/-- Translate the entire event before taking a union bound over divisors. -/
private theorem prefix_shift_le (N : Positive) (h : ℤ) (A : Set ℕ) :
    (prefixMeasure N).real {n : ℕ | ¬(1 ≤ (n : ℤ) + h ∧ (n : ℤ) + h ≤ (N.val : ℤ)) ∨
        ((n : ℤ) + h).toNat ∈ A} ≤ (prefixMeasure N).real A + (h.natAbs : ℝ) / N.val := by
  let W := fun n : ℕ => 1 ≤ (n : ℤ) + h ∧ (n : ℤ) + h ≤ (N.val : ℤ)
  let E : Set ℕ := {n | W n ∧ ((n : ℤ) + h).toNat ∈ A}
  let F : Set ℕ := {n | ¬ W n}
  have hsub : {n : ℕ | ¬(1 ≤ (n : ℤ) + h ∧ (n : ℤ) + h ≤ (N.val : ℤ)) ∨
        ((n : ℤ) + h).toNat ∈ A} ⊆ E ∪ F := by
    intro n hn
    by_cases hw : W n
    · exact Or.inl ⟨hw, hn.resolve_left (not_not.mpr hw)⟩
    · exact Or.inr hw
  have hE : (prefixMeasure N).real E ≤ (prefixMeasure N).real A := by
    rw [prefix_mass, prefix_mass]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    exact Finset.card_le_card_of_injOn (fun n : ℕ => ((n : ℤ) + h).toNat)
      (s := prefixHits N E) (t := prefixHits N A)
      (by
        intro n hn
        have hh : W n ∧ ((n : ℤ) + h).toNat ∈ A := (mem_prefixHits.mp hn).2
        refine mem_prefixHits.mpr ⟨?_, hh.2⟩
        have hh' := hh.1
        unfold W at hh'
        change 1 ≤ ((n : ℤ) + h).toNat ∧ ((n : ℤ) + h).toNat ≤ N.val
        omega)
      (by
        intro n hn m hm he
        have h₁ : W n := (mem_prefixHits.mp hn).2.1
        have h₂ : W m := (mem_prefixHits.mp hm).2.1
        unfold W at h₁ h₂
        change ((n : ℤ) + h).toNat = ((m : ℤ) + h).toNat at he
        omega)
  have hF : (prefixMeasure N).real F ≤ (h.natAbs : ℝ) / N.val := by
    rw [prefix_mass]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    by_cases hh : h < 0
    · calc
        _ ≤ (Finset.Icc 1 h.natAbs).card := Finset.card_le_card (by
          intro n hn
          obtain ⟨hb, he⟩ := mem_prefixHits.mp hn
          change ¬ W n at he
          unfold W at he
          rw [Finset.mem_Icc]
          omega)
        _ = h.natAbs := by simp [Nat.card_Icc]
    · calc
        _ ≤ (Finset.Icc (N.val - h.natAbs + 1) N.val).card := Finset.card_le_card (by
          intro n hn
          obtain ⟨hb, he⟩ := mem_prefixHits.mp hn
          change ¬ W n at he
          unfold W at he
          rw [Finset.mem_Icc]
          omega)
        _ ≤ h.natAbs := by simp only [Nat.card_Icc]; omega
  exact (measureReal_mono (μ := prefixMeasure N) hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add hE hF))

private def omittedDivisibility (B : Set Nat.Primes) (D : ℕ) : Set ℕ :=
  {n | ∃ p : Nat.Primes, D < p.val ∧ p.val ^ changeExponent B p ∣ n}

private theorem prefix_omitted (B : Set Nat.Primes)
    (hB : Summable (fun p : B => 1 / (p.val.val : ℝ))) (D : ℕ) (N : Positive) :
    (prefixMeasure N).real (omittedDivisibility B D) ≤ correctionTail B D := by
  let I := {p : B // D < p.val.val}
  let T := {p : Nat.Primes // D < p.val}
  let E (p : I) := {n | p.val.val.val ∣ n}
  let F (p : T) := {n | p.val.val^2 ∣ n}
  have hsub : omittedDivisibility B D ⊆ (⋃ p, E p) ∪ (⋃ p, F p) := by
    intro n hn
    obtain ⟨p, hp, hd⟩ := hn
    by_cases hb : p ∈ B
    · exact Or.inl (mem_iUnion.mpr ⟨⟨⟨p, hb⟩, hp⟩, by simpa [changeExponent, hb, E] using hd⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨p, hp⟩, by simpa [changeExponent, hb, F] using hd⟩)
  have hE := real_iUnion_le_of_summable (μ := prefixMeasure N) E (fun p => 1 / (p.val.val.val : ℝ))
    (hB.comp_injective Subtype.val_injective) (fun _ => by positivity)
    (fun p => prefix_dvd N p.val.val.val)
  have hF := real_iUnion_le_of_summable (μ := prefixMeasure N) F (fun p => 1 / (p.val.val : ℝ)^2)
    (square_reciprocals.comp_injective Subtype.val_injective) (fun _ => by positivity)
    (fun p => by
      change (prefixMeasure N).real {n | p.val.val^2 ∣ n} ≤ 1 / (p.val.val : ℝ)^2
      rw [← Nat.cast_pow]
      exact prefix_dvd N (p.val.val^2))
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hE hF))

theorem arithmeticTail : arithmeticTailStatement := by
  intro B hB D h N
  refine (measureReal_mono (μ := prefixMeasure N) (s₂ := {n | ¬(1 ≤ (n : ℤ) + h ∧ (n : ℤ) + h ≤ (N.val : ℤ)) ∨
    ((n : ℤ) + h).toNat ∈ omittedDivisibility B D}) ?_).trans
      ((prefix_shift_le N h _).trans (add_le_add_left (prefix_omitted B hB D N) _))
  exact fun _ hn => Or.inr hn.2

private theorem natCast_translate (n : ℕ) (h : ℤ) (hh : 0 ≤ (n : ℤ) + h) :
    translate h (n : ProfiniteInt) = (((n : ℤ) + h).toNat : ProfiniteInt) := by
  change (n : ProfiniteInt) + (h : ProfiniteInt) = _
  rw [← Int.cast_natCast (R := ProfiniteInt) n, ← Int.cast_add,
    ← Int.cast_natCast (R := ProfiniteInt), Int.toNat_of_nonneg hh]

private theorem extendPrimePowers_as_tprod (J : PrimePowerTable)
    (h0 : ∀ p, J p 0 = 1) (m : Positive) :
    extendPrimePowers J m = ∏' p : Nat.Primes, J p (m.val.factorization p.val) := by
  let s := m.val.factorization.support.subtype Nat.Prime
  have hmap : s.map (Function.Embedding.subtype Nat.Prime) = m.val.factorization.support := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
      exact Finset.mem_subtype.mp hq
    · intro hp
      have hp' := Nat.prime_of_mem_primeFactors (Nat.support_factorization m.val ▸ hp)
      exact Finset.mem_map.mpr ⟨⟨p, hp'⟩, Finset.mem_subtype.mpr hp, rfl⟩
  have hs (p : Nat.Primes) (hp : p ∉ s) : J p (m.val.factorization p.val) = 1 := by
    rw [Finsupp.notMem_support_iff.mp (mt Finset.mem_subtype.mpr hp), h0]
  rw [tprod_eq_prod hs]
  change PowerCorrectionSpec.extendPrimePowers J m = _
  unfold PowerCorrectionSpec.extendPrimePowers Finsupp.prod
  rw [← hmap]
  apply Finset.prod_subtype_map_embedding
  intro p _
  simp [p.property]

private theorem capped_valuation_of_not_dvd (p : Nat.Primes) (K m : ℕ)
    (hm : ¬p.val ^ K ∣ m) : cappedValuation p K (m : ProfiniteInt) = m.factorization p.val := by
  letI : NeZero (p.val^K) := ⟨pow_ne_zero _ p.property.ne_zero⟩
  have he := leExtendedValuationIffResidueZero p (m : ProfiniteInt) K
  have hz : ¬ (K : WithTop ℤ) ≤ extendedValuation p (m : ProfiniteInt) := by
    intro hh
    have heq := he.mp hh
    change OrdinaryV89.ProfiniteInt.residue (p.val ^ K) (m : ProfiniteInt) = 0 at heq
    rw [map_natCast] at heq
    exact hm ((ZMod.natCast_eq_zero_iff _ _).mp heq)
  simp only [CorrectionLimitSpec.cappedValuation, if_neg hz]
  exact ResidueSampling.valuationNatCast p m

private def retainedDivisibility (D K : ℕ) : Set ℕ :=
  {n | ∃ p ∈ primesThrough D, p.val ^ K ∣ n}

private theorem prefix_retained (D K : ℕ) (N : Positive) :
    (prefixMeasure N).real (retainedDivisibility D K) ≤ capError D K := by
  have he : retainedDivisibility D K = ⋃ p ∈ primesThrough D, {n | p.val ^ K ∣ n} := by
    ext n
    simp [retainedDivisibility, mem_iUnion]
  rw [he]
  refine (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  simpa [Nat.cast_pow] using prefix_dvd N (p.val ^ K)

theorem arithmeticApproximation : arithmeticApproximationStatement := by
  intro B J hJ hB D K h N
  let A := omittedDivisibility B D ∪ retainedDivisibility D K
  have hsub : {n | observation (shiftedCorrection J h n) ≠
          observation (cappedCorrection J D K (translate h (n : ProfiniteInt)))} ⊆
      {n | ¬(1 ≤ (n : ℤ) + h ∧ (n : ℤ) + h ≤ (N.val : ℤ)) ∨
        ((n : ℤ) + h).toNat ∈ A} := by
    intro n hn
    by_cases hw : 1 ≤ (n : ℤ) + h ∧ (n : ℤ) + h ≤ (N.val : ℤ)
    · right
      by_contra he
      apply hn
      congr 1
      have hpos : 0 < (n : ℤ) + h := by omega
      let m : Positive := ⟨((n : ℤ) + h).toNat, by omega⟩
      have hs (p : Nat.Primes) (hp : p ∉ primesThrough D) :
          J p (m.val.factorization p.val) = 1 := by
        have hp' := not_le.mp (mt (mem_primesThrough D p).mpr hp)
        apply correction_eq_one hJ
        exact lt_of_not_ge (fun hv => he (Or.inl
          ⟨p, hp', (p.property.pow_dvd_iff_le_factorization m.property.ne').mpr hv⟩))
      calc
        shiftedCorrection J h n = extendPrimePowers J m := by
          simp [CorrectionLimitSpec.shiftedCorrection, ShiftSpec.extend, hpos, m]
        _ = ∏ p ∈ primesThrough D, J p (m.val.factorization p.val) :=
          (extendPrimePowers_as_tprod J hJ.1 m).trans (tprod_eq_prod hs)
        _ = _ := by
          rw [natCast_translate n h hpos.le]
          apply Finset.prod_congr rfl
          intro p hp
          change J p (m.val.factorization p.val) = J p (cappedValuation p K (m.val : ProfiniteInt))
          rw [capped_valuation_of_not_dvd p K m.val (fun hd => he (Or.inr ⟨p, hp, hd⟩))]
    · exact Or.inl hw
  refine (measureReal_mono (μ := prefixMeasure N) hsub).trans ((prefix_shift_le N h A).trans ?_)
  apply add_le_add_left
  exact (measureReal_union_le _ _).trans
    (add_le_add (prefix_omitted B hB D N) (prefix_retained D K N))

private theorem tail_tendsto_zero {I : Type*} (v : I → ℕ) {f : I → ℝ}
    (hf : Summable f) (hv : ∀ D, {i | v i ≤ D}.Finite) :
    Tendsto (fun D : ℕ => ∑' i : {i // D < v i}, f i.val) atTop (𝓝 0) := by
  let s (D : ℕ) := (hv D).toFinset
  have hs : Tendsto s atTop atTop := by
    refine tendsto_atTop.mpr fun t => ?_
    filter_upwards [eventually_ge_atTop (t.sup v)] with D hD
    intro i hi
    exact (hv D).mem_toFinset.mpr ((Finset.le_sup (f := v) hi).trans hD)
  have hh (D : ℕ) : (∑' i : {i // D < v i}, f i.val) =
      (∑' i, f i) - ∑ i ∈ s D, f i := by
    have he : {i | D < v i} = (↑(s D) : Set I)ᶜ := by
      ext i
      simp [s, not_le]
    rw [show (∑' i : {i // D < v i}, f i.val) = ∑' i : ↥((↑(s D) : Set I)ᶜ), f i.val by rw [← he]; rfl]
    exact eq_sub_of_add_eq' (hf.sum_add_tsum_subtype_compl (s D))
  simp_rw [hh]
  simpa only [sub_self, Function.comp_def] using
    (tendsto_const_nhds (x := ∑' i, f i)).sub (hf.hasSum.comp hs)

private theorem correctionTail_tendsto {B : Set Nat.Primes}
    (hB : Summable (fun p : B => 1 / (p.val.val : ℝ))) :
    Tendsto (correctionTail B) atTop (𝓝 0) := by
  have hfin (D : ℕ) : {p : Nat.Primes | p.val ≤ D}.Finite :=
    (Set.finite_Iic D).preimage Subtype.val_injective.injOn
  have h₁ := tail_tendsto_zero (fun p : B => p.val.val) hB
    (fun D => (hfin D).preimage Subtype.val_injective.injOn)
  have h₂ := tail_tendsto_zero (fun p : Nat.Primes => p.val) square_reciprocals hfin
  change Tendsto (fun D => CorrectionLimitSpec.correctionTail B D) _ _
  simpa only [CorrectionLimitSpec.correctionTail, add_zero] using h₁.add h₂

private theorem capError_tendsto (D : ℕ) : Tendsto (capError D) atTop (𝓝 0) := by
  have hh (p : Nat.Primes) : Tendsto (fun K : ℕ => 1 / (p.val : ℝ)^K) atTop (𝓝 0) := by
    have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
    simp only [one_div, ← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hp)
  change Tendsto (fun K => CorrectionLimitSpec.capError D K) _ _
  simpa only [CorrectionLimitSpec.capError, Finset.sum_const_zero] using
    tendsto_finset_sum (primesThrough D) (fun p _ => hh p)

theorem jointApproximation : jointApproximationStatement := by
  intro B J hJ hB H ε hε
  let η := ε / (3 * ((H.card : ℝ) + 1))
  have hη : 0 < η := by positivity
  have hsize : (H.card : ℝ) * (3 * η) < ε := by
    have hd : (0 : ℝ) < H.card + 1 := by positivity
    calc
      _ = ε * (H.card : ℝ) / ((H.card : ℝ) + 1) := by dsimp [η]; field_simp
      _ < _ := by rw [div_lt_iff₀ hd]; linarith
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.mp ((correctionTail_tendsto hB).eventually (gt_mem_nhds hη))
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((capError_tendsto D).eventually (gt_mem_nhds hη))
  refine ⟨K₀, fun K hK => ?_⟩
  have htail := hD₀ D hD
  have hcap := hK₀ K hK
  have hshift (h : ℤ) : Tendsto (fun N : ℕ => (h.natAbs : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hend : ∀ᶠ N : ℕ in atTop, ∀ h ∈ H, (h.natAbs : ℝ) / (N : ℝ) < η :=
    (Filter.eventually_all_finset H).mpr fun h _ => (hshift h).eventually (gt_mem_nhds hη)
  constructor
  · filter_upwards [hend] with N hN hpos
    let E (h : ℤ) : Set ℕ := {n | observation (shiftedCorrection J h n) ≠
      observation (cappedCorrection J D K (translate h (n : ProfiniteInt)))}
    have he : {n | ∃ h ∈ H, n ∈ E h} = ⋃ h ∈ H, E h := by ext n; simp only [Set.mem_setOf_eq, mem_iUnion, exists_prop]
    change (prefixMeasure ⟨N, hpos⟩).real {n | ∃ h ∈ H, n ∈ E h} < ε
    rw [he]
    refine (measureReal_biUnion_finset_le _ _).trans_lt (lt_of_le_of_lt ?_ hsize)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro h hh
    exact (arithmeticApproximation B J hJ hB D K h ⟨N, hpos⟩).trans (by
      change correctionTail B D + capError D K + (h.natAbs : ℝ) / (N : ℝ) ≤ 3 * η
      have hend' := hN h hh
      linarith)
  · let E (h : ℤ) : Set ProfiniteInt := {z | observation (residueCorrection J (translate h z)) ≠
          observation (cappedCorrection J D K (translate h z))}
    have he : {z | ∃ h ∈ H, z ∈ E h} = ⋃ h ∈ H, E h := by ext z; simp only [Set.mem_setOf_eq, mem_iUnion, exists_prop]
    change residueHaar.real {z | ∃ h ∈ H, z ∈ E h} < ε
    rw [he]
    refine (measureReal_biUnion_finset_le _ _).trans_lt (lt_of_le_of_lt ?_ hsize)
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro h hh
    exact (haarApproximation B J hJ hB D K h).trans (by
      change correctionTail B D + capError D K ≤ 3 * η
      linarith)

theorem logTightness : logTightnessStatement := by
  intro B J hJ hB H ε hε
  obtain ⟨D, hD⟩ := jointApproximation B J hJ hB H hε
  obtain ⟨K, hK⟩ := hD D le_rfl
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hK K le_rfl).1
  obtain ⟨F, hF⟩ := cappedCorrectionReading J D K
  letI (p : primesThrough D) : NeZero (p.val.val ^ K) :=
    ⟨pow_ne_zero _ p.val.property.ne_zero⟩
  let M₁ := ∑ a : ((p : primesThrough D) → ZMod (p.val.val ^ K)), |Real.log ‖F a‖|
  let M₂ := ∑ n ∈ Finset.range N₀, ∑ h ∈ H, |Real.log ‖shiftedCorrection J h n‖|
  refine ⟨max M₁ M₂, fun N => ?_⟩
  by_cases hN : N₀ ≤ N.val
  · refine (measureReal_mono (μ := prefixMeasure N) ?_).trans_lt (hN₀ N.val hN N.property)
    intro n hn
    obtain ⟨h, hh, _, hv⟩ := hn
    refine ⟨h, hh, ?_⟩
    intro he
    have he' := congrArg Prod.fst he
    change shiftedCorrection J h n = cappedCorrection J D K (translate h (n : ProfiniteInt)) at he'
    change max M₁ M₂ < |Real.log ‖shiftedCorrection J h n‖| at hv
    rw [he'] at hv
    change max M₁ M₂ < |Real.log ‖CorrectionLimitSpec.cappedCorrection J D K
      (ResidueSpec.translate h (n : ProfiniteInt))‖| at hv
    rw [← hF (translate h (n : ProfiniteInt))] at hv
    have hle : |Real.log ‖F (fun p => residue (p.val.val ^ K) (translate h (n : ProfiniteInt)))‖| ≤ M₁ :=
      Finset.single_le_sum (fun a _ => abs_nonneg (Real.log ‖F a‖)) (Finset.mem_univ _)
    exact (hv.trans_le (hle.trans (le_max_left _ _))).false
  · rw [prefix_mass]
    have hzero : prefixHits N {n | ∃ h ∈ H, shiftedCorrection J h n ≠ 0 ∧
        max M₁ M₂ < |Real.log ‖shiftedCorrection J h n‖|} = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro n hn
      obtain ⟨hb, h, hh, _, hv⟩ := mem_prefixHits.mp hn
      have hn₀ : n ∈ Finset.range N₀ := Finset.mem_range.mpr (by omega)
      have hle : |Real.log ‖shiftedCorrection J h n‖| ≤ M₂ :=
        (Finset.single_le_sum (fun i _ => abs_nonneg (Real.log ‖shiftedCorrection J i n‖)) hh).trans
          (Finset.single_le_sum (fun m _ => Finset.sum_nonneg
            (fun i _ => abs_nonneg (Real.log ‖shiftedCorrection J i m‖))) hn₀)
      exact (hv.trans_le (hle.trans (le_max_right _ _))).false
    rw [hzero]
    simpa using hε

private theorem capped_live_clopen (J : PrimePowerTable) (D K : ℕ) (h : ℤ) :
    IsClopen {z | cappedCorrection J D K (translate h z) ≠ 0} := by
  obtain ⟨F, hF⟩ := cappedCorrectionReading J D K
  letI (p : primesThrough D) : NeZero (p.val.val ^ K) :=
    ⟨pow_ne_zero _ p.val.property.ne_zero⟩
  let R (z : ProfiniteInt) (p : primesThrough D) := residue (p.val.val ^ K) (translate h z)
  have hr : Continuous R := continuous_pi fun p =>
    (OrdinaryV89.ProfiniteInt.continuous_residue (p.val.val ^ K)).comp
      (continuous_id.add continuous_const)
  have hs : {z | cappedCorrection J D K (translate h z) ≠ 0} = R ⁻¹' {v | F v ≠ 0} := by
    ext z
    change cappedCorrection J D K (translate h z) ≠ 0 ↔ F (R z) ≠ 0
    rw [hF (translate h z)]
  rw [hs]
  exact (isClopen_discrete _).preimage hr

private def positiveCutoff (N : ℕ) : Positive := ⟨max N 1, by omega⟩

private theorem positiveCutoff_eq {N : ℕ} (hN : 0 < N) : positiveCutoff N = ⟨N, hN⟩ :=
  Subtype.ext (max_eq_left hN)

open private probability_map_comp from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

private theorem prefix_residues :
    Tendsto (fun N => (ShiftSpec.uniformPrefix (positiveCutoff N)).map (fun n : ℕ => (n : ProfiniteInt)))
      atTop (𝓝 (⟨residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt)) := by
  have hc : Tendsto (fun N => (positiveCutoff N).val) atTop atTop :=
    tendsto_atTop.mpr fun a => (eventually_ge_atTop a).mono fun n hn =>
      hn.trans (le_max_left n 1)
  have hp := ResidueSampling.residuePosition positiveCutoff hc
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hp continuous_fst
  have he : ResidueSamplingSpec.residuePositionLaw.map Prod.fst =
      (⟨residueHaar, inferInstance⟩ : ProbabilityMeasure ProfiniteInt) := by
    apply Subtype.ext
    change ((ResidueSamplingSpec.residuePositionLaw.map Prod.fst) : Measure ProfiniteInt) =
      residueHaar
    rw [ProbabilityMeasure.toMeasure_map]
    change (residueHaar.prod ResidueSamplingSpec.positionMeasure).map Prod.fst = residueHaar
    letI : IsProbabilityMeasure ResidueSamplingSpec.positionMeasure :=
      ⟨by simp [ResidueSamplingSpec.positionMeasure]⟩
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [he] at hm
  simpa only [ResidueSamplingSpec.residuePositionEmpirical,
    probability_map_comp _ (measurable_of_countable _) measurable_fst, Function.comp_def] using hm

private theorem capped_live_tendsto (J : PrimePowerTable) (D K : ℕ) (h : ℤ) :
    Tendsto (fun N : ℕ => (prefixMeasure (positiveCutoff N)).real
      {n | cappedCorrection J D K (translate h (n : ProfiniteInt)) ≠ 0}) atTop
      (𝓝 (residueHaar.real {z | cappedCorrection J D K (translate h z) ≠ 0})) := by
  let E := {z | cappedCorrection J D K (translate h z) ≠ 0}
  have he : IsClopen E := capped_live_clopen J D K h
  have ht := NNReal.continuous_coe.continuousAt.tendsto.comp
    (ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto prefix_residues he)
  have hmm (N : ℕ) :
      (((ShiftSpec.uniformPrefix (positiveCutoff N)).map (fun n : ℕ => (n : ProfiniteInt))) :
        Measure ProfiniteInt).real E = (prefixMeasure (positiveCutoff N)).real
          {n | cappedCorrection J D K (translate h (n : ProfiniteInt)) ≠ 0} := by
    rw [ProbabilityMeasure.toMeasure_map,
      map_measureReal_apply (measurable_of_countable _) he.1.measurableSet]
    rfl
  change Tendsto _ atTop (𝓝 (residueHaar.real E))
  simp only [Function.comp_def, ← ProbabilityMeasure.measureReal_eq_coe_coeFn, hmm] at ht
  exact ht

private theorem live_mass_dist {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (f g : X → ℂ) :
    dist (μ.real {x | f x ≠ 0}) (μ.real {x | g x ≠ 0}) ≤
      μ.real {x | observation (f x) ≠ observation (g x)} := by
  rw [Real.dist_eq, abs_sub_le_iff]
  let S := {x | f x ≠ 0}
  let T := {x | g x ≠ 0}
  let E := {x | observation (f x) ≠ observation (g x)}
  change μ.real S - μ.real T ≤ μ.real E ∧ μ.real T - μ.real S ≤ μ.real E
  have hs : S ⊆ T ∪ E := fun x hx => by
    by_cases hg : g x ≠ 0
    · exact Or.inl hg
    · exact Or.inr fun he => hx ((congrArg Prod.fst he).trans (not_ne_iff.mp hg))
  have ht : T ⊆ S ∪ E := fun x hx => by
    by_cases hf : f x ≠ 0
    · exact Or.inl hf
    · exact Or.inr fun he => hx ((congrArg Prod.fst he).symm.trans (not_ne_iff.mp hf))
  constructor
  · linarith [(measureReal_mono hs).trans (measureReal_union_le (μ := μ) T E)]
  · linarith [(measureReal_mono ht).trans (measureReal_union_le (μ := μ) S E)]

theorem liveDensity : liveDensityStatement := by
  intro B J hJ hB
  obtain ⟨hp, hm⟩ := haar_live B J hJ hB
  refine ⟨hp, fun h => ⟨hm h, ?_⟩⟩
  let A (N : ℕ) := (prefixMeasure (positiveCutoff N)).real {n | shiftedCorrection J h n ≠ 0}
  suffices ht : Tendsto A atTop (𝓝 (correctionDensity J)) by
    apply ht.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hpN : 0 < N := hN
    simp only [dif_pos hpN, A, positiveCutoff_eq hpN]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / 3
  have hη : 0 < η := by positivity
  obtain ⟨D, hD⟩ := jointApproximation B J hJ hB {h} hη
  obtain ⟨K, hK⟩ := hD D le_rfl
  obtain ⟨hemp, hhaar⟩ := hK K le_rfl
  let C (N : ℕ) := (prefixMeasure (positiveCutoff N)).real
    {n | cappedCorrection J D K (translate h (n : ProfiniteInt)) ≠ 0}
  let L := residueHaar.real {z | cappedCorrection J D K (translate h z) ≠ 0}
  have hmid : ∀ᶠ N in atTop, dist (C N) L < η :=
    Metric.tendsto_nhds.mp (capped_live_tendsto J D K h) η hη
  filter_upwards [hemp, hmid, eventually_ge_atTop (1 : ℕ)] with N hE hC hN
  have hpN : 0 < N := hN
  have h₁ : dist (A N) (C N) < η := by
    change dist ((prefixMeasure (positiveCutoff N)).real _) ((prefixMeasure (positiveCutoff N)).real _) < η
    refine (live_mass_dist _ _ _).trans_lt ?_
    rw [positiveCutoff_eq hpN]
    simpa only [Finset.mem_singleton, exists_eq_left] using hE hpN
  have h₃ : dist L (correctionDensity J) < η := by
    rw [← hm h, dist_comm]
    refine (live_mass_dist _ _ _).trans_lt ?_
    simpa only [Finset.mem_singleton, exists_eq_left] using hhaar
  have hd := (dist_triangle (A N) (C N) (correctionDensity J)).trans
    (add_le_add_right (dist_triangle (C N) L (correctionDensity J)) (dist (A N) (C N)))
  dsimp [η] at h₁ h₃ hC
  linarith

end
end ComplexShiftLimits.CorrectionLimit
