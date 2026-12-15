import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingSame
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingAveragedWeights
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowError
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace OrdinaryV89.CodingSame

open CodingModelSpec CodingCodeSpec CodingObservableSpec CodingTableSpec
open CodingTestsSpec CodingFamiliesSpec CodingAveragedWeightsSpec CodingRowErrorSpec
open CodingSameSpec hiding longLaw

noncomputable section

abbrev longLaw : longLawType := @CodingSameSpec.longLaw

open private uniform_map from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRaw
open private translatedResidueLaw integral_comp_eq integrable_blockWeightedError
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowError
open private extendCoords measurable_extendCoords from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBounds
open private primeTerm primeTerm_eq measurableSet_primeDivides from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingRowLaws

variable {Ω : Type*} [MeasurableSpace Ω] {P : PrefixModel Ω} {N : ℕ+}
variable {κ : ℝ} {n : ℕ}

theorem prefixMean : prefixMeanStatement := by
  intro Ω _ P t
  have hI : IntervalIntegrable (fun x : ℝ => x) volume 0 t.val :=
    continuous_id.intervalIntegrable _ _
  have hi : Integrable (fun x : ℝ => x) (uniformPrefix t) := by
    unfold uniformPrefix ProbabilityTheory.cond
    apply Integrable.smul_measure
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le t.property.le).mp hI
    · rw [Real.volume_Ioc, sub_zero]
      exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr t.property).ne'
  have hp : MeasurePreserving P.u (P.M t) (uniformPrefix t) :=
    ⟨P.measurable_u, uniform_map P t⟩
  refine ⟨(hp.integrable_comp hi.aestronglyMeasurable).mpr hi, ?_⟩
  change (∫ y, (fun x : ℝ => x) (P.u y) ∂P.M t) = _
  rw [integral_comp_eq hp hi]
  unfold uniformPrefix ProbabilityTheory.cond
  rw [integral_smul_measure, Real.volume_Ioc, sub_zero, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal t.property.le, ← intervalIntegral.integral_of_le t.property.le,
    integral_id]
  rw [smul_eq_mul]
  field_simp [t.property.ne']
  ring

private def tableCutoff (a : Table κ n) (T : Cutoff) : Cutoff :=
  ⟨(scale a : ℝ) * T.val, mul_pos (Nat.cast_pos.mpr (by unfold scale; positivity)) T.property⟩

private theorem longLaw_eq (P : PrefixData Ω) (T : Cutoff) :
    longLaw (κ := κ) (n := n) P T = ∑ a : Table κ n,
      ENNReal.ofReal (tableMass a) • (P.M (tableCutoff a T)).map (fun y => (a, y)) := by
  unfold longLaw CodingSameSpec.longLaw jointLaw
  apply sum_congr rfl
  intro a _
  simp only [dite_eq_left (show 0 < (scale a : ℝ) * T.val from (tableCutoff a T).property)]
  rfl

private theorem slice_restrict (P : PrefixData Ω) (T : Cutoff) (a : Table κ n) :
    (longLaw P T).restrict ({a} ×ˢ (Set.univ : Set Ω)) =
      ENNReal.ofReal (tableMass a) • (P.M (tableCutoff a T)).map (fun y => (a, y)) := by
  classical
  rw [longLaw_eq]
  let S := ({a} ×ˢ (Set.univ : Set Ω))
  have hS : MeasurableSet S := (show MeasurableSet ({a} : Set (Table κ n)) from trivial).prod
    MeasurableSet.univ
  change (∑ b : Table κ n, ENNReal.ofReal (tableMass b) •
    (P.M (tableCutoff b T)).map (fun y => (b, y))).restrict S = _
  simp only [← Measure.restrictₗ_apply, map_sum]
  simp only [Measure.restrictₗ_apply]
  have hpair (b : Table κ n) : Measurable (fun y : Ω => (b, y)) := measurable_const.prodMk measurable_id
  rw [sum_eq_single a]
  · rw [Measure.restrict_smul, Measure.restrict_map (hpair _) hS]
    simp [S]
  · intro b _ hb
    rw [Measure.restrict_smul, Measure.restrict_map (hpair _) hS]
    have he : (fun y : Ω => (b, y)) ⁻¹' S = ∅ := by ext y; simp [S, hb]
    simp [he]
  · simp

private theorem tableMass_pos (a : Table κ n) : 0 < tableMass a := by
  unfold tableMass exponentMass subsetMass
  apply mul_pos <;> apply Finset.prod_pos
  · intro j _
    exact inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr ⟨_, (a.1 j).property⟩))
  · intro j _
    exact inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr ⟨_, (a.2 j).property⟩))

theorem conditionalMean : conditionalMeanStatement := by
  intro Ω _ κ n P T
  have hm (a : Table κ n) : Measurable (fun y : Ω => (a, y)) :=
    measurable_const.prodMk measurable_id
  have hf : Measurable (fun x : Table κ n × Ω => P.u x.2) := P.measurable_u.comp measurable_snd
  refine ⟨?_, fun a => ?_⟩
  · change Integrable _ (longLaw P T)
    rw [longLaw_eq]
    apply integrable_finsetSum_measure.mpr
    intro a _
    apply Integrable.smul_measure
    · exact (integrable_map_measure hf.aestronglyMeasurable (hm a).aemeasurable).mpr
        (prefixMean P (tableCutoff a T)).1
    · exact ENNReal.ofReal_ne_top
  · change (∫ x in {a} ×ˢ (Set.univ : Set Ω), P.u x.2 ∂longLaw P T) = _
    rw [slice_restrict, integral_smul_measure, ENNReal.toReal_ofReal (tableMass_pos a).le,
      integral_map (hm a).aemeasurable hf.aestronglyMeasurable]
    exact congrArg (tableMass a * ·) (prefixMean P (tableCutoff a T)).2

theorem dependent : dependentStatement := by
  classical
  intro Ω _ κ n P T hvar hind
  let μ := longLaw (κ := κ) (n := n) P T
  let m := ∫ x, P.u x.2 ∂μ
  have hmean (a : Table κ n) : (scale a : ℝ) * T.val / 2 = m := by
    let f := ({a} : Set (Table κ n)).indicator (fun _ => (1 : ℝ))
    have hf : Measurable f := measurable_const.indicator (by trivial)
    let S := ({a} ×ˢ (Set.univ : Set Ω))
    have hS : MeasurableSet S :=
      (show MeasurableSet ({a} : Set (Table κ n)) from trivial).prod MeasurableSet.univ
    have hi := (hind.comp hf P.measurable_u).integral_fun_mul_eq_mul_integral
      (hf.comp measurable_fst).aestronglyMeasurable
      (P.measurable_u.comp measurable_snd).aestronglyMeasurable
    have hleft : (fun x : Table κ n × Ω => f x.1 * P.u x.2) =
        S.indicator (fun x => P.u x.2) := by
      ext x
      by_cases h : x.1 = a <;> simp [f, S, h]
    have hright : (fun x : Table κ n × Ω => f x.1) = S.indicator (fun _ => 1) := by
      ext x
      by_cases h : x.1 = a <;> simp [f, S, h]
    change (∫ x, f x.1 * P.u x.2 ∂μ) = (∫ x, f x.1 ∂μ) * m at hi
    rw [hleft, hright, integral_indicator hS, integral_indicator hS,
      (conditionalMean P T).2 a, integral_const, smul_eq_mul, mul_one] at hi
    have hmass : μ S = ENNReal.ofReal (tableMass a) := by
      rw [← Measure.restrict_apply_univ, slice_restrict, Measure.smul_apply]
      have hpair : Measurable (fun y : Ω => (a, y)) := measurable_const.prodMk measurable_id
      rw [Measure.map_apply hpair MeasurableSet.univ]
      simp [(P.probability (tableCutoff a T)).measure_univ]
    rw [Measure.real, Measure.restrict_apply_univ, hmass, ENNReal.toReal_ofReal (tableMass_pos a).le] at hi
    exact mul_left_cancel₀ (tableMass_pos a).ne' hi
  obtain ⟨a, b, hab⟩ := hvar
  apply hab
  have h := (hmean a).trans (hmean b).symm
  have ht : T.val ≠ 0 := T.property.ne'
  exact_mod_cast (show (scale a : ℝ) = (scale b : ℝ) by
    apply mul_right_cancel₀ ht
    linarith)

private theorem weight_congr (F : Finset Nat.Primes) {z z' : ProfiniteInt}
    (h : ∀ q ∈ F, ProfiniteInt.Divides q.val z ↔ ProfiniteInt.Divides q.val z') :
    weight F z = weight F z' := by
  classical
  unfold weight
  congr 1
  apply sum_congr rfl
  intro q hq
  simp only [h q hq]

private theorem extra_congr (B : ℕ) (a : Table κ n) (w : ExtraWeight κ) {z z' : ProfiniteInt}
    (h : ∀ q ∈ w.support B a, ProfiniteInt.Divides q.val z ↔ ProfiniteInt.Divides q.val z') :
    w.eval B a z = w.eval B a z' := by
  cases w with
  | single f => exact weight_congr _ h
  | adjacent i j hij =>
      exact congrArg₂ (· * ·)
        (weight_congr _ fun q hq => h q (mem_union_left _ hq))
        (weight_congr _ fun q hq => h q (mem_union_right _ hq))

private theorem weight_measurable (F : Finset Nat.Primes) : Measurable (weight F) := by
  classical
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro q _
  exact measurable_const.ite (measurableSet_primeDivides q) measurable_const

private theorem weight_nonneg_bound (F : Finset Nat.Primes) (z : ProfiniteInt) :
    0 ≤ weight F z ∧ weight F z ≤ (F.card : ℝ)⁻¹ * ∑ q ∈ F, (q.val : ℝ) := by
  classical
  unfold weight
  constructor
  · apply mul_nonneg (by positivity)
    exact sum_nonneg fun q _ => by split_ifs <;> positivity
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sum_le_sum fun q _ => by split_ifs <;> simp

private theorem extra_regular (B : ℕ) (a : Table κ n) (w : ExtraWeight κ) :
    Measurable (w.eval B a) ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ z, 0 ≤ w.eval B a z ∧ w.eval B a z ≤ c := by
  cases w with
  | single f =>
      exact ⟨weight_measurable _, _, by positivity, weight_nonneg_bound _⟩
  | adjacent i j _ =>
      refine ⟨(weight_measurable _).mul (weight_measurable _),
        ((D a i).card : ℝ)⁻¹ * (∑ q ∈ D a i, (q.val : ℝ)) *
          (((A a j).card : ℝ)⁻¹ * ∑ q ∈ A a j, (q.val : ℝ)), by positivity, fun z => ?_⟩
      have hi := weight_nonneg_bound (D a i) z
      have hj := weight_nonneg_bound (A a j) z
      exact ⟨mul_nonneg hi.1 hj.1, mul_le_mul hi.2 hj.2 hj.1 (hi.1.trans hi.2)⟩

private theorem integrable_extra (B : ℕ) (a : Table κ n) (w : ExtraWeight κ) :
    Integrable (w.eval B a) ProfiniteInt.haar := by
  let := ProfiniteInt.haar_probability
  obtain ⟨hm, c, hc, hb⟩ := extra_regular B a w
  exact (integrable_const c).mono_nonneg hm.aestronglyMeasurable
    (ae_of_all _ fun z => (hb z).1) (ae_of_all _ fun z => (hb z).2)


private theorem blockWeight_congr (L : Block P N) {z z' : ProfiniteInt}
    (h : ∀ q ∈ L.primes, z q = z' q) : blockWeight L z = blockWeight L z' := by
  classical
  unfold blockWeight CodingWeightSpec.weight
  apply sum_congr rfl
  intro a ha
  have hr : ProfiniteInt.localResidues a.val z = ProfiniteInt.localResidues a.val z' := by
    funext q
    have hq := L.uses_primes a ha (ProfiniteInt.primeIndex q)
      (Nat.dvd_of_mem_primeFactors q.property)
    change LocalUniformity.Compatible.residue _ _ (z (ProfiniteInt.primeIndex q)) =
      LocalUniformity.Compatible.residue _ _ (z' (ProfiniteInt.primeIndex q))
    rw [h _ hq]
  have hd : ProfiniteInt.Divides a.val z ↔ ProfiniteInt.Divides a.val z' := by
    unfold ProfiniteInt.Divides ProfiniteInt.residue
    change (ProfiniteInt.crt a.val).symm (ProfiniteInt.localResidues a.val z) = 0 ↔
      (ProfiniteInt.crt a.val).symm (ProfiniteInt.localResidues a.val z') = 0
    rw [hr]
  by_cases hz : ProfiniteInt.Divides a.val z
  · rw [ite_eq_left hz, ite_eq_left (hd.mp hz)]
    congr 1
    apply L.w₀.dependsOn
    intro q hq
    have he := (congrFun (CodingWeight.mul_quotient a z hz) q).trans
      ((h q hq).trans (congrFun (CodingWeight.mul_quotient a z' (hd.mp hz)) q).symm)
    have hc : ((a.val : ℕ) : PrimeIntegers q) ≠ 0 := Nat.cast_ne_zero.mpr a.ne_zero
    exact congrArg (LocalUniformity.Compatible.valuation q.val) (mul_left_cancel₀ hc he)
  · rw [ite_eq_right hz, ite_eq_right (hd.not.mp hz)]

private theorem extra_coord_congr (B : ℕ) (a : Table κ n) (w : ExtraWeight κ)
    {z z' : ProfiniteInt} (h : ∀ q ∈ w.support B a, z q = z' q) :
    w.eval B a z = w.eval B a z' := by
  classical
  apply extra_congr
  intro q hq
  have he : primeTerm q z = primeTerm q z' := by unfold primeTerm; rw [h q hq]
  rw [primeTerm_eq, primeTerm_eq] at he
  have hp : (q.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.property.ne_zero
  by_cases h₁ : ProfiniteInt.Divides q.val z <;> by_cases h₂ : ProfiniteInt.Divides q.val z' <;>
    simp_all

private theorem averaged_regular (B : ℕ) (w : ExtraWeight κ) :
    Measurable (fun z => tableAverage (fun a : Table κ n => w.eval B a z)) ∧
      ∃ c : ℝ, 0 ≤ c ∧ ∀ z,
        0 ≤ tableAverage (fun a : Table κ n => w.eval B a z) ∧
        tableAverage (fun a : Table κ n => w.eval B a z) ≤ c := by
  classical
  choose c hc hb using fun a : Table κ n => (extra_regular B a w).2
  refine ⟨Finset.measurable_sum _ (fun a _ => (extra_regular B a w).1.const_mul _),
    tableAverage c, ?_, fun z => ⟨?_, ?_⟩⟩
  · exact sum_nonneg fun a _ => mul_nonneg (CodingTable.tableMassNonnegative κ n a) (hc a)
  · exact sum_nonneg fun a _ => mul_nonneg (CodingTable.tableMassNonnegative κ n a) (hb a z).1
  · exact sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (hb a z).2 (CodingTable.tableMassNonnegative κ n a)

private theorem block_and_extra_independent (L : Block P N) (B : ℕ) (w : ExtraWeight κ)
    (hsep : ∀ a : Table κ n, Disjoint L.primes (w.support B a)) :
    IndepFun (blockWeight L)
      (fun z => (tableAverage (fun a : Table κ n => w.eval B a z)) ^ 2)
      ProfiniteInt.haar := by
  classical
  let S := L.primes
  let R := Finset.univ.biUnion fun a : Table κ n => w.support B a
  have hd : Disjoint S R := by
    apply Finset.disjoint_left.mpr
    intro q hq hr
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hr
    exact Finset.disjoint_left.mp (hsep a) hq ha
  have hf : Measurable (blockWeight L) := CodingWeight.measurable_weight L.law L.w₀
  have hg := (averaged_regular (n := n) B w).1.pow_const 2
  have hi := iIndepFun.indepFun_finset S R hd
    ApResidueLaws.coordinateLaws.1 (fun p => measurable_pi_apply p)
  have h := hi.comp (hf.comp (measurable_extendCoords S))
    (hg.comp (measurable_extendCoords R))
  convert h using 1
  · funext z
    apply blockWeight_congr
    intro q hq
    simp [extendCoords, S, hq]
  · funext z
    congr 1
    unfold tableAverage
    apply sum_congr rfl
    intro a _
    congr 1
    apply extra_coord_congr
    intro q hq
    have hq' : q ∈ R := mem_biUnion.mpr ⟨a, mem_univ _, hq⟩
    simp [extendCoords, hq']

private theorem extra_support_large (B : ℕ) (a : Table κ n) (w : ExtraWeight κ)
    (h : ∀ (f : Family κ) q, q ∈ primes B a f → (2 * n)^3 < q.val) :
    ∀ q ∈ w.support B a, (2 * n)^3 < q.val := by
  cases w with
  | single f => exact h f
  | adjacent i j _ =>
      intro q hq
      rcases mem_union.mp hq with hi | hj
      · by_cases hz : i.val = 0
        · exact h (.inl i) q (by simpa [primes, D, hz] using hi)
        · exact h (.inr (.inl ⟨i, hz⟩)) q hi
      · exact h (.inl j) q hj

private theorem averaged_secondMoment (B : ℕ) (w : ExtraWeight κ) (C : ℝ)
    (hF : ∀ f : Family κ,
      (∫ z, averagedWeight (N := n) B f z ^ 2 ∂ProfiniteInt.haar) ≤ C)
    (hP : ∀ (i j : Fin (height κ)), i.val + 1 = j.val →
      (∫ z, averagedProduct (N := n) i j z ^ 2 ∂ProfiniteInt.haar) ≤ C) :
    (∫ z, (tableAverage (fun a : Table κ n => w.eval B a z)) ^ 2 ∂ProfiniteInt.haar) ≤ C := by
  cases w with
  | single f => exact hF f
  | adjacent i j h => exact hP i j h

theorem separatedMoment : separatedMomentStatement := by
  intro κ hκ hκ' B hB E hE
  obtain ⟨C, hC, hMom⟩ := CodingAveragedWeights.secondMoment κ hκ hκ' B hB E hE
  refine ⟨C, hC, ?_⟩
  filter_upwards [hMom, CodingFamilies.separation κ hκ hκ' B hB] with n hm hs
  intro Ω _ P N hN L w
  have hd (a : Table κ n) : Disjoint L.primes (w.support B a) := by
    apply Finset.disjoint_left.mpr
    intro q hq hqw
    have hl := extra_support_large B a w (hs a).2 q hqw
    have hu := L.primes_le q hq
    have hle : n ≤ (2 * n)^3 := by
      calc
        n ≤ 2 * n := by omega
        _ ≤ (2 * n)^3 := Nat.le_self_pow (by decide) _
    omega
  have hi := block_and_extra_independent L B w hd
  rw [hi.integral_fun_mul_eq_mul_integral
    (CodingWeight.measurable_weight L.law L.w₀).aestronglyMeasurable
    ((averaged_regular (n := n) B w).1.pow_const 2).aestronglyMeasurable]
  have hU := CodingBounds.integral_weight L.law L.w₀
  have hU' : (∫ z, blockWeight L z ∂ProfiniteInt.haar) ≤ 1 := hU.1.trans_le hU.2
  exact (mul_le_of_le_one_left (integral_nonneg fun z => sq_nonneg _) hU').trans
    (averaged_secondMoment B w C (fun f => (hm.1 f).2) (fun i j h => (hm.2 i j h).2))

private theorem integral_cauchy {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ) :
    (∫ x, f x * g x ∂μ) ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hfp := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hf2
  have hgp := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr hg2
  rw [← ENNReal.ofReal_ofNat] at hfp hgp
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  simpa only [Real.rpow_two, one_div] using
    (integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all _ hfn) (ae_of_all _ hgn) hfp hgp)

private theorem block_cauchy (L : Block P N) (O : Observable P)
    (W : ProfiniteInt → ℝ) (hW : Measurable W) (c C : ℝ)
    (hb : ∀ z, 0 ≤ W z ∧ W z ≤ c)
    (hC : 0 ≤ C)
    (hMoment : (∫ z, blockWeight L z * W z ^ 2 ∂ProfiniteInt.haar) ≤ C) :
    (∫ y, blockWeightedError L O W y ∂P.M L.T) ≤
      Real.sqrt (2 * C) * Real.sqrt (absoluteError L O) := by
  let μ := P.M L.T
  let := P.probability L.T
  let := ProfiniteInt.haar_probability
  let z (l : Fin N.val) (y : Ω) := P.z y + (l.val : ProfiniteInt)
  let U (l) (y) := blockWeight L (z l y)
  let e (l) (y) := |word O N.val y l - L.B y l|
  have hU (l) : Measurable (U l) :=
    (CodingWeight.measurable_weight L.law L.w₀).comp (translatedResidueLaw L.T l.val).measurable
  have hW' (l) : Measurable (W ∘ z l) :=
    hW.comp (translatedResidueLaw L.T l.val).measurable
  have he (l) : AEMeasurable (e l) μ := by
    have hV := ((measurable_pi_apply l).comp_aemeasurable
      (CodingObservable.word_properties O N.val).1.aemeasurable).mono_ac
        (CodingModel.prefix_absolutelyContinuous P.toPrefixData L.T)
    have hB := (measurable_pi_apply l).comp_aemeasurable
        (CodingCode.word_nullMeasurable L).aemeasurable
    exact continuous_abs.measurable.comp_aemeasurable (hV.sub hB)
  have he_bound (l) (y) : e l y ≤ 2 :=
    (abs_sub _ _).trans (by
      linarith [(CodingObservable.word_properties O N.val).2.2 y l, L.bounded_B y l])
  have hu (l) (y) : 0 ≤ U l y := CodingCode.weight_nonneg L _
  have hI₁ : Integrable (fun z => blockWeight L z * W z ^ 2) ProfiniteInt.haar := by
    apply (integrable_const (L.M * c ^ 2)).mono_nonneg
    · exact ((CodingWeight.measurable_weight L.law L.w₀).mul (hW.pow_const 2)).aestronglyMeasurable
    · exact ae_of_all _ fun z => mul_nonneg (CodingCode.weight_nonneg L _) (sq_nonneg _)
    · exact ae_of_all _ fun z =>
        mul_le_mul (L.weight_le _) (by nlinarith [(hb z).1, (hb z).2])
          (sq_nonneg _) (zero_le_one.trans L.M_ge_one)
  have hc : 0 ≤ c := (hb 0).1.trans (hb 0).2
  have hI₂ (l) : Integrable (fun y => U l y * e l y) μ := by
    apply (integrable_const (L.M * 2)).mono_nonneg
    · exact ((hU l).aemeasurable.mul (he l)).aestronglyMeasurable
    · exact ae_of_all _ fun y => mul_nonneg (hu l y) (abs_nonneg _)
    · exact ae_of_all _ fun y => mul_le_mul (L.weight_le _) (he_bound l y)
        (abs_nonneg _) (zero_le_one.trans L.M_ge_one)
  have hI₃ (l) : Integrable (fun y => U l y * W (z l y) * e l y) μ := by
    apply ((hI₂ l).const_mul c).mono_nonneg
    · exact (((hU l).aemeasurable.mul (hW' l).aemeasurable).mul (he l)).aestronglyMeasurable
    · exact ae_of_all _ fun y => mul_nonneg (mul_nonneg (hu l y) (hb _).1) (abs_nonneg _)
    · exact ae_of_all _ fun y => by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_left (hb _).2 (mul_nonneg (hu l y) (abs_nonneg _)) |>.trans_eq (mul_comm _ _)
  let b (l : Fin N.val) := ∫ y, U l y * e l y ∂μ
  have hb' (l) : 0 ≤ b l := integral_nonneg fun y => mul_nonneg (hu l y) (abs_nonneg _)
  have hcs (l : Fin N.val) :
      (∫ y, U l y * W (z l y) * e l y ∂μ) ≤ Real.sqrt C * Real.sqrt (2 * b l) := by
    let f (y : Ω) := Real.sqrt (U l y) * W (z l y)
    let g (y : Ω) := Real.sqrt (U l y) * e l y
    have hf : Measurable f := (Real.continuous_sqrt.measurable.comp (hU l)).mul (hW' l)
    have hg : AEMeasurable g μ :=
      (Real.continuous_sqrt.measurable.comp (hU l)).aemeasurable.mul (he l)
    have hfs (y) : f y ^ 2 = U l y * W (z l y) ^ 2 := by
      dsimp only [f]
      rw [mul_pow, Real.sq_sqrt (hu l y)]
    have hgs (y) : g y ^ 2 = U l y * e l y ^ 2 := by
      dsimp only [g]
      rw [mul_pow, Real.sq_sqrt (hu l y)]
    have hgi (y) : g y ^ 2 ≤ 2 * (U l y * e l y) := by
      rw [hgs]
      have h := mul_le_mul_of_nonneg_right (he_bound l y) (show 0 ≤ e l y from abs_nonneg _)
      calc
        _ ≤ U l y * (2 * e l y) :=
          mul_le_mul_of_nonneg_left (by simpa only [pow_two] using h) (hu l y)
        _ = _ := by ring
    have hfI : Integrable (fun y => f y ^ 2) μ := by
      simp_rw [hfs]
      exact ((translatedResidueLaw L.T l.val).integrable_comp hI₁.aestronglyMeasurable).mpr hI₁
    have hgI : Integrable (fun y => g y ^ 2) μ :=
      ((hI₂ l).const_mul 2).mono_nonneg (hg.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun y => sq_nonneg _) (ae_of_all _ hgi)
    have hfg (y) : f y * g y = U l y * W (z l y) * e l y := by
      calc
        _ = Real.sqrt (U l y) ^ 2 * W (z l y) * e l y := by dsimp [f, g]; ring
        _ = _ := by rw [Real.sq_sqrt (hu l y)]
    have hfm : (∫ y, f y ^ 2 ∂μ) ≤ C := by
      simp_rw [hfs]
      exact (integral_comp_eq (translatedResidueLaw L.T l.val) hI₁).trans_le hMoment
    have hgm : (∫ y, g y ^ 2 ∂μ) ≤ 2 * b l := by
      rw [← integral_const_mul]
      exact integral_mono hgI ((hI₂ l).const_mul 2) hgi
    have h := integral_cauchy hf.aemeasurable hg
      (fun y => mul_nonneg (Real.sqrt_nonneg _) (hb _).1)
      (fun y => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hfI hgI
    simp_rw [hfg] at h
    exact h.trans (mul_le_mul (Real.sqrt_le_sqrt hfm) (Real.sqrt_le_sqrt hgm)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have heq : absoluteError L O = (∑ l, b l) / (N.val : ℝ) := by
    unfold absoluteError error PrefixData.expectation
    simp only [pow_one]
    rw [integral_div, integral_finsetSum _ (fun l _ => hI₂ l)]
  unfold blockWeightedError
  rw [integral_div, integral_finsetSum _ (fun l _ => hI₃ l), heq]
  have hN : (0 : ℝ) < N.val := Nat.cast_pos.mpr N.property
  have hsum : 0 ≤ ∑ l, b l := sum_nonneg fun l _ => hb' l
  calc
    _ ≤ (∑ l : Fin N.val, Real.sqrt C * Real.sqrt (2 * b l)) / (N.val : ℝ) :=
      div_le_div_of_nonneg_right (sum_le_sum fun l _ => hcs l) hN.le
    _ ≤ (Real.sqrt ((N.val : ℝ) * C) * Real.sqrt (2 * ∑ l, b l)) / (N.val : ℝ) := by
      apply div_le_div_of_nonneg_right _ hN.le
      simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] using
        (Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin N.val))
          (fun _ => hC) (fun l => mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hb' l)))
    _ = _ := by
      simp only [Real.sqrt_mul hN.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_div hsum]
      have hs : Real.sqrt (N.val : ℝ) ≠ 0 := (Real.sqrt_pos.2 hN).ne'
      have hsq := Real.sq_sqrt hN.le
      field_simp
      linear_combination (Real.sqrt C * Real.sqrt (∑ l, b l)) * hsq

private theorem table_block_interchange (L : Block P N) (O : Observable P)
    (B : ℕ) (w : ExtraWeight κ) :
    tableAverage (fun a : Table κ n => ∫ y, blockWeightedError L O (w.eval B a) y ∂P.M L.T) =
      ∫ y, blockWeightedError L O
        (fun z => tableAverage (fun a : Table κ n => w.eval B a z)) y ∂P.M L.T := by
  unfold tableAverage
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _]
  · apply integral_congr_ae
    exact ae_of_all _ fun y => by
      unfold blockWeightedError
      simp_rw [← mul_div_assoc]
      rw [← sum_div]
      simp only [Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      apply sum_congr rfl
      intro l _
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro a _
      ring
  · intro a _
    apply Integrable.const_mul
    exact integrable_blockWeightedError L O _ (fun z => by
      obtain ⟨_, c, hc, hb⟩ := extra_regular B a w
      exact (hb z).1) (integrable_extra B a w)

theorem sameSample : sameSampleStatement := by
  intro κ hκ hκ' B hB E hE C₁ hC₁
  obtain ⟨C, hC, hMoment⟩ := separatedMoment κ hκ hκ' B hB E hE
  refine ⟨C₁ ^ 2 * Real.sqrt (2 * C), mul_pos (by positivity) (Real.sqrt_pos.2 (by positivity)), ?_⟩
  filter_upwards [hMoment] with n hm
  intro Ω _ P N hN L O w ι _ mass step p hp hmass htotal hband hsmall hcop
  let W (z : ProfiniteInt) := tableAverage (fun a : Table κ n => w.eval B a z)
  let down (a : Table κ n) := ∫ y, blockWeightedError L O (w.eval B a) y ∂P.M L.T
  have hrow (a : Table κ n) (x : ι a) :=
    (CodingRowError.weightedError L (p a) (step a x) O C₁ (w.support B a) (w.eval B a)
      (by rw [hp]; exact (hband a x).1)
      (by rw [hp]; exact (hband a x).2)
      (hsmall a x) (hcop a x)
      (fun z => by obtain ⟨_, c, hc, hb⟩ := extra_regular B a w; exact (hb z).1)
      (integrable_extra B a w) (fun z z' => extra_congr B a w (z := z) (z' := z')))
  have hdesc :
      tableAverage (fun a => ∑ x, mass a x *
        (∫ y, rowWeightedError L (p a) (step a x) O (w.eval B a) y ∂
          P.M (scaleCutoff (p a) L.T))) ≤ C₁ ^ 2 * tableAverage down := by
    unfold tableAverage
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro a _
    rw [← mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (CodingTable.tableMassNonnegative κ n a)
    calc
      _ ≤ ∑ x, mass a x * (C₁ ^ 2 * down a) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          ((hrow a x).1.trans (hrow a x).2) (hmass a x)
      _ = _ := by rw [← Finset.sum_mul, htotal, one_mul]
  obtain ⟨hW, c, hc, hb⟩ := averaged_regular (n := n) B w
  refine hdesc.trans ?_
  change C₁ ^ 2 * tableAverage (fun a => ∫ y, blockWeightedError L O (w.eval B a) y ∂P.M L.T) ≤ _
  rw [table_block_interchange, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (block_cauchy L O W hW c C hb hC.le (hm N hN L w)) (sq_nonneg C₁)

private theorem scale_pos (a : Table κ n) : 0 < scale a := by
  unfold scale
  positivity

private theorem positiveNat_val {s : ℕ} (hs : 0 < s) : (positiveNat s).val = s :=
  max_eq_right (Nat.one_le_iff_ne_zero.mpr hs.ne')

theorem allowedRows : allowedRowsStatement := by
  intro κ hκ hκ' B hB E hE
  obtain ⟨C₁, hC₁, hBand⟩ := CodingFamilies.steps κ hκ hκ' B hB E hE
  have hC₁r : (1 : ℝ) ≤ C₁ := by exact_mod_cast (show 1 ≤ C₁ from hC₁)
  obtain ⟨C, hC, hSame⟩ := sameSample κ hκ hκ' B hB E hE C₁ hC₁r
  refine ⟨C, hC, ?_⟩
  filter_upwards [hSame, hBand, CodingFamilies.nonempty κ hκ hκ' B hB] with n hs hb hn
  intro Ω _ P N hN L O w r hsmall hcop
  have hstep (a : Table κ n) (x : r.Draw B a) :
      scale a ≤ r.step B a x ∧ r.step B a x ≤ C₁ * scale a := by
    cases r with
    | level j => exact (hb a).1 j x
    | test t d hd => exact (hb a).2 t d hd x.val x.property
  have hpos (a : Table κ n) (x : r.Draw B a) : 0 < r.step B a x :=
    (scale_pos a).trans_le (hstep a x).1
  have hmass (a : Table κ n) (x : r.Draw B a) : 0 ≤ r.mass B a x := by
    cases r with
    | level j => exact CodingTable.levelMassNonnegative κ n a j x
    | test t d hd =>
        change 0 ≤ ((testPrimes B (scale a) t).card : ℝ)⁻¹
        positivity
  have htotal (a : Table κ n) : ∑ x, r.mass B a x = 1 := by
    cases r with
    | level j =>
        apply CodingTable.levelLawNormalized
        · by_cases hj : j.val = 0
          · simpa [primes, D, hj] using hn.2 a (.inl j)
          · exact hn.2 a (.inr (.inl ⟨j, hj⟩))
        · exact fun i => hn.2 a (.inl i.val)
    | test t d hd =>
        have hf : (testPrimes B (scale a) t).Nonempty := hn.2 a (.inr (.inr t))
        change (∑ _ : ↥(testPrimes B (scale a) t),
          ((testPrimes B (scale a) t).card : ℝ)⁻¹) = 1
        simp [nsmul_eq_mul, Nat.cast_ne_zero.mpr hf.card_ne_zero]
  apply hs N hN L O w (r.Draw B) (r.mass B)
    (fun a x => positiveNat (r.step B a x)) (fun a => positiveNat (scale a))
    (fun a => positiveNat_val (scale_pos a)) hmass htotal
  · intro a x
    rw [positiveNat_val (hpos a x)]
    exact ⟨(hstep a x).1, by exact_mod_cast (hstep a x).2⟩
  · intro a x q hq
    simpa only [positiveNat_val (hpos a x)] using hsmall a x q hq
  · intro a x q hq
    simpa only [positiveNat_val (hpos a x)] using hcop a x q hq

end

end OrdinaryV89.CodingSame
