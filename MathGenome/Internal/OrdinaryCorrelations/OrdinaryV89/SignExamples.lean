import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SignExamples
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SignLaw
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FormsDefs
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.OrdinaryClassical
open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal

namespace OrdinaryV89.SignExamples

open SingleSignSpec SignSymmetrySpec SignExamplesSpec OrdinaryClassicalSpec

universe u

noncomputable section

def parityWeight_conditional : parityWeightType := SignExamplesSpec.parityWeight

def parityLiouville_conditional : parityLiouvilleType := SignExamplesSpec.parityLiouville

private theorem liouville_im (n : ℕ) : (liouville n).im = 0 := by
  simp [LocalUniformity.liouville]

private theorem moebius_im (n : ℕ) : (moebius n).im = 0 := by
  simp [LocalUniformity.moebius]

theorem classicalSigns_conditional (hc : classicalConditionsStatement.{u}) :
    classicalSignsStatement.{u} := by
  intro r B hclass hd
  have hr : RealTargets B := by
    intro i n _
    rcases hclass i with h | h
    · rw [h]; exact liouville_im n
    · rw [h]; exact moebius_im n
  have he : ∀ i, E (B.factors i) := by
    intro i
    rcases hclass i with h | h
    · rw [h]; exact hc.1.2.2.2.2.2
    · rw [h]; exact hc.2.2.2.2.2.2
  exact ⟨SignSymmetry.independentSigns r B hr hd he, SignLaw.conditionalSignLaw r B hr hd he,
    SignSymmetry.magnitudeLawConvergence r B hr, SignSymmetry.targetLawConvergence r B hr hd he⟩

private theorem liouville_norm {n : ℕ} (hn : 0 < n) : ‖liouville n‖ = 1 := by
  simp [LocalUniformity.liouville, ArithmeticFunction.liouville_apply hn.ne']

private theorem parityWeight_bounds (t : ℤ) : 0 < parityWeight t ∧ parityWeight t ≤ 1 := by
  unfold parityWeight
  split <;> norm_num

private theorem parityWeight_mul {m n : ℕ} (h : m.Coprime n) :
    parityWeight ((m : ℤ) * n) = parityWeight m * parityWeight n := by
  have hboth : ¬ ((m : ℤ) % 2 = 0 ∧ (n : ℤ) % 2 = 0) := by
    rintro ⟨hm, hn⟩
    have hmd : 2 ∣ m := by omega
    have hnd : 2 ∣ n := by omega
    have hd := Nat.dvd_gcd hmd hnd
    rw [h] at hd
    omega
  have hm : (m : ℤ) % 2 = 0 ∨ (m : ℤ) % 2 = 1 := by omega
  have hn : (n : ℤ) % 2 = 0 ∨ (n : ℤ) % 2 = 1 := by omega
  rcases hm with hm | hm <;> rcases hn with hn | hn <;>
    simp [parityWeight, Int.mul_emod, hm, hn] at *

theorem parityLiouvilleProperties_conditional : parityLiouvillePropertiesStatement := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · intro n hn
    simpa [parityLiouville, norm_mul, liouville_norm hn,
      abs_of_pos (parityWeight_bounds n).1] using (parityWeight_bounds n).2
  · norm_num [parityLiouville, parityWeight, liouville_completelyMultiplicative.1]
  · intro m n hm hn hc
    simp only [parityLiouville, Nat.cast_mul, parityWeight_mul hc, Complex.ofReal_mul,
      liouville_completelyMultiplicative.2 m n hm hn]
    ring
  · intro n _
    simp [parityLiouville, Complex.mul_im, liouville_im]

private theorem affineParity_periodic (L : AffineForm) :
    BoundedPeriodic (fun n => (parityWeight (L.eval n) : ℂ)) := by
  refine ⟨⟨1, zero_le_one, fun n _ => ?_⟩, ⟨2, by decide, fun n _ => ?_⟩⟩
  · simpa [abs_of_pos (parityWeight_bounds (L.eval n)).1] using (parityWeight_bounds (L.eval n)).2
  · apply congrArg Complex.ofReal
    unfold parityWeight
    have h : L.eval ((n + 2 : ℕ) : ℤ) % 2 = L.eval (n : ℤ) % 2 := by
      simp only [AffineForm.eval, Nat.cast_add, Nat.cast_ofNat, mul_add]
      rw [show (L.a : ℤ) * n + (L.a : ℤ) * 2 + L.c =
        ((L.a : ℤ) * n + L.c) + (L.a : ℤ) * 2 by ring]
      simp
    rw [h]

private theorem zeroExtend_parityLiouville (t : ℤ) :
    zeroExtend parityLiouville t = (parityWeight t : ℂ) * zeroExtend liouville t := by
  by_cases h : 0 < t
  · rw [zeroExtend_positive _ _ h, zeroExtend_positive _ _ h]
    simp [parityLiouville, Int.toNat_of_nonneg h.le, mul_comm]
  · rw [zeroExtend_nonpositive _ _ (le_of_not_gt h),
      zeroExtend_nonpositive _ _ (le_of_not_gt h), mul_zero]

theorem parityLiouvilleCancellation_conditional (hm : mixedAffinePowersStatement.{0}) :
    parityLiouvilleCancellationStatement := by
  intro k hk F
  classical
  let j : Fin k := ⟨0, F.arity_pos⟩
  let g := Function.update F.factors j liouville
  have hg : g j = (fun n => liouville n ^ 1) := by simp [g]
  have hfree (i : Fin k) (hi : i ≠ j) : g i = F.factors i := by simp [g, hi]
  have havg := (hm k F.forms g j liouville 1 F.distinct_ratios (Or.inl rfl)
    (by decide) (by decide) hg (fun i hi => by rw [hfree i hi]; exact F.oneBounded i)
    (fun i hi => by rw [hfree i hi]; exact F.multiplicative i)).1
    _ (affineParity_periodic (F.forms j))
  apply (prefixAverage_tendsto_iff_nat _).2
  convert havg using 2
  congr 1
  funext n
  have hj : F.factors j = parityLiouville := F.first_factor
  simp only [affineProduct]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    hj, zeroExtend_parityLiouville, ← mul_assoc]
  have hj' : g j = liouville := by simp [g]
  rw [hj']
  congr 1
  exact Finset.prod_congr rfl fun i hi => congrArg (fun f => zeroExtend f ((F.forms i).eval n))
    (hfree i (Finset.ne_of_mem_erase hi)).symm

open private continuous_magnitude integral_empiricalLaw from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SignSymmetry
open private periodic_prefix_limit from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRadialLoss
open private punit_zeroEntropy from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ProductCycle

private def parityTargets : AffineObservations 2 :=
  ⟨parityForms, fun _ => parityLiouville, fun _ => parityLiouvilleProperties_conditional.1,
    fun _ => Or.inl parityLiouvilleProperties_conditional.2.1⟩

private theorem parityTargets_real : RealTargets parityTargets :=
  fun _ => parityLiouvilleProperties_conditional.2.2

private theorem parityTargets_distinct :
    Function.Injective (fun i => (parityTargets.forms i).ratio) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [parityTargets, parityForms, AffineForm.ratio] at h <;> rfl

private theorem abs_parityLiouville_re {n : ℕ} (hn : 0 < n) :
    |(parityLiouville n).re| = parityWeight n := by
  have hrealNorm : |(liouville n).re| = 1 := by
    have he : ((liouville n).re : ℂ) = liouville n := by
      apply Complex.ext <;> simp [liouville_im]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, he, liouville_norm hn]
  simp [parityLiouville, Complex.mul_re, abs_mul, hrealNorm,
    abs_of_pos (parityWeight_bounds n).1]

private theorem parityTargets_magnitude {n : ℕ} (hn : 0 < n) :
    magnitude (targetPoint parityTargets (n : ℤ)) =
      if n % 2 = 0 then evenMagnitudes else oddMagnitudes := by
  ext i
  have ht : 0 < (n : ℤ) + (i.val : ℤ) := by positivity
  change |(zeroExtend parityLiouville ((1 : ℤ) * n + (i.val : ℤ))).re| = _
  rw [one_mul, zeroExtend_positive _ _ ht, Int.toNat_add (by positivity) (by positivity)]
  simp only [Int.toNat_natCast, abs_parityLiouville_re (show 0 < n + i.val by omega)]
  have hzero : (n : ℤ) % 2 = 0 ↔ n % 2 = 0 := by omega
  have hone : ((n : ℤ) + 1) % 2 = 0 ↔ ¬ n % 2 = 0 := by omega
  fin_cases i <;> by_cases h : n % 2 = 0 <;>
    norm_num [parityWeight, evenMagnitudes, oddMagnitudes, unitMagnitude, halfMagnitude,
      hzero, hone, h]

private theorem parity_magnitude_limit :
    Tendsto (empiricalLaw (fun n : ℕ => magnitude (targetPoint parityTargets n)))
      atTop (𝓝 parityMagnitudeLaw) := by
  let q (n : ℕ) : ℝ := ((n % 2 : ℕ) : ℝ)
  have hq : Function.Periodic q 2 := fun n => by simp [q]
  have hbounds (n : ℕ) : 0 ≤ q n ∧ q n ≤ 1 :=
    ⟨by positivity, by unfold q; exact_mod_cast (show n % 2 ≤ 1 by omega)⟩
  have hqmean : Tendsto (radialPrefixAverage q) atTop (𝓝 (1 / 2 : ℝ)) := by
    convert periodic_prefix_limit (by decide : 0 < 2) hq hbounds using 2
    have hs : LocalUniformity.initialSegment 2 = {1, 2} := by decide
    norm_num [radialPrefixAverage, hs, q]
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let a := f evenMagnitudes
  let b := f oddMagnitudes
  have htest {n : ℕ} (hn : 0 < n) :
      f (magnitude (targetPoint parityTargets (n : ℤ))) = (b - a) * q n + a := by
    rw [parityTargets_magnitude hn]
    by_cases h : n % 2 = 0
    · simp [h, q, a]
    · have ho : n % 2 = 1 := by omega
      simp [ho, q, a, b]
  have hlimit : (∫ z, f z ∂(parityMagnitudeLaw : Measure _)) = (b - a) * (1 / 2) + a := by
    change (∫ z, f z ∂((2 : ℝ≥0∞)⁻¹ •
      (Measure.dirac oddMagnitudes + Measure.dirac evenMagnitudes))) = _
    rw [integral_smul_measure, integral_add_measure
      (integrable_dirac (by simp)) (integrable_dirac (by simp))]
    norm_num [ENNReal.toReal_inv, integral_dirac, smul_eq_mul, a, b]
    ring
  rw [hlimit]
  have h := ((hqmean.const_mul (b - a)).add (tendsto_const_nhds (x := a))).comp
    (tendsto_add_atTop_nat 1)
  refine h.congr fun N => ?_
  change (b - a) * radialPrefixAverage q (N + 1) + a =
    ∫ z, f z ∂(empiricalLaw (fun n : ℕ => magnitude (targetPoint parityTargets n)) N : Measure _)
  rw [integral_empiricalLaw]
  have hs : (∑ n ∈ LocalUniformity.initialSegment (N + 1),
      f (magnitude (targetPoint parityTargets (n : ℤ)))) =
      ∑ n ∈ LocalUniformity.initialSegment (N + 1), ((b - a) * q n + a) := by
    exact Finset.sum_congr rfl fun _ hn => htest (Finset.mem_Icc.mp hn).1
  rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const]
  have hcard : (LocalUniformity.initialSegment (N + 1)).card = N + 1 := by
    simp [LocalUniformity.initialSegment, Nat.card_Icc]
  rw [hcard, nsmul_eq_mul]
  simp only [radialPrefixAverage, smul_eq_mul]
  field_simp

private theorem halfMagnitude_ne_unitMagnitude : halfMagnitude ≠ unitMagnitude := by
  intro h
  have hv := congrArg Subtype.val h
  norm_num [halfMagnitude, unitMagnitude] at hv

private theorem measurableSet_unitEvent (i : Fin 2) : MeasurableSet (unitEvent i) :=
  (measurable_pi_apply i) (measurableSet_singleton _)

private theorem parityMagnitude_marginal (i : Fin 2) :
    (parityMagnitudeLaw : Measure _) (unitEvent i) = (2 : ℝ≥0∞)⁻¹ := by
  change ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac oddMagnitudes + Measure.dirac evenMagnitudes))
    (unitEvent i) = _
  classical
  rw [Measure.smul_apply, Measure.add_apply _ _ (unitEvent i),
    Measure.dirac_apply' _ (measurableSet_unitEvent i),
    Measure.dirac_apply' _ (measurableSet_unitEvent i)]
  fin_cases i <;> simp [unitEvent, oddMagnitudes, evenMagnitudes, halfMagnitude_ne_unitMagnitude]

private theorem parityMagnitude_inter :
    (parityMagnitudeLaw : Measure _) (unitEvent 0 ∩ unitEvent 1) = 0 := by
  let A := unitEvent 0 ∩ unitEvent 1
  have hA : MeasurableSet A := (measurableSet_unitEvent 0).inter (measurableSet_unitEvent 1)
  change ((2 : ℝ≥0∞)⁻¹ • (Measure.dirac oddMagnitudes + Measure.dirac evenMagnitudes)) A = _
  classical
  rw [Measure.smul_apply, Measure.add_apply _ _ A, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA]
  simp [A, unitEvent, oddMagnitudes, evenMagnitudes, halfMagnitude_ne_unitMagnitude]

theorem parityMagnitudeDependence_conditional : parityMagnitudeDependenceStatement := by
  refine ⟨parityTargets, rfl, rfl, parity_magnitude_limit, ?_, parityMagnitude_marginal,
    parityMagnitude_inter, ?_, ?_⟩
  · intro n hn i
    rw [parityTargets_magnitude hn]
    fin_cases i <;> split <;> norm_num [evenMagnitudes, oddMagnitudes, unitMagnitude, halfMagnitude]
  · rw [parityMagnitude_inter, parityMagnitude_marginal, parityMagnitude_marginal]
    exact Ne.symm (mul_ne_zero (by simp) (by simp))
  · have hpos : ∀ᵐ m ∂Measure.dirac oddMagnitudes + Measure.dirac evenMagnitudes,
        ∀ i, 0 < (m i).val := by
      simp only [ae_add_measure_iff, ae_dirac_eq, Filter.eventually_pure]
      constructor <;> intro i <;> fin_cases i <;>
        norm_num [oddMagnitudes, evenMagnitudes, unitMagnitude, halfMagnitude]
    exact hpos.filter_mono (Measure.ae_smul_measure_le _)

private theorem map_empiricalLaw {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {f : A → B} (hf : Measurable f) (x : ℕ → A) (N : ℕ) :
    (empiricalLaw x N).map f = empiricalLaw (fun n => f (x n)) N := by
  apply ProbabilityMeasure.toMeasure_injective
  ext U hU
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hU]
  have hpre := hf hU
  simp only [empiricalLaw, ProbabilityMeasure.coe_mk, Measure.smul_apply,
    Measure.finsetSum_apply, Measure.dirac_apply' _ hU, Measure.dirac_apply' _ hpre]
  congr 1

set_option maxHeartbeats 400000 in
theorem parityConditionalSigns_conditional (hm : mixedAffinePowersStatement.{0}) :
    parityConditionalSignsStatement := by
  have hE : ∀ i, E (parityTargets.factors i) := fun _ => parityLiouvilleCancellation_conditional hm
  obtain ⟨ν, hν⟩ := SignSymmetry.targetLawConvergence _ parityTargets parityTargets_real
    parityTargets_distinct hE
  let ι (x : SignVector 2) : SignVector 2 × ((Fin 0 → ↥K) × PUnit.{1}) :=
    (x, noObservations.point 0, PUnit.unit)
  have hι : Continuous ι := continuous_id.prodMk continuous_const
  have hsample (n : ℕ) :
      ι (targetPoint parityTargets n) =
        (targetPoint parityTargets n, noObservations.point n, PUnit.unit) := by
    exact congrArg (fun z : Fin 0 → ↥K => (targetPoint parityTargets n, z, PUnit.unit))
      (Subsingleton.elim _ _)
  let x (n : ℕ) := (targetPoint parityTargets n, noObservations.point n, PUnit.unit)
  have hμ : Tendsto (empiricalLaw x) atTop (𝓝 (ν.map ι)) :=
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hν hι).congr
      (fun N => (map_empiricalLaw hι.measurable _ N).trans
        (congrArg (fun s => empiricalLaw s N) (funext hsample)))
  refine ⟨parityTargets, rfl, rfl, ν.map ι, hμ, ?_, ?_⟩
  · have hcont : Continuous (fun p : SignVector 2 × ((Fin 0 → ↥K) × PUnit.{1}) =>
        magnitude p.1) := continuous_magnitude.comp continuous_fst
    have hmag := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hcont
    have hlim : Tendsto (empiricalLaw (fun n : ℕ => magnitude (targetPoint parityTargets n)))
        atTop (𝓝 ((ν.map ι).map (fun p => magnitude p.1))) :=
      hmag.congr (fun N => map_empiricalLaw hcont.measurable x N)
    exact tendsto_nhds_unique hlim parity_magnitude_limit
  · exact SignLaw.conditionalSignLaw _ parityTargets parityTargets_real parityTargets_distinct hE
      _ noObservations (fun _ j => j.elim0) PUnit id continuous_id punit_zeroEntropy
      PUnit.unit (ν.map ι) atTop le_rfl (by simpa using hμ)

end
end OrdinaryV89.SignExamples

universe v8_closure_5f1576c2b8298230_u0
theorem _root_.«OrdinaryV89».«SignExamples».«classicalSigns» : _root_.«OrdinaryV89».«SignExamplesSpec».«classicalSignsStatement».{v8_closure_5f1576c2b8298230_u0} :=
  @_root_.«OrdinaryV89».«SignExamples».«classicalSigns_conditional».{v8_closure_5f1576c2b8298230_u0} (@_root_.«OrdinaryV89».«OrdinaryClassical».«classicalConditions».{v8_closure_5f1576c2b8298230_u0})
theorem _root_.«OrdinaryV89».«SignExamples».«parityConditionalSigns» : _root_.«OrdinaryV89».«SignExamplesSpec».«parityConditionalSignsStatement» :=
  @_root_.«OrdinaryV89».«SignExamples».«parityConditionalSigns_conditional» (@_root_.«OrdinaryV89».«OrdinaryClassical».«mixedAffinePowers».{0})
noncomputable def _root_.«OrdinaryV89».«SignExamples».«parityLiouville» : _root_.«OrdinaryV89».«SignExamplesSpec».«parityLiouvilleType» :=
  @_root_.«OrdinaryV89».«SignExamples».«parityLiouville_conditional»
theorem _root_.«OrdinaryV89».«SignExamples».«parityLiouvilleCancellation» : _root_.«OrdinaryV89».«SignExamplesSpec».«parityLiouvilleCancellationStatement» :=
  @_root_.«OrdinaryV89».«SignExamples».«parityLiouvilleCancellation_conditional» (@_root_.«OrdinaryV89».«OrdinaryClassical».«mixedAffinePowers».{0})
theorem _root_.«OrdinaryV89».«SignExamples».«parityLiouvilleProperties» : _root_.«OrdinaryV89».«SignExamplesSpec».«parityLiouvillePropertiesStatement» :=
  @_root_.«OrdinaryV89».«SignExamples».«parityLiouvilleProperties_conditional»
theorem _root_.«OrdinaryV89».«SignExamples».«parityMagnitudeDependence» : _root_.«OrdinaryV89».«SignExamplesSpec».«parityMagnitudeDependenceStatement» :=
  @_root_.«OrdinaryV89».«SignExamples».«parityMagnitudeDependence_conditional»
noncomputable def _root_.«OrdinaryV89».«SignExamples».«parityWeight» : _root_.«OrdinaryV89».«SignExamplesSpec».«parityWeightType» :=
  @_root_.«OrdinaryV89».«SignExamples».«parityWeight_conditional»
