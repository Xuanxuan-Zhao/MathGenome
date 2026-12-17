import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.GaussianLaw
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CountTruncation
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueMoments
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.GaussianMoments
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.MomentLimit
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointTaylor
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.ProductConvergence
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators RealInnerProductSpace ENNReal

namespace ArithmeticShiftLaws

open CountModelSpec CountRowsSpec ResidueMomentsSpec

noncomputable section

private theorem truncationPower_div_cutoff (k : ℕ) :
    Tendsto (fun N : ℕ => countTruncationLevel N ^ k / (N : ℝ))
      atTop (𝓝 0) := by
  have hB : ∀ᶠ N in atTop, 0 < countPrimeReciprocalSum N :=
    reciprocalCountDiverges.eventually_gt_atTop 0
  have hN : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  have ht : Tendsto
      (fun N : ℕ => (countPrimeReciprocalSum N ^ (1 / 4 : ℝ))⁻¹)
      atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop (by norm_num : 0 < (1 / 4 : ℝ))).comp reciprocalCountDiverges)
  have he : ∀ᶠ N : ℕ in atTop,
      (countPrimeReciprocalSum N ^ (1 / 4 : ℝ))⁻¹ * (k : ℝ) < 1 / 2 :=
    (by simpa using ht.mul_const (k : ℝ) :
      Tendsto (fun N : ℕ => (countPrimeReciprocalSum N ^ (1 / 4 : ℝ))⁻¹ * (k : ℝ))
        atTop (𝓝 0)).eventually_lt_const (by norm_num)
  have hz : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 2 : ℝ))).comp tendsto_natCast_atTop_atTop
  apply squeeze_zero'
  · filter_upwards [hB] with N hB
    exact div_nonneg (pow_nonneg (by simp [CountModelSpec.countTruncationLevel, hB, Real.rpow_nonneg]) _) (by positivity)
  · filter_upwards [hB, hN, he] with N hB hN he
    have hn : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hp : (0 : ℝ) < (N : ℝ) := by linarith
    change CountModelSpec.countTruncationLevel N ^ k / (N : ℝ) ≤ (N : ℝ) ^ (-(1 / 2) : ℝ)
    unfold CountModelSpec.countTruncationLevel
    rw [ite_eq_left hB, one_div, ← Real.rpow_natCast, ← Real.rpow_mul hp.le,
      ← Real.rpow_sub_one hp.ne']
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  · exact hz

/-- Scalar moments of every linear combination on a fixed positive-length cell. -/
private theorem truncatedCellMoments (q : ℕ+) (a : ZMod q.val) (I : Set ℝ)
    (hI : Set.OrdConnected I) (hsub : I ⊆ Set.Ioo 0 1)
    (hlength : ∃ u ∈ I, ∃ v ∈ I, u < v)
    (S : Finset ℚ) (v : ℚ → ℝ) (k : ℕ) :
    Tendsto (fun N => ∫ n, truncatedCountSum N q S none v n ^ k
      ∂(countSampleLaw N q a I).toMeasure) atTop
      (𝓝 (∫ x, x ^ k ∂gaussianReal 0 (Real.toNNReal (∑ s ∈ S, v s ^ 2)))) := by
  let F : List ((ℚ → ℝ) ⊕ ℚ) := List.replicate k (Sum.inl v)
  obtain ⟨C, hC, h⟩ := residueMixedMoments q a I hI hsub hlength S 1 one_pos false F
    (by simp [F])
  have hz : Tendsto (fun N : ℕ => C * (countTruncationLevel N ^ k / (N : ℝ)))
      atTop (𝓝 0) := by simpa using (truncationPower_div_cutoff k).const_mul C
  have hdiff : Tendsto (fun N =>
      (∫ n, truncatedCountSum N q S none v n ^ k ∂(countSampleLaw N q a I).toMeasure) -
      (∫ R, modelTruncatedCountSum N q S none v R ^ k ∂independentPrimeResidues.toMeasure))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [h] with N h
    simpa [F, integerFactor, modelFactor, Real.norm_eq_abs, mul_div_assoc] using h
  have hm := modelGaussianMoments q S none v k (by simp)
  simpa only [sub_add_cancel, zero_add] using hdiff.add hm

private theorem integrable_countSample (N : ℕ) (q : ℕ+) (a : ZMod q.val) (I : Set ℝ)
    (f : ℕ → ℝ) : Integrable f (countSampleLaw N q a I).toMeasure := by
  change Integrable f (CountModelSpec.countSampleLaw N q a I).toMeasure
  unfold CountModelSpec.countSampleLaw
  by_cases h : (CountModelSpec.countSampleSet N q a I).Nonempty
  · erw [dite_eq_left h]
    change Integrable f (Measure.uniformOfFinset (CountModelSpec.countSampleSet N q a I))
    rw [Measure.uniformOfFinset, integrable_finsetSum_measure]
    intro n _
    exact (integrable_dirac (by simp)).smul_measure (by simpa using h.ne_empty)
  · erw [dite_eq_right h]
    exact integrable_dirac (by simp)

private def finiteGaussianLaw (S : Finset ℚ) : ProbabilityMeasure (S → ℝ) :=
  ⟨Measure.pi (fun _ : S => gaussianReal 0 1), inferInstance⟩

private def truncatedCoordinate (N : ℕ) (q : ℕ+) (S : Finset ℚ) (s : S) (n : ℕ) : ℝ :=
  (∑ p ∈ retainedCountPrimes N q S none,
    (primitivePrimeHit s p n - 1 / (p.val : ℝ))) / Real.sqrt (countPrimeReciprocalSum N)

private theorem sum_truncatedCoordinate (N : ℕ) (q : ℕ+) (S : Finset ℚ)
    (v : ℚ → ℝ) (n : ℕ) :
    (∑ s : S, v s * truncatedCoordinate N q S s n) = truncatedCountSum N q S none v n := by
  let A := retainedCountPrimes N q S none
  let f (s : ℚ) (p : Nat.Primes) := primitivePrimeHit s p n - 1 / (p.val : ℝ)
  let B := Real.sqrt (countPrimeReciprocalSum N)
  change (∑ s : S, v s * ((∑ p ∈ A, f s p) / B)) =
    (∑ p ∈ A, ∑ s ∈ S, v s * f s p) / B
  simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun p _ => Finset.sum_attach S (fun s => v s * f s p))

private theorem truncatedCellConvergence (q : ℕ+) (r : ZMod q.val) (I : Set ℝ)
    (hI : Set.OrdConnected I) (hsub : I ⊆ Set.Ioo 0 1)
    (hlength : ∃ u ∈ I, ∃ v ∈ I, u < v) (S : Finset ℚ) :
    Tendsto (fun N => (countSampleLaw N q r I).map
      (fun n s => truncatedCoordinate N q S s n)) atTop (𝓝 (finiteGaussianLaw S)) := by
  classical
  let g (N : ℕ) (n : ℕ) : (S → ℝ) × (Fin 0 → ℕ) :=
    (fun s => truncatedCoordinate N q S s n, Fin.elim0)
  let m (N : ℕ) := (countSampleLaw N q r I).map (g N)
  have hg (N : ℕ) : Measurable (g N) := measurable_of_countable _
  have hproj (w : EuclideanSpace ℝ (S ⊕ Fin 0)) (x : (S → ℝ) × (Fin 0 → ℕ)) :
      ⟪w, countVectorEmbedding x⟫ = ∑ s : S, w (Sum.inl s) * x.1 s := by
    simp [countVectorEmbedding, PiLp.inner_apply, Fintype.sum_sum_type, mul_comm]
  have hmeas (w : EuclideanSpace ℝ (S ⊕ Fin 0)) (k : ℕ) :
      Measurable (fun x : (S → ℝ) × (Fin 0 → ℕ) => ⟪w, countVectorEmbedding x⟫ ^ k) := by
    simp only [hproj]
    exact (continuous_finsetSum _ (fun s _ =>
      continuous_const.mul ((continuous_apply s).comp continuous_fst))).pow k |>.measurable
  have hfst : (gaussianPoissonTarget S (Fin 0) 1).map Prod.fst = finiteGaussianLaw S := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map _]
    simp [gaussianPoissonTarget, finiteGaussianLaw]
  have hm : Tendsto m atTop (𝓝 (gaussianPoissonTarget S (Fin 0) 1)) := by
    apply gaussianPoissonMomentLimit 1 m
    · intro N w k
      rw [ProbabilityMeasure.toMeasure_map _]
      exact (integrable_map_measure (hmeas w k).aestronglyMeasurable (hg N).aemeasurable).mpr
        (integrable_countSample N q r I _)
    · intro w k
      let v (s : ℚ) : ℝ := if h : s ∈ S then w (Sum.inl ⟨s, h⟩) else 0
      have hv (s : S) : v s = w (Sum.inl s) := dite_eq_left s.property
      have hsum : Real.toNNReal (∑ s ∈ S, v s ^ 2) =
          ∑ s : S, (w (Sum.inl s) ^ 2).toNNReal := by
        apply NNReal.eq
        rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _), NNReal.coe_sum]
        rw [← Finset.sum_attach S (fun s => v s ^ 2)]
        exact Finset.sum_congr rfl fun s _ => by rw [hv, Real.coe_toNNReal _ (sq_nonneg _)]
      have ht := truncatedCellMoments q r I hI hsub hlength S v k
      simp only [hsum] at ht
      have hleft (N : ℕ) :
          (∫ x, ⟪w, countVectorEmbedding x⟫ ^ k ∂(m N).toMeasure) =
          ∫ n, truncatedCountSum N q S none v n ^ k ∂(countSampleLaw N q r I).toMeasure := by
        rw [ProbabilityMeasure.toMeasure_map _,
          integral_map (hg N).aemeasurable (hmeas w k).aestronglyMeasurable]
        simp only [hproj, g, ← hv, sum_truncatedCoordinate]
      simp only [hleft]
      convert ht using 2
      let projection (x : S → ℝ) : ℝ := ∑ s : S, w (Sum.inl s) * x s
      have hprojection : Continuous projection :=
        continuous_finsetSum _ (fun s _ => continuous_const.mul (continuous_apply s))
      rw [← gaussianProjectionLaw (fun s : S => w (Sum.inl s))]
      change _ = ∫ x, x ^ k ∂(finiteGaussianLaw S).toMeasure.map projection
      rw [integral_map hprojection.measurable.aemeasurable (by fun_prop)]
      have hmap : ((gaussianPoissonTarget S (Fin 0) 1).toMeasure).map Prod.fst =
          (finiteGaussianLaw S).toMeasure := by
        rw [← ProbabilityMeasure.toMeasure_map _, hfst]
      simp only [hproj]
      change (∫ x, projection x.1 ^ k ∂(gaussianPoissonTarget S (Fin 0) 1).toMeasure) = _
      exact (integral_map measurable_fst.aemeasurable
        (hprojection.pow k).measurable.aestronglyMeasurable).symm.trans (by rw [hmap]; rfl)
  have hweak := (ProbabilityMeasure.continuous_map continuous_fst).continuousAt.tendsto.comp hm
  rw [Function.comp_def, hfst] at hweak
  apply hweak.congr'
  refine Filter.Eventually.of_forall fun N => ?_
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map _,
    ProbabilityMeasure.toMeasure_map _,
    Measure.map_map measurable_fst (hg N), ProbabilityMeasure.toMeasure_map _]
  rfl

private theorem omittedPrimeBound (q : ℕ+) (S : Finset ℚ) (s : S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ K : ℕ, ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, n ≤ N →
      0 < ScaleReadingsSpec.primitiveArgument s n →
      |(CountingFunctionsSpec.omega (ScaleReadingsSpec.primitiveArgument s n).toNat : ℝ) -
        ∑ p ∈ retainedCountPrimes N q S none, primitivePrimeHit s p n| ≤
          C * countPrimeReciprocalSum N ^ (1 / 4 : ℝ) + K := by
  classical
  obtain ⟨K, hK⟩ := countBadPrimesBounded q S
  obtain ⟨C, hC, hlarge⟩ := countLargePrimeFactors
    (ScaleReadingsSpec.primitiveSlope s) (ScaleReadingsSpec.primitiveIntercept s)
  refine ⟨C, hC, K + 1, ?_⟩
  filter_upwards [hlarge] with N hlarge
  intro n hn harg
  let m := (ScaleReadingsSpec.primitiveArgument s n).toNat
  have hm : m ≠ 0 := by
    have hmcast : (m : ℤ) = ScaleReadingsSpec.primitiveArgument s n :=
      Int.toNat_of_nonneg harg.le
    omega
  let D := (retainedCountPrimes N q S none).filter
    (fun p => (p.val : ℤ) ∣ ScaleReadingsSpec.primitiveArgument s n)
  let E := D.map (⟨Subtype.val, Subtype.val_injective⟩ : Nat.Primes ↪ ℕ)
  have hEmem (p : ℕ) : p ∈ E ↔
      ∃ hp : p.Prime, (⟨p, hp⟩ : Nat.Primes) ∈ retainedCountPrimes N q S none ∧ p ∣ m := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hz, hd⟩ := Finset.mem_filter.mp hz
      change ∃ hp : z.val.Prime, (⟨z.val, hp⟩ : Nat.Primes) ∈ _ ∧ z.val ∣ m
      exact ⟨z.prop, hz, Int.natCast_dvd_natCast.mp
        (by simpa [m, Int.toNat_of_nonneg harg.le] using hd)⟩
    · rintro ⟨hp, hz, hd⟩
      refine ⟨⟨p, hp⟩, Finset.mem_filter.mpr ⟨hz, ?_⟩, rfl⟩
      have hh := Int.natCast_dvd_natCast.mpr hd
      simpa [m, Int.toNat_of_nonneg harg.le] using hh
  have hE : E ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hprime, _, hd⟩ := (hEmem p).mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, hd, hm⟩
  have hcard : (∑ p ∈ retainedCountPrimes N q S none, primitivePrimeHit s p n) = (E.card : ℝ) := by
    unfold E
    rw [Finset.card_map]
    simp [D, CountModelSpec.primitivePrimeHit]
  change |(m.primeFactors.card : ℝ) - _| ≤ _
  rw [hcard]
  have hle : (E.card : ℝ) ≤ m.primeFactors.card := by
    exact_mod_cast Finset.card_le_card hE
  rw [abs_of_nonneg (sub_nonneg.mpr hle), ← Nat.cast_sub (Finset.card_le_card hE),
    ← Finset.card_sdiff_of_subset hE]
  have hsub : m.primeFactors \ E ⊆
      m.primeFactors.filter (fun p : ℕ => countTruncationLevel N < (p : ℝ)) ∪
        Finset.range (K + 1) := by
    intro p hp
    obtain ⟨hpm, hpE⟩ := Finset.mem_sdiff.mp hp
    by_cases hy : countTruncationLevel N < (p : ℝ)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpm, hy⟩)
    apply Finset.mem_union_right
    by_contra hnK
    have hlt : K < p := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hnK
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hpm
    exact hpE ((hEmem p).mpr ⟨hprime,
      mem_retainedCountPrimes.mpr ⟨le_of_not_gt hy, hK ⟨p, hprime⟩ hlt, trivial⟩, hd⟩)
  calc
    _ ≤ ((m.primeFactors.filter (fun p : ℕ => countTruncationLevel N < (p : ℝ))).card : ℝ) +
        (K + 1 : ℕ) := by
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_range] at hc
      exact_mod_cast hc
    _ ≤ _ := add_le_add_left (hlarge n hn harg) _

private theorem inverseSqrtReciprocalSum :
    Tendsto (fun N : ℕ => (Real.sqrt (countPrimeReciprocalSum N))⁻¹) atTop (𝓝 0) := by
  simp only [Real.sqrt_eq_rpow]
  exact ((tendsto_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).comp
    reciprocalCountDiverges).inv_tendsto_atTop

private def primitiveCount (N : ℕ) (s : ℚ) (n : ℕ) :=
  centeredOmega N (ScaleReadingsSpec.primitiveArgument s n).toNat

private theorem primitiveCount_approximation (q : ℕ+) (S : Finset ℚ) (s : S) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, n ≤ N →
      0 < ScaleReadingsSpec.primitiveArgument s n →
      |primitiveCount N s n - truncatedCoordinate N q S s n| ≤ ε := by
  obtain ⟨C, hC, K, hcount⟩ := omittedPrimeBound q S s
  obtain ⟨M, hM, hcenter⟩ := retainedCountCenterError q S
  intro ε hε
  let B := countPrimeReciprocalSum
  have hscales := countTruncationScaleLimits
  have hlim : Tendsto (fun N : ℕ =>
      C * (B N ^ (1 / 4 : ℝ) / Real.sqrt (B N)) +
      K / Real.sqrt (B N) + M * ((1 + Real.log (B N)) / Real.sqrt (B N)))
      atTop (𝓝 0) := by
    simpa [B, div_eq_mul_inv, mul_assoc] using
      ((hscales.1.const_mul C).add (inverseSqrtReciprocalSum.const_mul (K : ℝ))).add
        (hscales.2.const_mul M)
  filter_upwards [hcount, hcenter, reciprocalCountDiverges.eventually_gt_atTop 0,
    hlim.eventually_lt_const hε] with N hcount hcenter hB hlim
  intro n hn hp
  let m := (ScaleReadingsSpec.primitiveArgument s n).toNat
  have hm : m ≠ 0 := by
    have he : (m : ℤ) = ScaleReadingsSpec.primitiveArgument s n := Int.toNat_of_nonneg hp.le
    omega
  let A := retainedCountPrimes N q S none
  let f (p : Nat.Primes) := primitivePrimeHit s p n
  let g (p : Nat.Primes) := 1 / (p.val : ℝ)
  have hnum :
      |((CountingFunctionsSpec.omega m : ℝ) - ∑ p ∈ A, f p) -
        (B N - ∑ p ∈ A, g p)| ≤
      C * B N ^ (1 / 4 : ℝ) + K + M * (1 + Real.log (B N)) :=
    (abs_sub _ _).trans (add_le_add (hcount n hn hp) hcenter)
  unfold primitiveCount truncatedCoordinate
  change |CountRowsSpec.centeredOmega N m - (∑ p ∈ A, (f p - g p)) / Real.sqrt (B N)| ≤ ε
  rw [CountRowsSpec.centeredOmega, ite_eq_right hm, Finset.sum_sub_distrib, ← sub_div,
    abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  have he : ((CountingFunctionsSpec.omega m : ℝ) - B N) -
        ((∑ p ∈ A, f p) - ∑ p ∈ A, g p) =
      ((CountingFunctionsSpec.omega m : ℝ) - ∑ p ∈ A, f p) -
        (B N - ∑ p ∈ A, g p) := by ring
  rw [he]
  apply (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)).trans
  convert hlim.le using 1; simp only [B, add_div, mul_div_assoc]

/-- Uniform approximation on the support transfers a weak limit even when the
sampling measure varies with the cutoff. -/
private theorem weakLimit_of_ae_dist {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : ℕ → ProbabilityMeasure ℕ) (f g : ℕ → ℕ → E) (ν : ProbabilityMeasure E)
    (hf : Tendsto (fun N => (μ N).map (f N)) atTop (𝓝 ν))
    (hclose : ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop,
      ∀ᵐ n ∂(μ N).toMeasure, dist (g N n) (f N n) ≤ δ) :
    Tendsto (fun N => (μ N).map (g N)) atTop (𝓝 ν) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto] at hf ⊢
  intro F hbounded ⟨L, hL⟩
  have hF : Measurable F := hL.continuous.measurable
  have diff :
      Tendsto (fun N =>
        (∫ x, F x ∂((μ N).map (g N)).toMeasure) -
        (∫ x, F x ∂((μ N).map (f N)).toMeasure)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hLpos : 0 < (L : ℝ) + 1 := by positivity
    have hδ : 0 < ε / (2 * ((L : ℝ) + 1)) := by positivity
    filter_upwards [hclose _ hδ] with N hN
    let test : BoundedContinuousFunction E ℝ := ⟨⟨F, hL.continuous⟩, hbounded⟩
    have hgN : Measurable (g N) := measurable_of_countable _
    have hfN : Measurable (f N) := measurable_of_countable _
    have hgint : Integrable (fun n => F (g N n)) (μ N).toMeasure :=
      (integrable_map_measure hF.aestronglyMeasurable hgN.aemeasurable).mp
        (test.integrable _)
    have hfint : Integrable (fun n => F (f N n)) (μ N).toMeasure :=
      (integrable_map_measure hF.aestronglyMeasurable hfN.aemeasurable).mp
        (test.integrable _)
    rw [dist_zero_right, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
      integral_map hgN.aemeasurable hF.aestronglyMeasurable,
      integral_map hfN.aemeasurable hF.aestronglyMeasurable, ← integral_sub hgint hfint]
    have hnorm : ∀ᵐ n ∂(μ N).toMeasure,
        ‖F (g N n) - F (f N n)‖ ≤ (L : ℝ) * (ε / (2 * ((L : ℝ) + 1))) := by
      filter_upwards [hN] with n hn
      rw [← dist_eq_norm]
      exact hL.dist_le_mul_of_le hn
    have hle := norm_integral_le_of_norm_le_const hnorm
    simp only [probReal_univ, mul_one] at hle
    refine hle.trans_lt ?_
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith [show 0 ≤ (L : ℝ) from L.coe_nonneg]
  simpa only [sub_add_cancel, zero_add] using diff.add (hf F hbounded ⟨L, hL⟩)

private theorem ae_mem_countSample (N : ℕ) (q : ℕ+) (r : ZMod q.val) (I : Set ℝ)
    (h : (countSampleSet N q r I).Nonempty) :
    ∀ᵐ n ∂(countSampleLaw N q r I).toMeasure, n ∈ countSampleSet N q r I := by
  rw [ae_iff]
  change (CountModelSpec.countSampleLaw N q r I).toMeasure _ = 0
  unfold CountModelSpec.countSampleLaw
  erw [dite_eq_left h]
  change Measure.uniformOfFinset (CountModelSpec.countSampleSet N q r I)
    {n | n ∉ countSampleSet N q r I} = 0
  rw [Measure.uniformOfFinset_apply]
  simp

private theorem countSample_eventually_ge (q : ℕ+) (r : ZMod q.val) {l : ℝ}
    (hl : 0 < l) {I : Set ℝ} (hI : I ⊆ Set.Ioi l) (K : ℕ) :
    ∀ᶠ N in atTop, ∀ n ∈ countSampleSet N q r I, K ≤ n := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [(h.const_mul_atTop hl).eventually_ge_atTop (K : ℝ),
    eventually_gt_atTop (0 : ℕ)] with N hN hpos
  intro n hn
  have hnl := hI (mem_countSampleSet.mp hn).2.2
  have hnr := (lt_div_iff₀ (by exact_mod_cast hpos : (0 : ℝ) < N)).mp hnl
  exact_mod_cast hN.trans hnr.le

private theorem primitiveCount_positive (s : ℚ) :
    ∃ K : ℕ, ∀ n : ℕ, K ≤ n → 0 < ScaleReadingsSpec.primitiveArgument s n := by
  refine ⟨s.num.natAbs + 1, fun n hn => ?_⟩
  have ha : (1 : ℤ) ≤ s.den := by exact_mod_cast s.den_pos
  have hn' : (s.num.natAbs : ℤ) + 1 ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℤ) ≤ n := by positivity
  have hmul : (n : ℤ) ≤ (s.den : ℤ) * n := by
    simpa using mul_le_mul_of_nonneg_right ha hn0
  change 0 < (s.den : ℤ) * n + s.num
  omega

private theorem primitiveCellConvergence (q : ℕ+) (r : ZMod q.val) (I : Set ℝ)
    (hI : Set.OrdConnected I) (hsub : I ⊆ Set.Ioo 0 1)
    (hlength : ∃ u ∈ I, ∃ v ∈ I, u < v)
    (hlower : ∃ l > (0 : ℝ), I ⊆ Set.Ioi l) (S : Finset ℚ) :
    Tendsto (fun N => (countSampleLaw N q r I).map
      (fun n (s : S) => primitiveCount N s n)) atTop (𝓝 (finiteGaussianLaw S)) := by
  obtain ⟨l, hl, hIl⟩ := hlower
  obtain ⟨_, _, hcmp⟩ := residueCylinderComparison q r I hI hsub hlength
  apply weakLimit_of_ae_dist _ _ _ _ (truncatedCellConvergence q r I hI hsub hlength S)
  intro δ hδ
  have hcoord : ∀ s : S, ∀ᶠ N in atTop, ∀ n ∈ countSampleSet N q r I,
      |primitiveCount N s n - truncatedCoordinate N q S s n| ≤ δ := by
    intro s
    obtain ⟨K, hK⟩ := primitiveCount_positive s
    filter_upwards [countSample_eventually_ge q r hl hIl K,
      primitiveCount_approximation q S s δ hδ] with N hn happrox
    intro n hnmem
    exact happrox n (mem_countSampleSet.mp hnmem).1.2 (hK n (hn n hnmem))
  filter_upwards [eventually_all.2 hcoord, hcmp] with N hN hnon
  filter_upwards [ae_mem_countSample N q r I hnon.1] with n hn
  rw [dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg hδ.le).mpr
    (fun s => by simpa [Real.norm_eq_abs] using hN s n hn)

private def originalCount (a c d : ℕ+) (b : ℤ) (N n : ℕ) : ℝ :=
  ScaleReadingsSpec.signedScaleReading 0 c d (centeredOmega N) ((a.val : ℤ) * n + b)

private theorem originalCount_approximation (a c d : ℕ+) (b : ℤ) :
    ∃ n₀ : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, n₀ ≤ n →
      |originalCount a c d b N n -
        (if (d.val : ℤ) ∣ ((a.val : ℤ) * n + b)
          then primitiveCount N ((b : ℚ) / (a.val : ℚ)) n else 0)| ≤ ε := by
  obtain ⟨n₀, hn₀⟩ := omegaPrimitiveError a b
  refine ⟨n₀, fun ε hε => ?_⟩
  let K := ((CountingFunctionsSpec.omega (c.val * d.val) : ℝ) +
    CountingFunctionsSpec.omega (a.val.gcd b.natAbs))
  have hlim : Tendsto (fun N => K / Real.sqrt (countPrimeReciprocalSum N)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using inverseSqrtReciprocalSum.const_mul K
  filter_upwards [hlim.eventually_lt_const hε] with N hN
  intro n hn
  let L : ℤ := (a.val : ℤ) * n + b
  let s : ℚ := (b : ℚ) / (a.val : ℚ)
  let P := (ScaleReadingsSpec.primitiveArgument s n).toNat
  obtain ⟨hL, hP, hprim⟩ := hn₀ n hn
  have hcast : (L.toNat : ℤ) = L := Int.toNat_of_nonneg hL.le
  have hLnat : 0 < L.toNat := by omega
  have hPcast : (P : ℤ) = ScaleReadingsSpec.primitiveArgument s n :=
    Int.toNat_of_nonneg hP.le
  change 0 < ScaleReadingsSpec.primitiveArgument s n at hP
  have hPne : P ≠ 0 := by omega
  have hdvd : d.val ∣ L.toNat ↔ (d.val : ℤ) ∣ L := by
    rw [← Int.natCast_dvd_natCast, hcast]
  unfold originalCount
  change |ScaleReadingsSpec.signedScaleReading 0 c d (centeredOmega N) L -
    (if (d.val : ℤ) ∣ L then primitiveCount N s n else 0)| ≤ ε
  unfold ScaleReadingsSpec.signedScaleReading CoreSpec.signedExtension
  rw [ite_eq_left hL]
  have hscaleEq : ScaleReadingsSpec.scaleReading c d (centeredOmega N) L.toNat =
      if d.val ∣ L.toNat then centeredOmega N (c.val * L.toNat / d.val) else 0 :=
    scaleReading_eq _ _ _ _
  rw [hscaleEq]
  by_cases hd : (d.val : ℤ) ∣ L
  · have hd' := hdvd.mpr hd
    simp only [ite_eq_left hd, ite_eq_left hd']
    have hscale := omegaScaleError c d L.toNat hLnat hd'
    have hnew : 0 < c.val * L.toNat / d.val := by
      apply Nat.div_pos _ d.pos
      exact (Nat.le_of_dvd hLnat hd').trans (Nat.le_mul_of_pos_left _ c.pos)
    unfold primitiveCount
    change |CountRowsSpec.centeredOmega N (c.val * L.toNat / d.val) -
      CountRowsSpec.centeredOmega N P| ≤ ε
    simp only [CountRowsSpec.centeredOmega, ite_eq_right hnew.ne', ite_eq_right hPne]
    rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply (div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)).trans hN.le
    exact (abs_sub_le _ (CountingFunctionsSpec.omega L.toNat : ℝ) _).trans
      (add_le_add hscale hprim)
  · simpa [hd, mt hdvd.mp hd, abs_zero] using hε.le

private def classGate (a : ℕ+) (b : ℤ) (d q : ℕ+) (hd : d.val ∣ q.val)
    (r : ZMod q.val) : Prop :=
  (a.val : ZMod d.val) * ZMod.castHom hd (ZMod d.val) r + (b : ZMod d.val) = 0

private theorem classGate_nat (a : ℕ+) (b : ℤ) (d q : ℕ+) (hd : d.val ∣ q.val)
    (n : ℕ) :
    classGate a b d q hd (n : ZMod q.val) ↔ (d.val : ℤ) ∣ ((a.val : ℤ) * n + b) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp [classGate, Int.cast_add, Int.cast_mul]

private theorem classGate_residue (a : ℕ+) (b : ℤ) (d q : ℕ+) (hd : d.val ∣ q.val)
    (z : ResidueSpecs.profiniteIntValue) :
    classGate a b d q hd (ResidueSpecs.residueValue q.val z) ↔
      GaussianLawSpec.residueGate a b d z := by
  let : NeZero d.val := ⟨d.ne_zero⟩
  have h := OrdinaryV89.ProfiniteInt.residue_compatible d.val q.val hd z
  unfold classGate GaussianLawSpec.residueGate
  change (_ * ZMod.castHom hd _ (OrdinaryV89.ProfiniteInt.residue q.val z) + _ = 0) ↔
    (_ * OrdinaryV89.ProfiniteInt.residue d.val z + _ = 0)
  rw [h]

open scoped Classical in
private theorem affineCellConvergence {ι : Type*} [Fintype ι]
    (a c d : ι → ℕ+) (b : ι → ℤ) (q : ℕ+)
    (hd : ∀ i, (d i).val ∣ q.val) (r : ZMod q.val) (I : Set ℝ)
    (hI : Set.OrdConnected I) (hsub : I ⊆ Set.Ioo 0 1)
    (hlength : ∃ u ∈ I, ∃ v ∈ I, u < v)
    (hlower : ∃ l > (0 : ℝ), I ⊆ Set.Ioi l) :
    Tendsto (fun N => (countSampleLaw N q r I).map
      (fun n i => originalCount (a i) (c i) (d i) (b i) N n)) atTop
      (𝓝 (ProbabilityMeasure.map (⟨Measure.infinitePi (fun _ : ℚ => gaussianReal 0 1),
        inferInstance⟩ : ProbabilityMeasure (ℚ → ℝ)) (fun x i =>
          if classGate (a i) (b i) (d i) q (hd i) r
          then x ((b i : ℚ) / ((a i).val : ℚ)) else 0))) := by
  classical
  let s (i : ι) : ℚ := (b i : ℚ) / ((a i).val : ℚ)
  let S := Finset.univ.image s
  let j (i : ι) : S := ⟨s i, Finset.mem_image_of_mem s (Finset.mem_univ i)⟩
  let F (x : S → ℝ) (i : ι) : ℝ :=
    if classGate (a i) (b i) (d i) q (hd i) r then x (j i) else 0
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    dsimp [F]
    split
    · exact continuous_apply (j i)
    · exact continuous_const
  let Z : ProbabilityMeasure (ℚ → ℝ) :=
    ⟨Measure.infinitePi (fun _ => gaussianReal 0 1), inferInstance⟩
  have hZ : Z.map S.restrict = finiteGaussianLaw S := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.infinitePi_map_restrict (fun _ : ℚ => gaussianReal 0 1)
  have htarget : (finiteGaussianLaw S).map F = Z.map (fun x i =>
      if classGate (a i) (b i) (d i) q (hd i) r then x (s i) else 0) := by
    rw [← hZ]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hF.measurable (Finset.measurable_restrict S)]
    rfl
  rw [← htarget]
  have hweak := (ProbabilityMeasure.continuous_map hF).continuousAt.tendsto.comp
    (primitiveCellConvergence q r I hI hsub hlength hlower S)
  have hcomposed : Tendsto (fun N => (countSampleLaw N q r I).map
      (fun n => F (fun (t : S) => primitiveCount N t n))) atTop
      (𝓝 ((finiteGaussianLaw S).map F)) := by
    apply hweak.congr'
    refine Filter.Eventually.of_forall fun N => ?_
    apply ProbabilityMeasure.toMeasure_injective
    simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map hF.measurable (measurable_of_countable _)]
    rfl
  obtain ⟨l, hl, hIl⟩ := hlower
  obtain ⟨_, _, hcmp⟩ := residueCylinderComparison q r I hI hsub hlength
  apply weakLimit_of_ae_dist _ _ _ _ hcomposed
  intro δ hδ
  have hcoord : ∀ i : ι, ∀ᶠ N in atTop, ∀ n ∈ countSampleSet N q r I,
      |originalCount (a i) (c i) (d i) (b i) N n -
        F (fun (t : S) => primitiveCount N t n) i| ≤ δ := by
    intro i
    obtain ⟨K, hK⟩ := originalCount_approximation (a i) (c i) (d i) (b i)
    filter_upwards [countSample_eventually_ge q r hl hIl K, hK δ hδ] with N hn happrox
    intro n hmem
    have hgate := classGate_nat (a i) (b i) (d i) q (hd i) n
    rw [(mem_countSampleSet.mp hmem).2.1] at hgate
    have he :
        F (fun (t : S) => primitiveCount N t n) i =
        if ((d i).val : ℤ) ∣ (((a i).val : ℤ) * n + b i)
        then primitiveCount N (s i) n else 0 := by
      simp [F, hgate, j]
    rw [he]
    exact happrox n (hn n hmem)
  filter_upwards [eventually_all.2 hcoord, hcmp] with N hN hnon
  filter_upwards [ae_mem_countSample N q r I hnon.1] with n hn
  rw [dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg hδ.le).mpr
    (fun i => by simpa [Real.norm_eq_abs] using hN i n hn)

private theorem prefixCell_real (N : ℕ+) (q : ℕ+) (r : ZMod q.val) (I : Set ℝ)
    (hcell : (countSampleSet N.val q r I).Nonempty) (A : Set ℕ) :
    (CoreSpec.uniformPrefix N.val N.pos).toMeasure.real
      {n | (n : ZMod q.val) = r ∧ (n : ℝ) / N.val ∈ I ∧ n ∈ A} =
    ((countSampleSet N.val q r I).card : ℝ) / N.val *
      (countSampleLaw N.val q r I).toMeasure.real A := by
  classical
  let C := countSampleSet N.val q r I
  let B : Set ℕ := {n | (n : ZMod q.val) = r ∧ (n : ℝ) / N.val ∈ I ∧ n ∈ A}
  have hB : MeasurableSet B := Set.to_countable B |>.measurableSet
  have hBA : B ∩ Set.Icc 1 N.val = ((C.filter (· ∈ A) : Finset ℕ) : Set ℕ) := by
    ext n
    simp only [B, C, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Finset.mem_coe,
      Finset.mem_filter, mem_countSampleSet]
    tauto
  have hprefix : (Measure.count : Measure ℕ) (Set.Icc 1 N.val) = (N.val : ℝ≥0∞) := by
    rw [← Finset.coe_Icc, Measure.count_apply_finset, Nat.card_Icc, Nat.add_sub_cancel]
  change (uniformOn (Set.Icc 1 N.val)).real B =
    (C.card : ℝ) / N.val * (CountModelSpec.countSampleLaw N.val q r I).toMeasure.real A
  unfold CountModelSpec.countSampleLaw
  erw [dite_eq_left hcell]
  change (uniformOn (Set.Icc 1 N.val)).real B =
    (C.card : ℝ) / N.val * (Measure.uniformOfFinset C).real A
  rw [measureReal_def, uniformOn, cond_apply measurableSet_Icc, hprefix, Set.inter_comm (Set.Icc 1 N.val) B, hBA,
    Measure.count_apply_finset, measureReal_def, Measure.uniformOfFinset_apply]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_div]
  have hC : (C.card : ℝ) ≠ 0 := by exact_mod_cast hcell.card_ne_zero
  field_simp

private def cellGaussianLaw {ι : Type*} (a d : ι → ℕ+) (b : ι → ℤ)
    (q : ℕ+) (hd : ∀ i, (d i).val ∣ q.val) (r : ZMod q.val) :
    ProbabilityMeasure (ι → ℝ) := by
  classical
  exact ProbabilityMeasure.map
    (⟨Measure.infinitePi (fun _ : ℚ => gaussianReal 0 1), inferInstance⟩ :
      ProbabilityMeasure (ℚ → ℝ))
    (fun x i => if classGate (a i) (b i) (d i) q (hd i) r
      then x ((b i : ℚ) / ((a i).val : ℚ)) else 0)

private theorem affineCell_mass_convergence {ι : Type*} [Fintype ι]
    (a c d : ι → ℕ+) (b : ι → ℤ) (q : ℕ+)
    (hd : ∀ i, (d i).val ∣ q.val) (r : ZMod q.val)
    {l u : ℝ} (hl : 0 < l) (hlu : l < u) (hu : u ≤ 1)
    (T : Set (ι → ℝ)) (hT : MeasurableSet T)
    (hnull : (cellGaussianLaw a d b q hd r).toMeasure (frontier T) = 0) :
    Tendsto (fun j : ℕ => (CoreSpec.uniformPrefix (j + 1) (Nat.succ_pos j)).toMeasure.real
      {n | (n : ZMod q.val) = r ∧ (n : ℝ) / (j + 1 : ℕ) ∈ Set.Ioo l u ∧
        (fun i => originalCount (a i) (c i) (d i) (b i) (j + 1) n) ∈ T}) atTop
      (𝓝 (((u - l) / q.val) * (cellGaussianLaw a d b q hd r).toMeasure.real T)) := by
  classical
  let I := Set.Ioo l u
  have hsub : I ⊆ Set.Ioo 0 1 := Set.Ioo_subset_Ioo hl.le hu
  have hlength : ∃ x ∈ I, ∃ y ∈ I, x < y := by
    obtain ⟨x, hlx, hxu⟩ := exists_between hlu
    obtain ⟨y, hxy, hyu⟩ := exists_between hxu
    exact ⟨x, ⟨hlx, hxu⟩, y, ⟨hlx.trans hxy, hyu⟩, hxy⟩
  have tail := tendsto_atTop_mono (fun j : ℕ => Nat.le_succ j) tendsto_id
  have hconv := (affineCellConvergence a c d b q hd r I inferInstance hsub hlength
    ⟨l, hl, (fun _ hx => hx.1)⟩).comp tail
  have hconv' := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hconv hnull
  have hreal : Tendsto (fun j : ℕ => ((countSampleLaw (j + 1) q r I).map
      (fun n i => originalCount (a i) (c i) (d i) (b i) (j + 1) n)).toMeasure.real T)
      atTop (𝓝 ((cellGaussianLaw a d b q hd r).toMeasure.real T)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hconv'
  have hcard := (countCellDensity q r l u I hl.le hlu hu (fun _ hx => hx) Set.Ioo_subset_Icc_self).comp tail
  obtain ⟨_, _, hnon⟩ := residueCylinderComparison q r I inferInstance hsub hlength
  apply (hcard.mul hreal).congr'
  filter_upwards [tail.eventually hnon] with j hj
  have he :=
    prefixCell_real ⟨j + 1, Nat.succ_pos j⟩ q r I hj.1
      ((fun n i => originalCount (a i) (c i) (d i) (b i) (j + 1) n) ⁻¹' T)
  simp only [Function.comp_apply, measureReal_def, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_apply (measurable_of_countable _) hT]
  exact he.symm

open GaussianLawSpec ResidueSpecs

private def residueFiber (q : ℕ+) (r : ZMod q.val) : Set profiniteIntValue :=
  {z | residueValue q.val z = r}

private theorem residueFiber_clopen (q : ℕ+) (r : ZMod q.val) :
    IsClopen (residueFiber q r) :=
  OrdinaryV89.ProfiniteInt.isClopen_residue_fiber q.val r

open scoped Classical in
private theorem affineCountTarget_measurable {ι : Type*} [Countable ι]
    (a d : ι → ℕ+) (b : ι → ℤ) :
    Measurable (fun x : (profiniteIntValue × ℝ) × (ℚ → ℝ) =>
      (x.1.1, x.1.2, fun i =>
        if residueGate (a i) (b i) (d i) x.1.1
        then x.2 ((b i : ℚ) / ((a i).val : ℚ)) else (0 : ℝ))) := by
  classical
  refine measurable_fst.fst.prodMk (measurable_fst.snd.prodMk (measurable_pi_iff.mpr ?_))
  intro i
  have h : MeasurableSet {x : (profiniteIntValue × ℝ) × (ℚ → ℝ) |
      residueGate (a i) (b i) (d i) x.1.1} := by
    have hd := OrdinaryV89.ProfiniteInt.continuous_residue (d i).val
    have hG : MeasurableSet {r : ZMod (d i).val |
        classGate (a i) (b i) (d i) (d i) (dvd_refl _) r} :=
      Set.to_countable _ |>.measurableSet
    have hE :
        {x : (profiniteIntValue × ℝ) × (ℚ → ℝ) | residueGate (a i) (b i) (d i) x.1.1} =
        (fun x => residueValue (d i).val x.1.1) ⁻¹'
          {r : ZMod (d i).val | classGate (a i) (b i) (d i) (d i) (dvd_refl _) r} := by
      ext x
      exact (classGate_residue (a i) (b i) (d i) (d i) (dvd_refl _) x.1.1).symm
    rw [hE]
    exact ((hd.comp (continuous_fst.comp continuous_fst)).measurable hG)
  exact Measurable.ite h ((measurable_pi_apply _).comp measurable_snd) measurable_const

private theorem targetRectangle_real {ι : Type*} [Countable ι]
    (a d : ι → ℕ+) (b : ι → ℤ) (q : ℕ+) (hd : ∀ i, (d i).val ∣ q.val)
    (r : ZMod q.val) {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1)
    (T : Set (ι → ℝ)) (hT : MeasurableSet T) :
    (affineCountTarget a d b).toMeasure.real (residueFiber q r ×ˢ (Ioo l u ×ˢ T)) =
      (u - l) / q.val * (cellGaussianLaw a d b q hd r).toMeasure.real T := by
  classical
  let f (x : (profiniteIntValue × ℝ) × (ℚ → ℝ)) : MarkedReadings ι :=
    (x.1.1, x.1.2, fun i =>
      if residueGate (a i) (b i) (d i) x.1.1 then x.2 ((b i : ℚ) / ((a i).val : ℚ)) else 0)
  let g (x : ℚ → ℝ) (i : ι) :=
    if classGate (a i) (b i) (d i) q (hd i) r then x ((b i : ℚ) / ((a i).val : ℚ)) else 0
  have hG : Measurable g :=
    measurable_pi_iff.mpr fun i => by dsimp [g]; split <;> fun_prop
  have hR := (residueFiber_clopen q r).isOpen.measurableSet
  have hpre : f ⁻¹' (residueFiber q r ×ˢ (Ioo l u ×ˢ T)) =
      (residueFiber q r ×ˢ Ioo l u) ×ˢ (g ⁻¹' T) := by
    ext ⟨⟨z, u'⟩, x⟩
    by_cases hz : z ∈ residueFiber q r
    · have hzr : residueValue q.val z = r := hz
      have hfg : (f ((z, u'), x)).2.2 = g x := by
        funext i
        have hi := classGate_residue (a i) (b i) (d i) q (hd i) z
        rw [hzr] at hi
        simp [f, g, hi]
      simp only [Set.mem_preimage, Set.mem_prod]
      change (z ∈ residueFiber q r ∧ u' ∈ Ioo l u ∧ (f ((z, u'), x)).2.2 ∈ T) ↔ _
      rw [hfg]
      tauto
    · simp [f, hz]
  have hhaar : haarValue (residueFiber q r) = (q.val : ℝ≥0∞)⁻¹ :=
    (ComplexShiftLimits.ResidueHaar.haarCharacterization.2.2 haarValue).mp rfl q.val r
  have hpos : positionMeasureValue (Ioo l u) = ENNReal.ofReal (u - l) := by
    have hi : Ioo l u ⊆ Icc (0 : ℝ) 1 :=
      fun _ hx => ⟨hl.trans hx.1.le, hx.2.le.trans hu⟩
    rw [positionMeasureValue, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr hi, Real.volume_Ioo]
  change (Measure.map f (residuePositionLawValue.toMeasure.prod
    (Measure.infinitePi (fun _ : ℚ => gaussianReal 0 1)))).real _ = _
  rw [measureReal_def, Measure.map_apply (affineCountTarget_measurable a d b)
    (hR.prod (measurableSet_Ioo.prod hT)), hpre, Measure.prod_prod]
  change ((haarValue.prod positionMeasureValue) (residueFiber q r ×ˢ Ioo l u) * _).toReal = _
  let : IsProbabilityMeasure positionMeasureValue := ⟨by simp [positionMeasureValue]⟩
  rw [Measure.prod_prod, hhaar, hpos]
  change _ = ((u - l) / q.val) * ((Measure.infinitePi
    (fun _ : ℚ => gaussianReal 0 1)).map g).real T
  rw [measureReal_def, Measure.map_apply hG hT]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hlu)]
  ring

private theorem empiricalRectangle_real {ι : Type*} [Countable ι]
    (a c d : ι → ℕ+) (b : ι → ℤ) (q : ℕ+) (r : ZMod q.val) (I : Set ℝ)
    (hI : MeasurableSet I) (T : Set (ι → ℝ)) (hT : MeasurableSet T) (N : ℕ+) :
    (affineCountLaw a c d b N).toMeasure.real (residueFiber q r ×ˢ (I ×ˢ T)) =
      (CoreSpec.uniformPrefix N.val N.pos).toMeasure.real
        {n | (n : ZMod q.val) = r ∧ (n : ℝ) / N.val ∈ I ∧
          (fun i => originalCount (a i) (c i) (d i) (b i) N.val n) ∈ T} := by
  unfold affineCountLaw
  rw [measureReal_def, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (measurable_of_countable _)
      ((residueFiber_clopen q r).isOpen.measurableSet.prod (hI.prod hT)), measureReal_def]
  congr 2
  ext n
  have hn : residueValue q.val (diagonalValue n) = (n : ZMod q.val) := by
    change OrdinaryV89.ProfiniteInt.residue q.val ((n : ℤ) : profiniteIntValue) = _
    exact map_natCast _ n
  simp [residueFiber, hn, originalCount]

/-- A basis of continuity tests is needed only on a set carrying the limiting law. -/
private theorem weakLimit_of_basis_on_support {E : Type*} [TopologicalSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : ℕ → ProbabilityMeasure E) (ν : ProbabilityMeasure E)
    (S : Set (Set E)) (hS : IsPiSystem S) (hopen : ∀ s ∈ S, IsOpen s)
    (D : Set E) (hD : IsOpen D) (hfull : (ν : Measure E) Dᶜ = 0)
    (hbasis : ∀ x ∈ D, ∀ W ∈ 𝓝 x, ∃ s ∈ S, s ∈ 𝓝 x ∧ s ⊆ W)
    (hconv : ∀ s ∈ S, Tendsto (fun j => μ j s) atTop (𝓝 (ν s))) :
    Tendsto μ atTop (𝓝 ν) := by
  classical
  apply tendsto_of_forall_isOpen_le_liminf
  intro G hG
  have hsame : ν (G ∩ D) = ν G := by
    have he : G ∩ D =ᵐ[(ν : Measure E)] G := by
      have hmem : ∀ᵐ x ∂(ν : Measure E), x ∈ D := by
        rw [ae_iff]
        exact hfull
      filter_upwards [hmem] with x hx
      simp [hx]
    simp only [ProbabilityMeasure.coeFn_def, measure_congr he]
  refine (le_liminf_iff (isCoboundedUnder_ge_of_le (x := 1) atTop (by simp))
    (by isBoundedDefault)).2 ?_
  intro r hr
  let H := G ∩ D
  have hH : IsOpen H := hG.inter hD
  have hloc (x : H) : ∃ s ∈ S, x.val ∈ s ∧ s ⊆ H := by
    obtain ⟨s, hs, hsx, hsub⟩ := hbasis x.val x.prop.2 H (hH.mem_nhds x.prop)
    exact ⟨s, hs, mem_of_mem_nhds hsx, hsub⟩
  choose s hsS hxs hsub using hloc
  have hcover : ⋃ x, s x = H := by
    apply Subset.antisymm (iUnion_subset hsub)
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxs ⟨x, hx⟩⟩
  obtain ⟨J, hJ, hcoverJ⟩ := TopologicalSpace.isOpen_iUnion_countable s
    (fun x => hopen _ (hsS x))
  let U := s '' J
  have hU : U.Countable := hJ.image s
  have hUH : ⋃ t ∈ U, t = H := by
    rwa [biUnion_image, hcoverJ]
  have hUne : U.Nonempty := by
    by_contra! he
    have hempty : H = ∅ := by simpa [he] using hUH.symm
    have hGzero : ν G = 0 := by rw [← hsame, ← show H = G ∩ D from rfl, hempty]; simp
    simp [hGzero] at hr
  obtain ⟨e, he⟩ := hU.exists_eq_range hUne
  have hHe : H = ⋃ n : ℕ, e n := by
    rw [← hUH, he]
    simp
  have hlim : Tendsto (fun n => ν (accumulate e n)) atTop (𝓝 (ν H)) := by
    rw [hHe]
    exact (ENNReal.tendsto_toNNReal_iff (by simp) (by simp)).2
      tendsto_measure_iUnion_accumulate
  have hrH : r < ν H := by rwa [hsame]
  obtain ⟨m, hm⟩ := ((tendsto_order.1 hlim).1 r hrH).exists
  let K := (Finset.range (m + 1)).image e
  have hKU : ∀ t ∈ K, t ∈ S := by
    intro t ht
    have htU : t ∈ U := by
      rw [he]
      obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp ht
      exact ⟨n, rfl⟩
    obtain ⟨x, _, rfl⟩ := htU
    exact hsS x
  have hK : ⋃ t ∈ K, t = accumulate e m := by
    simp [K, accumulate_def, Finset.mem_range]
  have hlimK := hS.tendsto_probabilityMeasure_biUnion hKU
    (fun s hs => (hopen s hs).measurableSet) hconv
  rw [hK] at hlimK
  filter_upwards [(tendsto_order.1 hlimK).1 r hm] with n hn
  refine hn.trans_le (ProbabilityMeasure.apply_mono _ ?_)
  exact (iUnion₂_subset fun i _ => subset_iUnion e i).trans
    (hHe ▸ (Set.inter_subset_left : H ⊆ G))

open private fiber_subset_of_mem_nhds from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws
open private residue_lcm_eq from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.JointTaylor

private theorem residueFiber_refinement {x : profiniteIntValue} {W : Set profiniteIntValue}
    (hW : W ∈ 𝓝 x) (m : ℕ+) :
    ∃ q : ℕ+, m.val ∣ q.val ∧ residueFiber q (residueValue q.val x) ⊆ W := by
  obtain ⟨k, hk⟩ := fiber_subset_of_mem_nhds hW
  let q : ℕ+ := ⟨k.val * m.val, Nat.mul_pos (Nat.pos_of_ne_zero k.prop) m.pos⟩
  refine ⟨q, dvd_mul_left _ _, fun z hz => hk ?_⟩
  let : NeZero k.val := ⟨k.prop⟩
  have h : k.val ∣ q.val := dvd_mul_right _ _
  have hcompat (w : profiniteIntValue) :=
    OrdinaryV89.ProfiniteInt.residue_compatible k.val q.val h w
  change OrdinaryV89.ProfiniteInt.residue k.val z = OrdinaryV89.ProfiniteInt.residue k.val x
  rw [← hcompat z, ← hcompat x]
  exact congrArg (ZMod.castHom h _) hz

private theorem residueFiber_inter {q q' : ℕ+} {r : ZMod q.val} {r' : ZMod q'.val}
    {z : profiniteIntValue} (hz : z ∈ residueFiber q r) (hz' : z ∈ residueFiber q' r') :
    let m : ℕ+ := ⟨q.val.lcm q'.val, Nat.lcm_pos q.pos q'.pos⟩
    residueFiber q r ∩ residueFiber q' r' =
      residueFiber m (residueValue m.val z) := by
  dsimp only
  let m : ℕ+ := ⟨q.val.lcm q'.val, Nat.lcm_pos q.pos q'.pos⟩
  ext x
  change ((residueValue q.val x = r) ∧ residueValue q'.val x = r') ↔
    residueValue m.val x = residueValue m.val z
  change residueValue q.val z = r at hz
  change residueValue q'.val z = r' at hz'
  constructor
  · rintro ⟨hx, hx'⟩
    exact residue_lcm_eq (q := ⟨q.val, q.ne_zero⟩) (q' := ⟨q'.val, q'.ne_zero⟩)
      (hx.trans hz.symm) (hx'.trans hz'.symm)
  · intro hx
    have hdown (k : ℕ+) (hk : k.val ∣ m.val) :
        residueValue k.val x = residueValue k.val z := by
      change OrdinaryV89.ProfiniteInt.residue k.val x = OrdinaryV89.ProfiniteInt.residue k.val z
      rw [← OrdinaryV89.ProfiniteInt.residue_compatible _ _ hk x,
        ← OrdinaryV89.ProfiniteInt.residue_compatible _ _ hk z]
      exact congrArg (ZMod.castHom hk _) hx
    exact ⟨(hdown q (Nat.dvd_lcm_left _ _)).trans hz,
      (hdown q' (Nat.dvd_lcm_right _ _)).trans hz'⟩

private theorem targetInterior_full {ι : Type*} [Countable ι]
    (a d : ι → ℕ+) (b : ι → ℤ) :
    (affineCountTarget a d b).toMeasure {x | x.2.1 ∈ Ioo (0 : ℝ) 1}ᶜ = 0 := by
  classical
  let D : Set (MarkedReadings ι) := {x | x.2.1 ∈ Ioo (0 : ℝ) 1}
  have hD : MeasurableSet D := (continuous_snd.fst.isOpen_preimage _ isOpen_Ioo).measurableSet
  have hpos : positionMeasureValue (Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [positionMeasureValue, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    simp
  let : IsProbabilityMeasure positionMeasureValue := ⟨by simp [positionMeasureValue]⟩
  let f (x : (profiniteIntValue × ℝ) × (ℚ → ℝ)) : MarkedReadings ι :=
    (x.1.1, x.1.2, fun i =>
      if residueGate (a i) (b i) (d i) x.1.1 then x.2 ((b i : ℚ) / ((a i).val : ℚ)) else 0)
  change (Measure.map f (residuePositionLawValue.toMeasure.prod
    (Measure.infinitePi (fun _ : ℚ => gaussianReal 0 1)))) Dᶜ = 0
  rw [Measure.map_apply (affineCountTarget_measurable a d b) hD.compl]
  have hf : f ⁻¹' Dᶜ = ((univ ×ˢ (Ioo (0 : ℝ) 1)ᶜ) ×ˢ univ) := by
    ext ⟨⟨z, v⟩, g⟩
    simp [D, f]
  rw [hf]
  change ((haarValue.prod positionMeasureValue).prod (Measure.infinitePi
    (fun _ : ℚ => gaussianReal 0 1))) ((univ ×ˢ (Ioo (0 : ℝ) 1)ᶜ) ×ˢ univ) = 0
  rw [Measure.prod_prod, Measure.prod_prod, hpos, mul_zero, zero_mul]

private theorem cellGaussian_null_of_target {ι : Type*} [Countable ι]
    (a d : ι → ℕ+) (b : ι → ℤ) (q : ℕ+) (hd : ∀ i, (d i).val ∣ q.val)
    (r : ZMod q.val) {T : Set (ι → ℝ)}
    (hnull : ((affineCountTarget a d b).toMeasure.map (fun x => x.2.2)) (frontier T) = 0) :
    (cellGaussianLaw a d b q hd r).toMeasure (frontier T) = 0 := by
  have hT : MeasurableSet (frontier T) := isClosed_frontier.measurableSet
  have hf : Measurable (fun x : MarkedReadings ι => x.2.2) := measurable_snd.comp measurable_snd
  rw [Measure.map_apply hf hT] at hnull
  have hsub : residueFiber q r ×ˢ (Ioo (0 : ℝ) 1 ×ˢ frontier T) ⊆
      (fun x : MarkedReadings ι => x.2.2) ⁻¹' frontier T := fun _ hx => hx.2.2
  have hz := measure_mono_null hsub hnull
  have hmass := targetRectangle_real a d b q hd r (l := 0) (u := 1)
    (by norm_num) (by norm_num) le_rfl (frontier T) hT
  rw [measureReal_def, hz, ENNReal.toReal_zero] at hmass
  have hp : 0 < ((1 - 0) / (q.val : ℝ)) := by positivity
  have hz' := (mul_eq_zero.mp hmass.symm).resolve_left hp.ne'
  exact ((ENNReal.toReal_eq_zero_iff _).mp hz').resolve_right (measure_ne_top _ _)

private theorem finiteAffineCountConvergence {ι : Type*} [Fintype ι]
    (a c d : ι → ℕ+) (b : ι → ℤ) :
    Tendsto (fun j : ℕ => affineCountLaw a c d b ⟨j + 1, Nat.succ_pos j⟩)
      atTop (𝓝 (affineCountTarget a d b)) := by
  classical
  let ν := affineCountTarget a d b
  let νobs := ν.toMeasure.map (fun x => x.2.2)
  let D : Set (MarkedReadings ι) := {x | x.2.1 ∈ Ioo (0 : ℝ) 1}
  let S : Set (Set (MarkedReadings ι)) := {R | ∃ (q : ℕ+) (r : ZMod q.val) (l u : ℝ)
      (T : Set (ι → ℝ)), (∀ i, (d i).val ∣ q.val) ∧
      0 < l ∧ l < u ∧ u ≤ 1 ∧ IsOpen T ∧ νobs (frontier T) = 0 ∧
      R = residueFiber q r ×ˢ (Ioo l u ×ˢ T)}
  have hπ : IsPiSystem S := by
    rintro _ ⟨q, r, l, u, T, hd, hl, hlu, hu, hT, hnull, rfl⟩
      _ ⟨q', r', l', u', T', hd', hl', hlu', hu', hT', hnull', rfl⟩
      ⟨x, hx, hx'⟩
    let m : ℕ+ := ⟨q.val.lcm q'.val, Nat.lcm_pos q.pos q'.pos⟩
    have hxpos : x.2.1 ∈ Ioo (max l l') (min u u') :=
      ⟨max_lt_iff.mpr ⟨hx.2.1.1, hx'.2.1.1⟩, lt_min_iff.mpr ⟨hx.2.1.2, hx'.2.1.2⟩⟩
    refine ⟨m, residueValue m.val x.1, max l l', min u u', T ∩ T',
      fun i => (hd i).trans (Nat.dvd_lcm_left _ _),
      hl.trans_le (le_max_left _ _), hxpos.1.trans hxpos.2, (min_le_left _ _).trans hu,
      hT.inter hT', null_frontier_inter hnull hnull', ?_⟩
    rw [prod_inter_prod, residueFiber_inter hx.1 hx'.1, prod_inter_prod, Ioo_inter_Ioo]
  have hD : IsOpen D := continuous_snd.fst.isOpen_preimage _ isOpen_Ioo
  refine weakLimit_of_basis_on_support _ ν S hπ ?_ D hD (targetInterior_full a d b) ?_ ?_
  · rintro _ ⟨q, r, l, u, T, _, _, _, _, hT, _, rfl⟩
    exact (residueFiber_clopen q r).isOpen.prod (isOpen_Ioo.prod hT)
  · intro x hx W hW
    obtain ⟨V, hV, W', hW', hVW⟩ := mem_nhds_prod_iff.mp hW
    obtain ⟨U, hU, O, hO, hUO⟩ := mem_nhds_prod_iff.mp hW'
    let m : ℕ+ := ⟨∏ i, (d i).val, Finset.prod_pos fun i _ => (d i).pos⟩
    obtain ⟨q, hmq, hq⟩ := residueFiber_refinement hV m
    have hdm (i : ι) : (d i).val ∣ m.val := Finset.dvd_prod_of_mem
      (fun i => (d i).val) (Finset.mem_univ i)
    obtain ⟨l, u, hxu, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hU (Ioo_mem_nhds hx.1 hx.2))
    obtain ⟨l', hll', hlx⟩ := exists_between hxu.1
    have hlow : 0 < l' := ((hsub ⟨hll', hlx.trans hxu.2⟩).2).1
    have hu : u ≤ 1 := by
      by_contra! hu
      obtain ⟨y, hylo, hyhi⟩ := exists_between hu
      exact (not_lt_of_ge hylo.le) (hsub ⟨hxu.1.trans (hx.2.trans hylo), hyhi⟩).2.2
    obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.mp hO
    obtain ⟨δ, hδ, hbdry⟩ := exists_null_frontier_thickening νobs {x.2.2} hε
    rw [Metric.thickening_singleton] at hbdry
    refine ⟨_, ⟨q, residueValue q.val x.1, l', u, Metric.ball x.2.2 δ,
      fun i => (hdm i).trans hmq, hlow, hlx.trans hxu.2, hu,
      Metric.isOpen_ball, hbdry, rfl⟩, ?_, ?_⟩
    · rw [nhds_prod_eq, nhds_prod_eq]
      exact Filter.prod_mem_prod ((residueFiber_clopen _ _).isOpen.mem_nhds rfl)
        (Filter.prod_mem_prod (Ioo_mem_nhds hlx hxu.2) (Metric.ball_mem_nhds _ hδ.1))
    · exact (prod_mono hq ((prod_mono
        (fun _ h => (hsub ⟨hll'.trans h.1, h.2⟩).1)
        ((Metric.ball_subset_ball hδ.2.le).trans hεO)).trans hUO)).trans hVW
  · rintro _ ⟨q, r, l, u, T, hd, hl, hlu, hu, hT, hnull, rfl⟩
    have hc := affineCell_mass_convergence a c d b q hd r hl hlu hu T hT.measurableSet
      (cellGaussian_null_of_target a d b q hd r hnull)
    apply NNReal.tendsto_coe.mp
    let R := residueFiber q r ×ˢ (Ioo l u ×ˢ T)
    change Tendsto (fun j : ℕ => ((affineCountLaw a c d b ⟨j + 1, Nat.succ_pos j⟩) R : ℝ))
      atTop (𝓝 (ν R : ℝ))
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn, show ν = affineCountTarget a d b from rfl,
      targetRectangle_real a d b q hd r hl.le hlu.le hu T hT.measurableSet]
    apply hc.congr'
    exact Filter.Eventually.of_forall fun j =>
      (empiricalRectangle_real a c d b q r (Ioo l u) measurableSet_Ioo T hT.measurableSet
        (⟨j + 1, Nat.succ_pos j⟩ : ℕ+)).symm.trans
        (ProbabilityMeasure.measureReal_eq_coe_coeFn _ R)


private theorem probabilityMap_comp {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (μ : ProbabilityMeasure A)
    {f : A → B} {g : B → C} (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hg hf]

private def restrictReadings {ι : Type*} (H : Finset ι) (x : MarkedReadings ι) :
    MarkedReadings H := (x.1, x.2.1, H.restrict x.2.2)

private theorem continuous_restrictReadings {ι : Type*} (H : Finset ι) :
    Continuous (restrictReadings H) :=
  continuous_fst.prodMk (continuous_snd.fst.prodMk
    ((Finset.continuous_restrict H).comp continuous_snd.snd))

private theorem affineCountLaw_restrict {ι : Type*} [Countable ι] (a c d : ι → ℕ+) (b : ι → ℤ)
    (N : ℕ+) (H : Finset ι) :
    (affineCountLaw a c d b N).map (restrictReadings H) =
      affineCountLaw (a ∘ Subtype.val) (c ∘ Subtype.val) (d ∘ Subtype.val)
        (b ∘ Subtype.val) N := by
  unfold affineCountLaw
  exact probabilityMap_comp _ (measurable_of_countable _) (continuous_restrictReadings H).measurable

private theorem affineCountTarget_restrict {ι : Type*} [Countable ι]
    (a d : ι → ℕ+) (b : ι → ℤ) (H : Finset ι) :
    (affineCountTarget a d b).map (restrictReadings H) =
      affineCountTarget (a ∘ Subtype.val) (d ∘ Subtype.val) (b ∘ Subtype.val) := by
  unfold affineCountTarget
  exact probabilityMap_comp _ (affineCountTarget_measurable a d b)
    (continuous_restrictReadings H).measurable

private def markedCoordinate {ι : Type*} : Option ι → Type
  | none => profiniteIntValue × ℝ
  | some _ => ℝ

private instance {ι : Type*} (i : Option ι) : TopologicalSpace (markedCoordinate i) := by
  cases i <;> unfold markedCoordinate <;> infer_instance

private instance {ι : Type*} (i : Option ι) : MeasurableSpace (markedCoordinate i) := by
  cases i <;> unfold markedCoordinate <;> infer_instance

private instance {ι : Type*} (i : Option ι) : PolishSpace (markedCoordinate i) := by
  cases i with
  | none => exact inferInstanceAs (PolishSpace (profiniteIntValue × ℝ))
  | some _ => exact inferInstanceAs (PolishSpace ℝ)

private instance {ι : Type*} (i : Option ι) : BorelSpace (markedCoordinate i) := by
  cases i with
  | none => exact inferInstanceAs (BorelSpace (profiniteIntValue × ℝ))
  | some _ => exact inferInstanceAs (BorelSpace ℝ)

private def packReadings {ι : Type*} (x : MarkedReadings ι) :
    (i : Option ι) → markedCoordinate i
  | none => (x.1, x.2.1)
  | some i => x.2.2 i

private theorem continuous_packReadings {ι : Type*} :
    Continuous (packReadings (ι := ι)) := by
  apply continuous_pi
  intro i
  cases i with
  | none => exact continuous_fst.prodMk continuous_snd.fst
  | some i => exact (continuous_apply i).comp continuous_snd.snd

private def unpackReadings {ι : Type*} (x : (i : Option ι) → markedCoordinate i) :
    MarkedReadings ι :=
  ((x none).1, (x none).2, fun i => x (some i))

private theorem continuous_unpackReadings {ι : Type*} :
    Continuous (unpackReadings (ι := ι)) := by
  exact (continuous_fst.comp (continuous_apply none)).prodMk
    ((continuous_snd.comp (continuous_apply none)).prodMk
      (continuous_pi fun i => continuous_apply (some i)))

private theorem weakLimit_of_finiteReadings {ι : Type*} [Countable ι]
    (μ : ℕ → ProbabilityMeasure (MarkedReadings ι)) (ν : ProbabilityMeasure (MarkedReadings ι))
    (h : ∀ H : Finset ι, Tendsto (fun n => (μ n).map (restrictReadings H))
      atTop (𝓝 (ν.map (restrictReadings H)))) :
    Tendsto μ atTop (𝓝 ν) := by
  classical
  let μ' := fun n => (μ n).map packReadings
  let ν' := ν.map packReadings
  have h' : Tendsto μ' atTop (𝓝 ν') := by
    apply (ShiftLimits.weakConverges_pi_iff_finiteMarginals μ' ν').mpr
    intro H
    let K : Finset ι := H.biUnion fun i => match i with
      | none => ∅
      | some i => {i}
    have hK (i : ι) (hi : some i ∈ H) : i ∈ K :=
      Finset.mem_biUnion.mpr ⟨some i, hi, Finset.mem_singleton_self i⟩
    let project (x : MarkedReadings K) (i : H) : markedCoordinate i.val :=
      match hi : i.val with
      | none => (x.1, x.2.1)
      | some j => x.2.2 ⟨j, hK j (hi ▸ i.prop)⟩
    have hp : Continuous project := by
      apply continuous_pi
      intro i
      rcases i with ⟨i, hi⟩
      cases i with
      | none => exact continuous_fst.prodMk continuous_snd.fst
      | some i => exact (continuous_apply (⟨i, hK i hi⟩ : K)).comp continuous_snd.snd
    have he (m : ProbabilityMeasure (MarkedReadings ι)) :
        ((m.map packReadings).map H.restrict) =
          (m.map (restrictReadings K)).map project := by
      rw [probabilityMap_comp _ continuous_packReadings.measurable
          (Finset.measurable_restrict H),
        probabilityMap_comp _ (continuous_restrictReadings K).measurable hp.measurable]
      congr 1
      funext x i
      rcases i with ⟨i, hi⟩
      cases i <;> rfl
    change Tendsto (fun n => ((μ n).map packReadings).map H.restrict) atTop
      (𝓝 ((ν.map packReadings).map H.restrict))
    simp only [he]
    exact (ProbabilityMeasure.continuous_map hp).continuousAt.tendsto.comp (h K)
  have he (m : ProbabilityMeasure (MarkedReadings ι)) :
      (m.map packReadings).map unpackReadings = m := by
    rw [probabilityMap_comp _ continuous_packReadings.measurable
      continuous_unpackReadings.measurable]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    have hid : unpackReadings ∘ packReadings = (id : MarkedReadings ι → _) := by
      funext x
      exact Prod.ext rfl (Prod.ext rfl (funext fun _ => rfl))
    rw [hid, Measure.map_id]
  simpa only [Function.comp_def, μ', ν', he] using
    (ProbabilityMeasure.continuous_map continuous_unpackReadings).continuousAt.tendsto.comp h'

theorem affineCountConvergence : affineCountConvergenceStatement := by
  intro ι _ a c d b
  refine weakLimit_of_finiteReadings
    (fun j : ℕ => affineCountLaw a c d b ⟨j + 1, Nat.succ_pos j⟩)
    (affineCountTarget a d b) ?_
  intro H
  have hh := finiteAffineCountConvergence (a ∘ (Subtype.val : H → ι)) (c ∘ Subtype.val)
    (d ∘ Subtype.val) (b ∘ Subtype.val)
  rw [affineCountTarget_restrict]
  exact hh.congr' (Filter.Eventually.of_forall fun j =>
    (affineCountLaw_restrict a c d b ⟨j + 1, Nat.succ_pos j⟩ H).symm)

/-- The same joint convergence along any sequence of positive cutoffs tending to infinity. -/
theorem affineCountConvergenceAlong {ι : Type*} [Countable ι]
    (a c d : ι → ℕ+) (b : ι → ℤ) (N : ℕ → ℕ+)
    (hN : Tendsto (fun j => (N j).val) atTop atTop) :
    Tendsto (fun j => affineCountLaw a c d b (N j)) atTop (𝓝 (affineCountTarget a d b)) := by
  have hpred : Tendsto (fun j => (N j).val - 1) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro k
    apply eventually_atTop.mp
    filter_upwards [hN.eventually_ge_atTop (k + 1)] with j hj
    omega
  have h := (affineCountConvergence a c d b).comp hpred
  apply h.congr'
  refine Filter.Eventually.of_forall fun j => ?_
  have he : (⟨(N j).val - 1 + 1, by omega⟩ : ℕ+) = N j :=
    Subtype.ext (Nat.sub_add_cancel (N j).pos)
  simp only [Function.comp_apply, he]

private def openingSlope (i : Fin 3) : ℕ+ := if i = 2 then 2 else 1
private def openingIntercept (i : Fin 3) : ℤ := if i = 2 then 1 else 0
private def openingDenominator (i : Fin 3) : ℕ+ := if i = 1 then 2 else 1

private def openingProjection (x : MarkedReadings (Fin 3)) : ℝ × ℝ × ℝ :=
  (x.2.2 0, x.2.2 1, x.2.2 2)

private theorem continuous_openingProjection : Continuous openingProjection :=
  ((continuous_apply 0).comp continuous_snd.snd).prodMk
    (((continuous_apply 1).comp continuous_snd.snd).prodMk
      ((continuous_apply 2).comp continuous_snd.snd))

private theorem oneScaleReading (N n : ℕ) :
    ScaleReadingsSpec.signedScaleReading 0 1 1 (centeredOmega N) (n : ℤ) =
      centeredOmega N n := by
  by_cases hn : n = 0
  · simp [hn, ScaleReadingsSpec.signedScaleReading, CoreSpec.signedExtension,
      CountRowsSpec.centeredOmega, centeredOmega]
  have he : ScaleReadingsSpec.scaleReading 1 1 (centeredOmega N) n = centeredOmega N n := by
    simpa using scaleReading_eq (centeredOmega N) 1 1 n
  simp [ScaleReadingsSpec.signedScaleReading, CoreSpec.signedExtension, hn, he]

private theorem halfScaleReading (N n : ℕ) :
    ScaleReadingsSpec.signedScaleReading 0 1 2 (centeredOmega N) (n : ℤ) =
      if 2 ∣ n then centeredOmega N (n / 2) else 0 := by
  by_cases hn : n = 0
  · simp [hn, ScaleReadingsSpec.signedScaleReading, CoreSpec.signedExtension,
      CountRowsSpec.centeredOmega, centeredOmega]
  have he : ScaleReadingsSpec.scaleReading 1 2 (centeredOmega N) n =
      if 2 ∣ n then centeredOmega N (n / 2) else 0 := by
    simpa using scaleReading_eq (centeredOmega N) 1 2 n
  simp [ScaleReadingsSpec.signedScaleReading, CoreSpec.signedExtension, hn, he]

private theorem openingEmpirical_projection (N : ℕ+) :
    (affineCountLaw openingSlope (fun _ => 1) openingDenominator openingIntercept N).map
      openingProjection = openingGaussianLaw N := by
  unfold affineCountLaw openingGaussianLaw
  rw [probabilityMap_comp _ (measurable_of_countable _) continuous_openingProjection.measurable]
  congr 1
  funext n
  have harg : (2 : ℤ) * n + 1 = ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
  change (originalCount (openingSlope 0) 1 (openingDenominator 0) (openingIntercept 0) N.val n,
    originalCount (openingSlope 1) 1 (openingDenominator 1) (openingIntercept 1) N.val n,
    originalCount (openingSlope 2) 1 (openingDenominator 2) (openingIntercept 2) N.val n) = _
  norm_num [openingSlope, openingDenominator, openingIntercept, originalCount]
  simp only [harg, oneScaleReading, halfScaleReading, and_self]

open scoped Classical in
private def openingTargetFunction (x : profiniteIntValue × (ℚ → ℝ)) : ℝ × ℝ × ℝ :=
  (x.2 0, if residueValue 2 x.1 = 0 then x.2 0 else 0, x.2 (1 / 2))

private theorem measurable_openingTargetFunction : Measurable openingTargetFunction := by
  have h : MeasurableSet {x : profiniteIntValue × (ℚ → ℝ) | residueValue 2 x.1 = 0} :=
    ((residueFiber_clopen 2 0).isOpen.preimage continuous_fst).measurableSet
  exact ((measurable_pi_apply 0).comp measurable_snd).prodMk
    ((Measurable.ite h ((measurable_pi_apply 0).comp measurable_snd) measurable_const).prodMk
      ((measurable_pi_apply (1 / 2)).comp measurable_snd))

private theorem oneResidueGate (a : ℕ+) (b : ℤ) (z : profiniteIntValue) :
    residueGate a b 1 z := by
  change (a.val : ZMod 1) * residueValue 1 z + (b : ZMod 1) = 0
  exact Subsingleton.elim _ _

private theorem openingTarget_projection :
    (affineCountTarget openingSlope openingDenominator openingIntercept).map
      openingProjection = openingGaussianTarget := by
  classical
  let f (x : (profiniteIntValue × ℝ) × (ℚ → ℝ)) : MarkedReadings (Fin 3) :=
    (x.1.1, x.1.2, fun i =>
      if residueGate (openingSlope i) (openingIntercept i) (openingDenominator i) x.1.1
      then x.2 ((openingIntercept i : ℚ) / ((openingSlope i).val : ℚ)) else 0)
  let forget (x : (profiniteIntValue × ℝ) × (ℚ → ℝ)) := (x.1.1, x.2)
  let G := Measure.infinitePi (fun _ : ℚ => gaussianReal 0 1)
  have hm : Measurable forget := measurable_fst.fst.prodMk measurable_snd
  have hforget : (residuePositionLawValue.toMeasure.prod G).map forget = haarValue.prod G := by
    let : IsProbabilityMeasure positionMeasureValue := ⟨by simp [positionMeasureValue]⟩
    change ((haarValue.prod positionMeasureValue).prod G).map
      (Prod.map Prod.fst id) = _
    rw [← Measure.map_prod_map _ _ measurable_fst measurable_id, Measure.map_id,
      Measure.map_fst_prod, measure_univ, one_smul]
  apply ProbabilityMeasure.toMeasure_injective
  change Measure.map openingProjection (Measure.map f (residuePositionLawValue.toMeasure.prod G)) =
    Measure.map openingTargetFunction (haarValue.prod G)
  rw [Measure.map_map continuous_openingProjection.measurable (affineCountTarget_measurable _ _ _),
    ← hforget, Measure.map_map measurable_openingTargetFunction hm]
  congr 1
  funext x
  have hg : residueGate 1 0 2 x.1.1 ↔ residueValue 2 x.1.1 = 0 := by
    change (1 : ZMod 2) * residueValue 2 x.1.1 + 0 = 0 ↔ residueValue 2 x.1.1 = 0
    simp
  norm_num [Function.comp_apply, openingProjection, f, forget, openingTargetFunction,
    openingSlope, openingDenominator, openingIntercept, oneResidueGate, hg]

theorem openingGaussianConvergence : openingGaussianConvergenceStatement := by
  have h := affineCountConvergence openingSlope (fun _ => 1) openingDenominator openingIntercept
  have hm := (ProbabilityMeasure.continuous_map continuous_openingProjection).continuousAt.tendsto.comp h
  change Tendsto (fun j : ℕ =>
    (affineCountLaw openingSlope (fun _ => 1) openingDenominator openingIntercept
      ⟨j + 1, Nat.succ_pos j⟩).map openingProjection)
    atTop (𝓝 ((affineCountTarget openingSlope openingDenominator openingIntercept).map
      openingProjection)) at hm
  rw [openingTarget_projection] at hm
  exact hm.congr' (Filter.Eventually.of_forall fun j =>
    openingEmpirical_projection ⟨j + 1, Nat.succ_pos j⟩)

end

end ArithmeticShiftLaws
