import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.CentredLimits
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecords
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineActions
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineCubeNorm
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineMarked
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped BigOperators BoundedContinuousFunction ComplexConjugate Topology

namespace ShiftLimits.Mixing.CentredLimits

open OrdinaryV89 (blockGowers blockInterval prefixIndices zeroExtend)
open OrdinaryV89.AffineRecords
open OrdinaryV89.AffineFieldsSpec (shiftAt)
open OrdinaryV89.AffineModelSpec (compactLaw)
open OrdinaryV89.CodingModelSpec (Cutoff PrefixData)
open VaryingRecordsSpec (Model Realizes factorsOfPhases rowLaw)
open CentredLimitsSpec

open private shiftAt_val from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace
open private mem_blockInterval from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineMarked
open private uniformOn_finset_eq from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineActions

noncomputable section

variable {k : ℕ} {hk : 2 ≤ k}

private def first (hk : 2 ≤ k) : Fin k := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hk⟩

private def unphased (j : Fin k) (i : ℤ) (y : Record k) : ℂ :=
  conj (y.2.2.1 j : ℂ) * shiftedReading j i y

private theorem conj_mul_phase (ζ : Circle) : conj (ζ : ℂ) * (ζ : ℂ) = 1 := by
  rw [mul_comm, Complex.mul_conj', Circle.norm_coe]
  norm_num

private theorem continuous_unphased (j : Fin k) (i : ℤ) :
    Continuous (unphased j i) := by
  apply (Complex.continuous_conj.comp (continuous_subtype_val.comp
    ((continuous_apply j).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))).mul
  exact continuous_subtype_val.comp ((continuous_apply i).comp
    ((continuous_apply (1 : ℕ+)).comp ((continuous_apply j).comp
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))))

private theorem unphased_sample (a : Fin k → Phase) (N : ℝ) (n : ℕ)
    (ζ : Phases k) (j : Fin k) (i : ℤ) :
    unphased j i (sample (factorsOfPhases hk a) N n ζ) =
      (a j).zeroExtend ((n : ℤ) + i) := by
  change conj (ζ j : ℂ) *
    ((ζ j : ℂ) * conj (a j 1 : ℂ) * (a j).zeroExtend (1 * (n : ℤ) + i)) = _
  simp only [Phase.one_apply, Circle.coe_one, map_one, mul_one, one_mul]
  rw [← mul_assoc, conj_mul_phase, one_mul]

private def correlationTest (hk : 2 ≤ k) (h : Fin k → ℤ) (μ : ℂ) (y : Record k) : ℂ :=
  (unphased (first hk) (h (first hk)) y - μ) / 2 *
    ∏ j ∈ Finset.univ.erase (first hk), unphased j (h j) y

private theorem continuous_correlationTest (hk : 2 ≤ k) (h : Fin k → ℤ) :
    Continuous (fun p : ℂ × Record k => correlationTest hk h p.1 p.2) := by
  unfold correlationTest
  exact (((continuous_unphased _ _).comp continuous_snd).sub continuous_fst).div_const 2 |>.mul
    (continuous_finsetProd _ fun j _ => (continuous_unphased j (h j)).comp continuous_snd)

private def shortTest (hk : 2 ≤ k) (m : ℕ) (μ : ℂ) (y : Record k) : ℝ :=
  blockGowers k m (fun i => (unphased (first hk) i y - μ) / 2)

private theorem continuous_shortTest (hk : 2 ≤ k) (m : ℕ) :
    Continuous (fun p : ℂ × Record k => shortTest hk m p.1 p.2) := by
  apply (OrdinaryV89.AffineCubeNorm.intervalSeminorm (blockInterval m)
    (show 0 < k by omega)).1.2.2.2.2.comp
  exact continuous_pi fun i =>
    (((continuous_unphased _ i).comp continuous_snd).sub continuous_fst).div_const 2

private theorem shifted_centre (M : Model k hk) (μ : ℂ) (j : Fin k)
    (i : ℤ) (y : PositiveRecord k) :
    CentredSpec.originalReading μ j (shiftAt M i y) =
      (y.val.2.2.1 j : ℂ) *
        (if j.val = 0 then (unphased j i y.val - μ) / 2 else unphased j i y.val) := by
  have hr : centralReading j (shiftAt M i y).val = shiftedReading j i y.val := by
    rw [shiftAt_val]
    simp [centralReading, shiftedReading, shiftBy]
  have hp : (shiftAt M i y).val.2.2.1 j = y.val.2.2.1 j := by rw [shiftAt_val]; rfl
  have hz := conj_mul_phase (y.val.2.2.1 j)
  have he : (y.val.2.2.1 j : ℂ) * unphased j i y.val = shiftedReading j i y.val := by
    unfold unphased
    rw [← mul_assoc, mul_comm _ (conj _), hz, one_mul]
  unfold CentredSpec.originalReading CentredSpec.centreValue
  rw [hp, hr]
  by_cases hj : j.val = 0
  · simp only [hj, ite_true]
    rw [← mul_div_assoc, mul_sub, he, mul_comm μ]
  · simp only [hj, ite_false, he]

private theorem continuous_section {E : Type*} [TopologicalSpace E]
    {f : ℂ → Record k → E} (hf : Continuous (fun p : ℂ × Record k => f p.1 p.2)) (μ : ℂ) :
    Continuous (f μ) :=
  hf.comp ((continuous_const (y := μ)).prodMk continuous_id)

private theorem correlation_as_test (M : Model k hk) (μ : ℂ) (h : Fin k → ℤ) :
    CentredSpec.correlation M μ h =
      ∫ y, correlationTest hk h μ y ∂compactLaw M ⟨1 / 4, by norm_num⟩ := by
  have hc := continuous_section (f := correlationTest hk h) (continuous_correlationTest hk h) μ
  rw [compactLaw, integral_map measurable_subtype_coe.aemeasurable
    hc.measurable.aestronglyMeasurable]
  unfold CentredSpec.correlation PrefixData.expectation
  apply integral_congr_ae
  filter_upwards with y
  simp_rw [shifted_centre, ← mul_assoc, conj_mul_phase, one_mul]
  unfold correlationTest
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (first hk))]
  simp only [first, ite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hne := (Finset.mem_erase.mp hj).1
  have hj₀ : j.val ≠ 0 := fun e => hne (Fin.ext e)
  simp [hj₀]

private theorem short_as_test (M : Model k hk) (μ : ℂ) (B : ℕ)
    (hB : OrdinaryV89.AffinePredictionSpec.AdmissibleB B) (m : ℕ) :
    CentredSpec.shortNormMean M μ B hB m =
      ∫ y, shortTest hk m μ y ∂compactLaw M ⟨B, by have := hB.1; positivity⟩ := by
  have hc := continuous_section (f := shortTest hk m) (continuous_shortTest hk m) μ
  rw [compactLaw, integral_map measurable_subtype_coe.aemeasurable
    hc.measurable.aestronglyMeasurable]
  unfold CentredSpec.shortNormMean PrefixData.expectation
  apply integral_congr_ae
  filter_upwards with y
  simp only [shifted_centre, ite_true]
  exact OrdinaryV89.AffineCubeNorm.intervalUnitPhase _ _ _ (by omega) (Circle.norm_coe _)


private theorem integral_sample_prefix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (v : Factors k) (N t : ℝ) (L : ℕ) (hL : 4 * t * N = L)
    (f : Record k → E) (hf : Continuous f) (g : ℕ → E)
    (hg : ∀ n ∈ Finset.Icc 1 L, ∀ ζ, f (sample v N n ζ) = g n) :
    ∫ y, f y ∂finiteLaw v N t = (L : ℝ)⁻¹ • ∑ n ∈ Finset.Icc 1 L, g n := by
  classical
  let S := Finset.Icc 1 L
  have hs : prefixIndices (4 * t * N) = S := by
    simp [hL, prefixIndices, LocalUniformity.initialSegment, S]
  have hm := OrdinaryV89.AffineRecords.measurable_sample v N
  unfold finiteLaw
  rw [hs, integral_map hm.aemeasurable hf.measurable.aestronglyMeasurable]
  let F : Record k →ᵇ E := BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩
  have hi : Integrable (fun p : ℕ × Phases k => f (sample v N p.1 p.2))
      ((ProbabilityTheory.uniformOn (S : Set ℕ)).prod (phaseLaw k)) :=
    .of_bound ((hf.measurable.comp hm).aestronglyMeasurable)
      ‖F‖ (ae_of_all _ fun p => F.norm_coe_le_norm _)
  rw [integral_prod _ hi, uniformOn_finset_eq, integral_smul_measure, integral_finsetSum_measure]
  · rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    congr 1
    · simp [S, Nat.card_Icc]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [integral_dirac]
      exact integral_eq_const (ae_of_all _ (hg n hn))
  · intro n hn
    exact integrable_dirac (by simp)

private theorem moving_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (ν : ℕ → Measure (Record k)) (ν₀ : Measure (Record k))
    (hν : ∀ᶠ l in atTop, IsProbabilityMeasure (ν l))
    (f : ℂ → Record k → E) (hf : Continuous (fun p : ℂ × Record k => f p.1 p.2))
    {c : ℕ → ℂ} {μ : ℂ} (hc : Tendsto c atTop (𝓝 μ))
    (hfixed : Tendsto (fun l => ∫ y, f μ y ∂ν l) atTop (𝓝 (∫ y, f μ y ∂ν₀))) :
    Tendsto (fun l => ∫ y, f (c l) y ∂ν l) atTop (𝓝 (∫ y, f μ y ∂ν₀)) := by
  have hu : TendstoUniformly (fun l => f (c l)) (f μ) atTop :=
    fun u hu => hc.eventually ((Continuous.tendstoUniformly f hf μ) u hu)
  rw [Metric.tendsto_nhds] at hfixed ⊢
  intro ε hε
  filter_upwards [hν, (Metric.tendstoUniformly_iff.mp hu) (ε / 2) (by positivity),
    hfixed (ε / 2) (by positivity)] with l hprob hclose hlimit
  let :=  hprob
  have hint (w : ℂ) : Integrable (f w) (ν l) :=
    (BoundedContinuousFunction.mkOfCompact ⟨f w, continuous_section hf w⟩).integrable _
  have hb : dist (∫ y, f (c l) y ∂ν l) (∫ y, f μ y ∂ν l) ≤ ε / 2 := by
    rw [dist_eq_norm, ← integral_sub (hint (c l)) (hint μ)]
    simpa using (norm_integral_le_of_norm_le_const
      (ae_of_all (ν l) fun y => (show ‖f (c l) y - f μ y‖ ≤ ε / 2 by
        rw [← dist_eq_norm, dist_comm]
        exact (hclose y).le)))
  exact (dist_triangle _ (∫ y, f μ y ∂ν l) _).trans_lt (by linarith)

private theorem complex_test_limit (M : Model k hk) (v : ℕ → Factors k) (N : ℕ → ℕ)
    (hM : Realizes M v N) (t : Cutoff) (f : Record k → ℂ) (hf : Continuous f)
    (hν : ∀ᶠ l in atTop, IsProbabilityMeasure (rowLaw v N l t.val)) :
    Tendsto (fun l => ∫ y, f y ∂rowLaw v N l t.val) atTop
      (𝓝 (∫ y, f y ∂compactLaw M t)) := by
  let R : Record k →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun y => (f y).re, Complex.continuous_re.comp hf⟩
  let I : Record k →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun y => (f y).im, Complex.continuous_im.comp hf⟩
  let F : Record k →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩
  have hR := hM.2.2 t R
  have hI := hM.2.2 t I
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hR).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hI).mul_const Complex.I)
  let :=  M.prefixModel.toPrefixData.probability t
  let : IsProbabilityMeasure (compactLaw M t) :=
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance
  have he (ν : Measure (Record k)) [IsProbabilityMeasure ν] :
      (↑(∫ y, R y ∂ν) : ℂ) + ↑(∫ y, I y ∂ν) * Complex.I = ∫ y, f y ∂ν := by
    change (↑(∫ y, (f y).re ∂ν) : ℂ) + ↑(∫ y, (f y).im ∂ν) * Complex.I = _
    have hi : Integrable f ν := F.integrable ν
    change (↑(∫ y, RCLike.re (f y) ∂ν) : ℂ) + ↑(∫ y, RCLike.im (f y) ∂ν) * Complex.I = _
    rw [integral_re hi, integral_im hi]
    exact Complex.re_add_im _
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [hν] with l hl
  let :=  hl
  exact he _

private theorem correlation_sample (a : Fin k → Phase) (N : ℝ) (n : ℕ) (hn : 0 < n)
    (ζ : Phases k) (h : Fin k → ℤ) (h₀ : h (first hk) = 0) (μ : ℂ) :
    correlationTest hk h μ (sample (factorsOfPhases hk a) N n ζ) =
      ((a (first hk) n : ℂ) - μ) / 2 *
        ∏ j ∈ Finset.univ.erase (first hk), (a j).zeroExtend ((n : ℤ) + h j) := by
  unfold correlationTest
  simp_rw [unphased_sample, h₀, add_zero]
  congr 3
  exact OrdinaryV89.zeroExtend_positive _ _ (by exact_mod_cast hn)

private theorem short_sample (a : Fin k → Phase) (N : ℝ) (n : ℕ) (hn : 0 < n)
    (ζ : Phases k) (m : ℕ) (μ : ℂ) :
    shortTest hk m μ (sample (factorsOfPhases hk a) N n ζ) =
      OrdinaryV89.A k m (fun t => (a (first hk) t : ℂ) - μ) n / 2 := by
  let b : ℤ → ℂ := fun i => zeroExtend (fun t => (a (first hk) t : ℂ) - μ) ((n : ℤ) + i)
  have laws := OrdinaryV89.AffineCubeNorm.intervalSeminorm (blockInterval m) (show 0 < k by omega)
  unfold shortTest OrdinaryV89.A blockGowers
  calc
    _ = LocalUniformity.CubeSpec.intervalGowers k (blockInterval m) ((2 : ℂ)⁻¹ • b) := by
      apply laws.2
      intro i hi
      have hin := (mem_blockInterval.mp hi).1
      have hp : 0 < (n : ℤ) + i := by omega
      rw [unphased_sample]
      simp [Phase.zeroExtend, OrdinaryV89.zeroExtend_positive _ _ hp, b, Pi.smul_apply,
        smul_eq_mul, div_eq_inv_mul, Phase.toArithmeticSequence]
    _ = _ := by rw [laws.1.2.2.1]; norm_num [div_eq_inv_mul, b]

theorem centred_limits : centredLimitsStatement := by
  intro k hk a N M h μ γ _ _ h₀ hM hμ hγ _
  let v := fun l => factorsOfPhases hk (a l)
  let c := fun l => firstMean hk (N l) (a l)
  let t : Cutoff := ⟨1 / 4, by norm_num⟩
  have ht (l : ℕ) : 4 * t.val * (N l : ℝ) = N l := by norm_num [t]
  have probability (s : Cutoff) (L : ℕ → ℕ)
      (hs : ∀ l, 4 * s.val * (N l : ℝ) = L l)
      (hL : ∀ l, 0 < L l) (l : ℕ) : IsProbabilityMeasure (rowLaw v N l s.val) :=
    OrdinaryV89.AffineRecords.finiteLaw_probability _ _ _ s.property (by
      rw [hs l]
      exact_mod_cast hL l)
  have hprob : ∀ᶠ l in atTop, IsProbabilityMeasure (rowLaw v N l t.val) := Eventually.of_forall (probability t N ht hM.1)
  have hc := continuous_correlationTest hk h
  have hcLimit := moving_test (fun l => rowLaw v N l t.val) (compactLaw M t)
    hprob (correlationTest hk h) hc hμ
    (complex_test_limit M v N hM t _ (continuous_section hc μ) hprob)
  have hcExact (l : ℕ) :
      (∫ y, correlationTest hk h (c l) y ∂rowLaw v N l t.val) =
        rowCorrelation hk (N l) (a l) h := by
    unfold rowLaw
    rw [integral_sample_prefix (v l) _ _ (N l) (ht l) _ (continuous_section hc (c l))
      _ (fun n hn ζ => correlation_sample (a l) _ n (Finset.mem_Icc.mp hn).1 ζ h (h₀ _ rfl) (c l))]
    simp only [rowCorrelation, Phase.mean, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_natCast, div_eq_inv_mul]
    rfl
  rw [← correlation_as_test M μ h] at hcLimit
  refine ⟨tendsto_nhds_unique (hcLimit.congr hcExact) hγ, ?_⟩
  intro m B _ hB
  have hBpos : 0 < B := by have := hB.1; omega
  let s : Cutoff := ⟨B, Nat.cast_pos.mpr hBpos⟩
  let L := fun l => 4 * B * N l
  have hs (l : ℕ) : 4 * s.val * (N l : ℝ) = L l := by simp [s, L]
  have hsprob : ∀ᶠ l in atTop, IsProbabilityMeasure (rowLaw v N l s.val) :=
    Eventually.of_forall (probability s L hs (fun l => by have := hM.1 l; positivity))
  have hw := continuous_shortTest hk m
  let W : Record k →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨shortTest hk m μ, continuous_section hw μ⟩
  have hwLimit := moving_test (fun l => rowLaw v N l s.val) (compactLaw M s)
    hsprob (shortTest hk m) hw hμ (hM.2.2 s W)
  rw [← short_as_test M μ B hB m] at hwLimit
  refine hwLimit.congr fun l => ?_
  unfold rowLaw
  rw [integral_sample_prefix (v l) _ _ (L l) (hs l) _ (continuous_section hw (c l))
    _ (fun n hn ζ => short_sample (a l) _ n (Finset.mem_Icc.mp hn).1 ζ m (c l)),
    ← Finset.sum_div]
  unfold rowShortNorm
  simp only [smul_eq_mul, div_eq_inv_mul, L]
  dsimp only [first, c]
  ring

end

end ShiftLimits.Mixing.CentredLimits
