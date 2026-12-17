import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RotatedProduct
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ScaleTight
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RestrictedApprox
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RestrictedAdmissible
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RestrictedExclusion
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ApproxRule
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PhaseCorrections
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RotatedScale
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Fourier
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal MeasureTheory ProbabilityTheory

namespace ArithmeticShiftLaws.RotatedProduct

set_option synthInstance.maxSize 1024
set_option linter.style.haveILetI false

open CoreSpec RetainedModuleSpec RestrictedPhasesSpec RestrictedApproxSpec RotatedProductSpec

noncomputable section

private def coordinateTest {m r : ℕ} (i : Fin m) (k : Fin r) (d : ℕ) :
    BoundedContinuousFunction (Coordinates m r) ℂ := by
  let R : ℝ := (d : ℝ) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let f : Coordinates m r → ℂ := fun x => x i k / (↑(max R ‖x i k‖) : ℂ)
  have hne (x : Coordinates m r) : (↑(max R ‖x i k‖) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hR.trans_le (le_max_left _ _)).ne'
  have he : Continuous fun x : Coordinates m r => x i k :=
    (continuous_apply k).comp (continuous_apply i)
  have hf : Continuous f :=
    he.div (Complex.continuous_ofReal.comp (continuous_const.max he.norm)) hne
  have hb (x : Coordinates m r) : ‖f x‖ ≤ 1 := by
    dsimp [f]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg
      (hR.le.trans (le_max_left _ _))]
    exact (div_le_one (hR.trans_le (le_max_left _ _))).mpr (le_max_right _ _)
  exact BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ 2 fun x y => by
    rw [dist_eq_norm]
    calc ‖f x - f y‖ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith [hb x, hb y]

private theorem separatingTests (m r : ℕ) :
    ∃ T : ℕ → BoundedContinuousFunction (Coordinates m r) ℂ,
      Function.Injective (fun x k => T k x) := by
  let T : ℕ → BoundedContinuousFunction (Coordinates m r) ℂ := fun n =>
    match Encodable.decode (α := (Fin m × Fin r) × ℕ) n with
    | some ((i, k), d) => coordinateTest i k d
    | none => 0
  refine ⟨T, ?_⟩
  intro x y h
  funext i k
  obtain ⟨d, hd⟩ := exists_nat_gt (max ‖x i k‖ ‖y i k‖)
  have hx : ‖x i k‖ ≤ (d : ℝ) + 1 :=
    (le_max_left _ _).trans (hd.le.trans (le_add_of_nonneg_right zero_le_one))
  have hy : ‖y i k‖ ≤ (d : ℝ) + 1 :=
    (le_max_right _ _).trans (hd.le.trans (le_add_of_nonneg_right zero_le_one))
  have hh := congrFun h (Encodable.encode ((i, k), d))
  simp only [T, Encodable.encodek] at hh
  change x i k / (↑(max ((d : ℝ) + 1) ‖x i k‖) : ℂ) =
    y i k / (↑(max ((d : ℝ) + 1) ‖y i k‖) : ℂ) at hh
  rw [max_eq_left hx, max_eq_left hy] at hh
  exact (div_left_inj' (Complex.ofReal_ne_zero.mpr (by positivity))).mp hh

private theorem oneRestricted (N : ℕ → ℕ) :
    IsRestrictedPhaseRow N (fun _ _ => 1) := by
  refine ⟨fun _ => ⟨rfl, by simp⟩, 0, fun _ => 0, fun j => ⟨by simp, ?_⟩⟩
  have hz (n : ℕ) : (CharacterPhaseSpec.twist 0 n : Circle) = 1 := by
    change Circle.exp (0 * Real.log (n : ℝ)) = 1
    simp
  simp [CharacterPhaseSpec.primeDistance, hz]

/-- Choose all accuracy levels at once, using the index triples of the joint
phase law. Unused entries carry the constant phase and zero coefficient. -/
theorem existsApproximationData {m r : ℕ} {N : ℕ → ℕ}
    {X : ℕ → ℕ → Coordinates m r}
    (hX : RestrictedPhaseApproximationTests N X) :
    ∃ a : ApproximationData m r, a.Valid N X := by
  classical
  obtain ⟨T, hT⟩ := separatingTests m r
  have happ (k d : ℕ) := (hX (T k)).2 ((1 / 2 : ℝ) ^ d) (by positivity)
  choose M c p C t hc hp hdist herr using happ
  let a : ApproximationData m r :=
    ⟨T, M, fun j i =>
      if hi : i.2.2 < M i.1 i.2.1 then c i.1 i.2.1 j ⟨i.2.2, hi⟩ else 0,
      fun j i =>
      if hi : i.2.2 < M i.1 i.2.1 then p i.1 i.2.1 j ⟨i.2.2, hi⟩ else fun _ => 1⟩
  refine ⟨a, hT, ?_, ?_, ?_⟩
  · rintro ⟨k, d, i⟩
    by_cases hi : i < M k d
    · simpa [a, hi] using
        (show IsRestrictedPhaseRow N (fun j => p k d j ⟨i, hi⟩) from
          ⟨fun j => hp k d j _, C k d, fun j => t k d j _, fun j => hdist k d j _⟩)
    · simpa [a, hi] using oneRestricted N
  · intro k d i j
    by_cases hi : i < M k d
    · simpa [a, hi] using hc k d j ⟨i, hi⟩
    · simp [a, hi]
  · intro k d
    have hs (j n : ℕ) :
        (∑ i ∈ Finset.range (a.terms k d), a.coeff j (k, d, i) *
          (a.phase j (k, d, i) n : ℂ)) =
        ∑ i : Fin (M k d), c k d j i * (p k d j i n : ℂ) := by
      rw [Finset.sum_range]
      apply Finset.sum_congr rfl
      intro i _
      simp [a, i.isLt]
    simpa only [a, hs] using herr k d

/-- The frozen approximation assertion supplies the countable test data
at the original cutoffs. -/
theorem approximationDataOfObservation.{u}
    (hApprox : restrictedApproxStatement.{u})
    {A : Type u} [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (V : ℕ → A) (Q : Finset ℕ) (W : Subalgebra ℂ A)
    (D : LocalFactorDecomposition W) (G : ℕ → W)
    (hV : IsMultiplicative V) (hQ : StableSpanSpec.IsStablePrimeSet V Q)
    (hW : W.toSubmodule = StableSpanSpec.primeAvoidingSpan V Q)
    (hG : IsMultiplicative G)
    (hG' : ∀ n : ℕ, 0 < n → (G n : A) = StableSpanSpec.primeReducedMap V Q n)
    (r m : ℕ) (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (H : IsCutoffSequence N) (hT : PhaseClassSpec.IsTight N H (fun j => observe V (L j))) :
    ∃ a : ApproximationData m r, a.Valid N (fun j n k => rotatedXi D G V L j n (b k)) := by
  have hXi := ArithmeticShiftLaws.scaleTight V hV Q hQ W hW D G hG hG' r N H L hT
    1 le_rfl m b
  apply existsApproximationData
  apply hApprox V hV Q hQ W hW D G hG hG' r N H L m b
  simpa only [one_mul, Nat.floor_natCast] using hXi

open private measurable_sequence_limit from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ApproxRule

/-- Interpret the finite polynomial selected for a test and accuracy using
the extracted coefficient vector and the original, corrected phase values. -/
def testPolynomial {m r : ℕ} (a : ApproximationData m r)
    (c : PhaseIndex → ℂ) (k d : ℕ) (p : PhaseIndex → Circle) : ℂ :=
  ∑ i ∈ Finset.range (a.terms k d), c (k, d, i) * (p (k, d, i) : ℂ)

theorem continuous_testPolynomial {m r : ℕ} (a : ApproximationData m r)
    (c : PhaseIndex → ℂ) (k d : ℕ) : Continuous (testPolynomial a c k d) := by
  unfold testPolynomial
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuous_subtype_val.comp (continuous_apply (k, d, i)))

private theorem polynomial_bound {m r : ℕ} (a : ApproximationData m r)
    (c : PhaseIndex → ℂ) (k d : ℕ) (p : PhaseIndex → Circle) :
    ‖testPolynomial a c k d p‖ ≤ ∑ i ∈ Finset.range (a.terms k d), ‖c (k, d, i)‖ := by
  unfold testPolynomial
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul, Circle.norm_coe, mul_one]

private theorem polynomial_difference {m r : ℕ} (a : ApproximationData m r)
    (c e : PhaseIndex → ℂ) (k d : ℕ) (p : PhaseIndex → Circle) :
    testPolynomial a c k d p - testPolynomial a e k d p =
      testPolynomial a (c - e) k d p := by
  simp [testPolynomial, ← Finset.sum_sub_distrib, sub_mul]

private def testError {m r : ℕ} (a : ApproximationData m r)
    (c : PhaseIndex → ℂ) (k d : ℕ) :
    BoundedContinuousFunction ((PhaseIndex → Circle) × Coordinates m r) ℝ := by
  let f (x : (PhaseIndex → Circle) × Coordinates m r) :=
    ‖testPolynomial a c k d x.1 - a.test k x.2‖
  have hf : Continuous f := (((continuous_testPolynomial a c k d).comp continuous_fst).sub
    ((a.test k).continuous.comp continuous_snd)).norm
  let K := (∑ i ∈ Finset.range (a.terms k d), ‖c (k, d, i)‖) + ‖a.test k‖
  have hb (x : (PhaseIndex → Circle) × Coordinates m r) : ‖f x‖ ≤ K := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add (polynomial_bound a c k d x.1)
      ((a.test k).norm_coe_le_norm x.2))
  exact BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ (K + K) fun x y =>
    (dist_le_norm_add_norm _ _).trans (add_le_add (hb x) (hb y))

/-- Taking the joint one-site law to its weak limit preserves the mean error
bound even though the polynomial coefficients vary with the cutoff. -/
theorem testErrorOfWeakLimit {m r : ℕ} (a : ApproximationData m r)
    (c : ℕ → PhaseIndex → ℂ) (c₀ : PhaseIndex → ℂ)
    (μ : ℕ → ProbabilityMeasure ((PhaseIndex → Circle) × Coordinates m r))
    (ν : ProbabilityMeasure ((PhaseIndex → Circle) × Coordinates m r))
    (hc : ∀ i, Tendsto (fun j => c j i) atTop (𝓝 (c₀ i)))
    (hμ : Tendsto μ atTop (𝓝 ν)) (k d : ℕ) (ε : ℝ)
    (herr : ∀ᶠ j in atTop,
      ∫ x, ‖testPolynomial a (c j) k d x.1 - a.test k x.2‖ ∂(μ j).toMeasure ≤ ε) :
    (∫⁻ x, ‖testPolynomial a c₀ k d x.1 - a.test k x.2‖ₑ ∂ν.toMeasure) ≤
      ENNReal.ofReal ε := by
  let Δ (j : ℕ) := ∑ i ∈ Finset.range (a.terms k d), ‖c₀ (k, d, i) - c j (k, d, i)‖
  have hΔ : Tendsto Δ atTop (𝓝 0) := by
    have h (i : ℕ) : Tendsto (fun j => ‖c₀ (k, d, i) - c j (k, d, i)‖) atTop (𝓝 0) :=
      by
        have hconst : Tendsto (fun _ : ℕ => c₀ (k, d, i)) atTop (𝓝 (c₀ (k, d, i))) :=
          tendsto_const_nhds
        simpa using (hconst.sub (hc (k, d, i))).norm
    simpa [Δ] using tendsto_finsetSum (Finset.range (a.terms k d)) (fun i _ => h i)
  let f := testError a c₀ k d
  have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) f
  have hb (j : ℕ) (x : (PhaseIndex → Circle) × Coordinates m r) :
      f x ≤ testError a (c j) k d x + Δ j := by
    change ‖testPolynomial a c₀ k d x.1 - a.test k x.2‖ ≤
      ‖testPolynomial a (c j) k d x.1 - a.test k x.2‖ + Δ j
    calc
      _ ≤ ‖testPolynomial a (c j) k d x.1 - a.test k x.2‖ +
          ‖testPolynomial a c₀ k d x.1 - testPolynomial a (c j) k d x.1‖ := by
        convert norm_add_le (testPolynomial a (c j) k d x.1 - a.test k x.2)
          (testPolynomial a c₀ k d x.1 - testPolynomial a (c j) k d x.1) using 2
        abel
      _ ≤ _ := by
        rw [polynomial_difference]
        exact add_le_add_right (polynomial_bound ..) _
  have hbound : (∫ x, f x ∂ν.toMeasure) ≤ ε := by
    have ht' : Tendsto (fun j => ε + Δ j) atTop (𝓝 ε) := by
      simpa using tendsto_const_nhds.add hΔ
    refine le_of_tendsto_of_tendsto ht ht' ?_
    filter_upwards [herr] with j hj
    have hf' : Integrable (testError a (c j) k d) (μ j).toMeasure :=
      BoundedContinuousFunction.integrable _ _
    calc
      _ ≤ ∫ x, testError a (c j) k d x + Δ j ∂(μ j).toMeasure :=
        integral_mono (BoundedContinuousFunction.integrable _ _) (hf'.add (integrable_const _)) (hb j)
      _ = (∫ x, testError a (c j) k d x ∂(μ j).toMeasure) + Δ j := by
        rw [integral_add hf' (integrable_const _), integral_const]
        simp
      _ ≤ _ := add_le_add_left hj _
  have hfnon (x : (PhaseIndex → Circle) × Coordinates m r) : 0 ≤ f x := by
    change 0 ≤ ‖testPolynomial a c₀ k d x.1 - a.test k x.2‖
    positivity
  simp only [← ofReal_norm]
  change (∫⁻ x, ENNReal.ofReal (f x) ∂ν.toMeasure) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal (BoundedContinuousFunction.integrable _ _)
    (Eventually.of_forall hfnon)]
  exact ENNReal.ofReal_le_ofReal hbound

/-- Summable limiting errors determine the observation by a Borel function of
the site phases. The decoder is common to all shifts. -/
theorem recoverObservation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m r : ℕ} (a : ApproximationData m r) (c : PhaseIndex → ℂ)
    (X : Ω → ℤ → Coordinates m r) (p : Ω → ℤ → PhaseIndex → Circle)
    (hX : ∀ h : ℤ, Measurable (fun x => X x h))
    (hp : ∀ h : ℤ, Measurable (fun x => p x h))
    (hsep : Function.Injective (fun x k => a.test k x))
    (herr : ∀ (h : ℤ) (k d : ℕ),
      (∫⁻ x, ‖testPolynomial a c k d (p x h) - a.test k (X x h)‖ₑ ∂P) ≤
        (2⁻¹ : ℝ≥0∞) ^ d) :
    ∃ recover : (PhaseIndex → Circle) → Coordinates m r, Measurable recover ∧
      ∀ᵐ x ∂P, ∀ h : ℤ, X x h = recover (p x h) := by
  classical
  let read (x : Coordinates m r) (k : ℕ) := a.test k x
  have he : MeasurableEmbedding read :=
    (continuous_pi fun k => (a.test k).continuous).measurableEmbedding hsep
  have hlimit (h : ℤ) (k : ℕ) : ∀ᵐ x ∂P,
      Tendsto (fun d => testPolynomial a c k d (p x h)) atTop (𝓝 (a.test k (X x h))) := by
    let err (d : ℕ) (x : Ω) := testPolynomial a c k d (p x h) - a.test k (X x h)
    have hm (d : ℕ) : Measurable (err d) :=
      ((continuous_testPolynomial a c k d).measurable.comp (hp h)).sub
        ((a.test k).continuous.measurable.comp (hX h))
    have hsum : ∀ᵐ x ∂P, (∑' d, ‖err d x‖ₑ) < ∞ := by
      apply ae_lt_top (Measurable.tsum fun d => (hm d).enorm)
      rw [lintegral_tsum (fun d => (hm d).enorm.aemeasurable)]
      exact ne_top_of_le_ne_top (by simp : (∑' d : ℕ, (2⁻¹ : ℝ≥0∞) ^ d) ≠ ∞)
        (ENNReal.tsum_le_tsum (herr h k))
    filter_upwards [hsum] with x hx
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact (tsum_enorm_ne_top_iff_summable_norm.mp hx.ne).tendsto_atTop_zero
  have hf (k : ℕ) := measurable_sequence_limit (0 : ℂ) (testPolynomial a c k)
    (fun d => (continuous_testPolynomial a c k d).measurable)
  choose f hfm hfp using hf
  let recover (u : PhaseIndex → Circle) : Coordinates m r := he.invFun (fun k => f k u)
  refine ⟨recover, he.measurable_invFun.comp (measurable_pi_iff.mpr hfm), ?_⟩
  have hall := ae_all_iff.mpr (fun h : ℤ => ae_all_iff.mpr (hlimit h))
  filter_upwards [hall] with x hx h
  have hread : (fun k => f k (p x h)) = read (X x h) :=
    funext fun k => hfp k (p x h) (a.test k (X x h)) (hx h k)
  change X x h = he.invFun (fun k => f k (p x h))
  rw [hread, he.leftInverse_invFun (X x h)]

/-- Completion preserves the same prime-distance comparison for each row. -/
theorem restrictedCompletePart {N : ℕ → ℕ} {p : ℕ → Phase}
    (hp : IsRestrictedPhaseRow N p) :
    IsRestrictedPhaseRow N (fun j n => completePhase (p j) n) := by
  obtain ⟨_, C, t, ht⟩ := hp
  refine ⟨fun j => ⟨(completePhase (p j)).one_apply,
    fun m n hm hn _ => (completePhase (p j)).map_mul hm hn⟩, C, t, fun j => ?_⟩
  refine ⟨(ht j).1, ?_⟩
  convert (ht j).2 using 1
  unfold CharacterPhaseSpec.primeDistance
  apply Finset.sum_congr rfl
  intro q hq
  have he := ShiftLimits.Phase.ofPrimeValues_apply_prime (p j) q (Finset.mem_filter.mp hq).2
  change ‖((completePhase (p j) q : Circle) : ℂ) -
      (CharacterPhaseSpec.twist (t j) q : ℂ)‖ ^ 2 / (q : ℝ) =
    ‖(p j q : ℂ) - (CharacterPhaseSpec.twist (t j) q : ℂ)‖ ^ 2 / (q : ℝ)
  exact congrArg (fun z : Circle =>
    ‖(z : ℂ) - (CharacterPhaseSpec.twist (t j) q : ℂ)‖ ^ 2 / (q : ℝ)) he

/-- The phase tables and coefficients of the tests, and the rotations at
each prime, are retained by one subsequence. -/
theorem extractParameters {m r : ℕ} {N : ℕ → ℕ} {X : ℕ → ℕ → Coordinates m r}
    {a : ApproximationData m r} (ha : a.Valid N X)
    {J : Type} [Countable J] (u : ℕ → J → Phase) :
    ∃ (φ : ℕ → ℕ) (coeff : PhaseIndex → ℂ)
      (table : PhaseIndex → Nat.Primes → ℕ → Circle) (C : Nat.Primes → J → Circle),
      StrictMono φ ∧
      (∀ i, Tendsto (fun j => a.coeff (φ j) i) atTop (𝓝 (coeff i))) ∧
      (∀ i p k, Tendsto (fun j => a.phase (φ j) i (p.val ^ k)) atTop (𝓝 (table i p k))) ∧
      ∀ p : Nat.Primes, Tendsto (fun j i => u (φ j) i p) atTop (𝓝 (C p)) := by
  let v (j : ℕ) : PhaseIndex ⊕ J → Phase := Sum.elim (a.phase j) (u j)
  have hb (i : PhaseIndex) : ∃ R : ℝ, ∀ j, ‖a.coeff j i‖ ≤ R := by
    rcases i with ⟨k, d, i⟩
    exact ⟨a.terms k d, ha.2.2.1 k d i⟩
  obtain ⟨φ, U, c, hφ, hU, hc⟩ := PhaseCorrections.extractTables v a.coeff hb
  refine ⟨φ, c, fun i => U (.inl i), fun p i => U (.inr i) p 1, hφ, hc,
    fun i => hU (.inl i), fun p => tendsto_pi_nhds.mpr fun i => ?_⟩
  simpa [v] using hU (.inr i) p 1

open ShiftLimits.MomentsSpec (circleMonomial)

private theorem finiteTorusExt {I : Type*}
    (P Q : FiniteMeasure (I → Circle)) (hmass : P.mass = Q.mass)
    (h : ∀ (H : Finset I) (a : I → ℤ),
      ∫ x, circleMonomial H a x ∂(P : Measure (I → Circle)) =
      ∫ x, circleMonomial H a x ∂(Q : Measure (I → Circle))) : P = Q := by
  have hs : P = P.mass • P.normalize.toFiniteMeasure := P.self_eq_mass_smul_normalize
  have ht : Q = Q.mass • Q.normalize.toFiniteMeasure := Q.self_eq_mass_smul_normalize
  by_cases hp : P = 0
  · have h0 : Q.mass = 0 := hmass.symm.trans (by simp [hp])
    rw [ht, h0, zero_smul, hp]
  have hq : Q ≠ 0 := by
    intro hq
    apply (P.mass_nonzero_iff.mpr hp)
    simp [hmass, hq]
  have he : P.normalize = Q.normalize := (Fourier.torusLawEqIffMoments _ _).mpr fun H a => by
    unfold ShiftLimits.TorusTestsSpec.moment
    rw [P.toMeasure_normalize_eq_of_nonzero hp, Q.toMeasure_normalize_eq_of_nonzero hq]
    simp only [integral_smul_nnreal_measure]
    rw [h H a, hmass]
  calc
    P = P.mass • P.normalize.toFiniteMeasure := hs
    _ = Q.mass • Q.normalize.toFiniteMeasure := by rw [hmass, he]
    _ = Q := ht.symm

/-- Signed Fourier moments tested against arbitrary background events
determine the full joint law. For each event, normalize its finite
torus marginal before applying probability Fourier uniqueness. -/
theorem jointTorusExt {B I : Type*} [MeasurableSpace B] [Countable I]
    (μ ν : ProbabilityMeasure (B × (I → Circle)))
    (hB : μ.map Prod.fst = ν.map Prod.fst)
    (h : ∀ (S : Set B), MeasurableSet S → ∀ (H : Finset I) (a : I → ℤ),
      (∫ x in Prod.fst ⁻¹' S, circleMonomial H a x.2 ∂μ.toMeasure) =
        ∫ x in Prod.fst ⁻¹' S, circleMonomial H a x.2 ∂ν.toMeasure) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_prod
  intro S T hS hT
  let P : FiniteMeasure (I → Circle) := ⟨(μ.toMeasure.restrict (Prod.fst ⁻¹' S)).map Prod.snd,
    Measure.isFiniteMeasure_map _ _⟩
  let Q : FiniteMeasure (I → Circle) := ⟨(ν.toMeasure.restrict (Prod.fst ⁻¹' S)).map Prod.snd,
    Measure.isFiniteMeasure_map _ _⟩
  have he (ρ : ProbabilityMeasure (B × (I → Circle))) (A : Set (I → Circle))
      (hA : MeasurableSet A) :
      ((ρ.toMeasure.restrict (Prod.fst ⁻¹' S)).map Prod.snd) A =
        ρ.toMeasure (S ×ˢ A) := by
    rw [Measure.map_apply measurable_snd hA, Measure.restrict_apply (measurable_snd hA),
      Set.inter_comm]
    rfl
  have hm : P.mass = Q.mass := by
    apply ENNReal.coe_injective
    rw [P.ennreal_mass, Q.ennreal_mass]
    change ((μ.toMeasure.restrict (Prod.fst ⁻¹' S)).map Prod.snd) Set.univ =
      ((ν.toMeasure.restrict (Prod.fst ⁻¹' S)).map Prod.snd) Set.univ
    rw [he μ _ MeasurableSet.univ, he ν _ MeasurableSet.univ]
    have h' := congrArg (fun q : ProbabilityMeasure B => q.toMeasure S) hB
    simpa only [Set.prod_univ, ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_fst hS] using h'
  have hPQ : P = Q := finiteTorusExt P Q hm fun H a => by
    have hmchar : AEStronglyMeasurable (circleMonomial H a) P.toMeasure :=
      (ComplexShiftLimits.FourierTestsSpec.cylinderMonomial H a).continuous.aestronglyMeasurable
    have hnchar : AEStronglyMeasurable (circleMonomial H a) Q.toMeasure :=
      (ComplexShiftLimits.FourierTestsSpec.cylinderMonomial H a).continuous.aestronglyMeasurable
    change ∫ x, circleMonomial H a x ∂((μ.toMeasure.restrict _).map Prod.snd) =
      ∫ x, circleMonomial H a x ∂((ν.toMeasure.restrict _).map Prod.snd)
    rw [integral_map measurable_snd.aemeasurable hmchar,
      integral_map measurable_snd.aemeasurable hnchar]
    exact h S hS H a
  exact (he μ T hT).symm.trans ((congrArg (fun p : FiniteMeasure _ => p.toMeasure T)
    hPQ).trans (he ν T hT))

open ComplexShiftLimits.EntropySpec (completedField IsConditionalLaw)
open OrdinaryV89.ApDisintegration.Specs (Disintegrates)

open private map_completion from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

/-- A disintegration over a background variable also gives the conditional
law in the completion of the field generated by that variable. -/
theorem completedLawOfDisintegration {Ω B E : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace B] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (B₀ : Ω → B) (Y : Ω → E)
    (κ : Kernel B E) [IsMarkovKernel κ]
    (hB : Measurable B₀) (hY : Measurable Y) (hκ : Disintegrates P B₀ Y κ) :
    @IsConditionalLaw Ω E mΩ _ P (completedField P (MeasurableSpace.comap B₀ inferInstance))
      Y (fun x => ⟨κ (B₀ x), inferInstance⟩) := by
  have hm : Measurable[MeasurableSpace.comap B₀ inferInstance]
      (fun x => (⟨κ (B₀ x), inferInstance⟩ : ProbabilityMeasure E)) :=
    κ.measurable.subtype_mk.comp (measurable_iff_comap_le.mpr le_rfl)
  refine ⟨hm.mono le_eventuallyMeasurableSpace le_rfl, fun s hs => ?_⟩
  rintro t ⟨u, ⟨v, hv, rfl⟩, he⟩
  let j : NullMeasurableSpace Ω P → Ω := id
  have hj : MeasurePreserving j P.completion P := by
    refine ⟨fun _ hs' => hs'.nullMeasurableSet, ?_⟩
    exact (map_completion P measurable_id).trans Measure.map_id
  change (∫⁻ x in t, κ (B₀ x) s ∂P.completion) = P.completion (t ∩ Y ⁻¹' s)
  calc
    _ = ∫⁻ x in B₀ ⁻¹' v, κ (B₀ x) s ∂P.completion := by
      rw [Measure.restrict_congr_set (show t =ᵐ[P.completion] B₀ ⁻¹' v from he)]
    _ = ∫⁻ x in B₀ ⁻¹' v, κ (B₀ x) s ∂P :=
      hj.setLIntegral_comp_preimage (hB hv) ((Kernel.measurable_coe κ hs).comp hB)
    _ = ∫⁻ b in v, κ b s ∂P.map B₀ := by
      rw [Measure.restrict_map hB hv, lintegral_map (Kernel.measurable_coe κ hs) hB]
    _ = (P.map B₀ ⊗ₘ κ) (v ×ˢ s) := (Measure.compProd_apply_prod hv hs).symm
    _ = P (B₀ ⁻¹' v ∩ Y ⁻¹' s) := by
      rw [hκ, Measure.map_apply (hB.prodMk hY) (hv.prod hs)]
      rfl
    _ = _ := (measure_congr (he.inter (EventuallyEq.rfl (f := Y ⁻¹' s)))).symm

/-- The centre kernel always exists before using either arithmetic estimate. -/
theorem centreLawExists {J : Type} {m r : ℕ}
    (μ : ProbabilityMeasure (Joint J m r)) :
    ∃ ρ : Base → ProbabilityMeasure (Coordinates m r),
      Measurable ρ ∧ IsCentreLaw μ (fun x h => (x.2 h).2.2.2.1) ρ := by
  let B₀ (x : Joint J m r) : Base := centre x.1
  let Y (x : Joint J m r) : Coordinates m r := (x.2 0).2.2.2.1
  have hB : Measurable B₀ := by
    unfold B₀ centre
    fun_prop
  have hY : Measurable Y := by
    unfold Y
    fun_prop
  let κ := condDistrib Y B₀ μ.toMeasure
  let ρ (b : Base) : ProbabilityMeasure (Coordinates m r) := ⟨κ b, inferInstance⟩
  exact ⟨ρ, κ.measurable.subtype_mk,
    completedLawOfDisintegration μ.toMeasure B₀ Y κ hB hY
      (compProd_map_condDistrib hB.aemeasurable hY.aemeasurable)⟩

open ShiftLawSpec
open private marginal_eq_zero from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ApproxRule
open private probability_map_comp from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

private def decoderPath {J : Type} {m r : ℕ} (x : Joint J m r) :
    Path ((PhaseIndex → Circle) × Coordinates m r) :=
  fun h => ((x.2 h).1.2.2, (x.2 h).2.2.1)

private theorem continuous_decoderPath {J : Type} {m r : ℕ} :
    Continuous (@decoderPath J m r) := by
  unfold decoderPath
  fun_prop

open private ae_prefix_mem from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SmallPrimePart

private theorem decoderPathLaw {J : Type} [Countable J] {m r : ℕ}
    (N : ℕ+) (t : J → ℝ) (w : J → CompletePhase) (p : PhaseIndex → Phase)
    (O : ℕ → ObservationSite m r) (default : Readings r) :
    (empirical N t w p O default).map decoderPath =
      ordinaryEmpiricalLaw (fun _ => 1, 0) (fun n => (fun i => p i n, (O n).2.1)) N := by
  rw [empirical, probability_map_comp _ (measurable_of_countable _)
    continuous_decoderPath.measurable]
  simp only [ordinaryEmpiricalLaw]
  congr 1
  funext n h
  by_cases hz : 0 < (n : ℤ) + h
  all_goals simp [decoderPath, ShiftLimits.ProcessSpec.shiftedRow, CoreSpec.signedExtension, hz]

/-- A joint weak limit of the phase and observation rows recovers the
phase-divided observation by the same countably determined map at each site. -/
theorem recoverObservationOfJointLimit {J : Type} [Countable J] {m r : ℕ}
    (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (t : ℕ → J → ℝ) (w : ℕ → J → CompletePhase)
    (a : ApproximationData m r) (O : ℕ → ℕ → ObservationSite m r)
    (default : Readings r) (ha : a.Valid (fun j => (N j : ℕ)) (fun j n => (O j n).2.1))
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (c : PhaseIndex → ℂ) (hc : ∀ i, Tendsto (fun j => a.coeff (φ j) i) atTop (𝓝 (c i)))
    (μ : ProbabilityMeasure (Joint J m r))
    (hμ : Tendsto (fun j => empirical (N (φ j)) (t (φ j)) (w (φ j)) (a.phase (φ j))
        (O (φ j)) default) atTop (𝓝 μ)) :
    ∃ recover : (PhaseIndex → Circle) → Coordinates m r, Measurable recover ∧
      ∀ᵐ x ∂μ.toMeasure, ∀ h : ℤ, (x.2 h).2.2.1 = recover ((x.2 h).1.2.2) := by
  let E := (PhaseIndex → Circle) × Coordinates m r
  let π : ProcessLaw E := μ.map decoderPath
  have hπ := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ continuous_decoderPath
  let row (j n : ℕ) : E := (fun i => a.phase j i n, (O j n).2.1)
  have hw : Tendsto (fun j =>
      ordinaryEmpiricalLaw (fun _ => 1, 0) (row (φ j)) (N (φ j))) atTop (𝓝 π) := by
    simpa only [decoderPathLaw] using hπ
  letI : PolishSpace Circle :=
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  have hstat : Stationary π := Extract.stationaryLimit (fun _ => 1, 0) row N π
    ⟨φ, hφ, hN.comp hφ.tendsto_atTop, hw⟩
  let read (h : ℤ) (x : Joint J m r) : E := decoderPath x h
  have hread (h : ℤ) : Continuous (read h) := (continuous_apply h).comp continuous_decoderPath
  have hm (h : ℤ) : μ.map (read h) = μ.map (read 0) := by
    have he (i : ℤ) : μ.map (read i) = ShiftLimits.ProcessSpec.marginal i π :=
      (probability_map_comp μ continuous_decoderPath.measurable (measurable_pi_apply i)).symm
    rw [he, he, marginal_eq_zero π hstat]
  let μj (j : ℕ) := (empirical (N (φ j)) (t (φ j)) (w (φ j)) (a.phase (φ j))
    (O (φ j)) default).map (read 0)
  have hμj : Tendsto μj atTop (𝓝 (μ.map (read 0))) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ (hread 0)
  apply recoverObservation μ.toMeasure a c (fun x h => (read h x).2) (fun x h => (read h x).1)
    (fun h => measurable_snd.comp (hread h).measurable)
    (fun h => measurable_fst.comp (hread h).measurable) ha.1
  intro h k d
  have hme :
      ∀ᶠ j in atTop, ∫ x, ‖testPolynomial a (a.coeff (φ j)) k d x.1 - a.test k x.2‖
        ∂(μj j).toMeasure ≤ (1 / 2 : ℝ) ^ d := by
    have hv := eventually_lt_of_limsup_lt (ha.2.2.2 k d) (by
      apply Filter.isBoundedUnder_of
      let K : ℝ := ‖a.test k‖ + (a.terms k d : ℝ) ^ 2
      refine ⟨K, fun j => ?_⟩
      change (∑ n ∈ Finset.Icc 1 (N j : ℕ),
        ‖a.test k ((O j n).2.1) - testPolynomial a (a.coeff j) k d
          (fun i => a.phase j i n)‖) / (N j : ℝ) ≤ K
      apply (div_le_iff₀ (by exact_mod_cast (N j).pos)).mpr
      calc
        _ ≤ ∑ n ∈ Finset.Icc 1 (N j : ℕ), K := by
          apply Finset.sum_le_sum
          intro n _
          apply (norm_sub_le _ _).trans
          refine add_le_add ((a.test k).norm_coe_le_norm _) ?_
          refine (polynomial_bound a (a.coeff j) k d _).trans ?_
          calc
            _ ≤ ∑ i ∈ Finset.range (a.terms k d), (a.terms k d : ℝ) :=
              Finset.sum_le_sum fun i _ => ha.2.2.1 k d i j
            _ = _ := by simp [pow_two, nsmul_eq_mul]
        _ = _ := by simp [nsmul_eq_mul, mul_comm])
    filter_upwards [hφ.tendsto_atTop.eventually hv] with j hj
    dsimp only [μj]
    rw [empirical, probability_map_comp _ (measurable_of_countable _) (hread 0).measurable,
      ProbabilityMeasure.toMeasure_map]
    have hf : Continuous (fun x : E =>
        ‖testPolynomial a (a.coeff (φ j)) k d x.1 - a.test k x.2‖) :=
      (((continuous_testPolynomial a (a.coeff (φ j)) k d).comp continuous_fst).sub
        ((a.test k).continuous.comp continuous_snd)).norm
    rw [integral_map (measurable_of_countable _).aemeasurable hf.aestronglyMeasurable]
    change CoreSpec.prefixAverage (N (φ j) : ℕ) (fun n =>
      ‖a.test k ((O (φ j) n).2.1) - testPolynomial a (a.coeff (φ j)) k d
        (fun i => a.phase (φ j) i n)‖) < (1 / 2 : ℝ) ^ d at hj
    have hp := ArithmeticShiftLaws.prefixAverage_eq_integral (N (φ j) : ℕ) (N (φ j)).pos
      (fun n => ‖a.test k ((O (φ j) n).2.1) - testPolynomial a (a.coeff (φ j)) k d
        (fun i => a.phase (φ j) i n)‖)
    refine le_of_lt (lt_of_eq_of_lt ?_ (lt_of_eq_of_lt hp.symm hj))
    apply integral_congr_ae
    filter_upwards [ae_prefix_mem (N (φ j) : ℕ) (N (φ j)).pos] with n hn
    have hpos : 0 < n := Nat.succ_le_iff.mp hn.1
    simp [read, decoderPath, CoreSpec.signedExtension, hpos, testPolynomial, norm_sub_rev]
  have he := testErrorOfWeakLimit a (a.coeff ∘ φ) c μj (μ.map (read 0)) hc hμj k d _ hme
  have heM : Measurable (fun x : E => ‖testPolynomial a c k d x.1 - a.test k x.2‖ₑ) :=
    (((continuous_testPolynomial a c k d).comp continuous_fst).sub
      ((a.test k).continuous.comp continuous_snd)).measurable.enorm
  rw [← hm h, ProbabilityMeasure.toMeasure_map,
    lintegral_map heM (hread h).measurable] at he
  have hs : ENNReal.ofReal ((1 / 2 : ℝ) ^ d) = (2⁻¹ : ℝ≥0∞) ^ d := by
    rw [ENNReal.ofReal_pow (by positivity), one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
    norm_num
  rwa [hs] at he

open private correction_graph continuous_translate from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PhaseCorrections
open private residue_marginal from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
open PhaseCorrectionsSpec (completePart correctionTable limitingCorrection)
open ComplexShiftLimits.PowerCorrectionSpec (residueCorrection)
open ComplexShiftLimits.CorrectionLimitSpec (shiftedCorrection)
open ResidueSpecs (profiniteIntValue translateValue)

/-- The residue correction at each site can be read in any joint weak
limit, with all the other observations retained. -/
theorem phaseCorrectionsOfJointLimit {J : Type} [Countable J] {m r : ℕ}
    (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (t : ℕ → J → ℝ) (w : ℕ → J → CompletePhase)
    (p : ℕ → PhaseIndex → Phase) (O : ℕ → ℕ → ObservationSite m r)
    (default : Readings r) (table : PhaseIndex → Nat.Primes → ℕ → Circle)
    (hp : ∀ j i, IsMultiplicative (p j i))
    (htable : ∀ i q k, Tendsto (fun j => p j i (q.val ^ k)) atTop (𝓝 (table i q k)))
    (μ : ProbabilityMeasure (Joint J m r))
    (hμ : Tendsto (fun j => empirical (N j) (t j) (w j) (p j) (O j) default) atTop (𝓝 μ)) :
    ∀ᵐ x ∂μ.toMeasure, ∀ (h : ℤ) (i : PhaseIndex),
      ((x.2 h).1.2.2 i : ℂ) = ((x.2 h).1.2.1 i : ℂ) *
        residueCorrection (limitingCorrection (table i)) (localBase x.1 h).1 := by
  letI : PolishSpace Circle :=
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  letI : PolishSpace profiniteIntValue :=
    inferInstanceAs (PolishSpace (∀ q : Nat.Primes, OrdinaryV89.PrimeIntegers q))
  refine ae_all_iff.mpr fun h => ae_all_iff.mpr fun i => ?_
  let S := (Circle × Circle) × profiniteIntValue
  let f (x : Joint J m r) : S := (((x.2 h).1.2.1 i, (x.2 h).1.2.2 i), x.1.1)
  have hf : Continuous f := by unfold f; fun_prop
  let a (j n : ℕ) : Circle × Circle :=
    let z := (n : ℤ) + h
    (signedExtension 1 (completePart (p j i)) z, signedExtension 1 (p j i) z)
  let xRow (j n : ℕ) : S := (a j n, (n : profiniteIntValue))
  let ν := μ.map f
  have hν : Tendsto (fun j => (CoreSpec.uniformPrefix (N j) (N j).pos).map (xRow j))
      atTop (𝓝 ν) := by
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hf).congr
      (fun j => ?_)
    rw [empirical, probability_map_comp _ (measurable_of_countable _) hf.measurable]
    rfl
  have hz := residue_marginal N a ν hN hν
  let read (x : S) : ℂ := (x.1.2 : ℂ) / (x.1.1 : ℂ)
  have hread : Continuous read := by
    exact (continuous_subtype_val.comp continuous_fst.snd).div
      (continuous_subtype_val.comp continuous_fst.fst) fun x => Circle.coe_ne_zero _
  have hr (j n : ℕ) : read (xRow j n) = shiftedCorrection (correctionTable (p j i)) h n := by
    by_cases hm : 0 < (n : ℤ) + h
    · have hpos : 0 < ((n : ℤ) + h).toNat := by omega
      have he := (PhaseCorrections.completePart_spec (p j i) (hp j i)).2.2.2
        ⟨((n : ℤ) + h).toNat, hpos⟩
      simp only [read, xRow, a, CoreSpec.signedExtension, ite_eq_left hm]
      rw [div_eq_iff (Circle.coe_ne_zero _), mul_comm, shiftedCorrection,
        ComplexShiftLimits.ShiftSpec.extend, dite_eq_left hm]
      exact he
    · simp [read, xRow, a, CoreSpec.signedExtension, hm, shiftedCorrection, ComplexShiftLimits.ShiftSpec.extend]
  have hae := correction_graph N xRow ν Prod.snd read continuous_snd hread hN hν hz
    (fun _ _ => rfl) h (fun j => p j i) (table i) (fun j => hp j i) (htable i) hr
  have hset : MeasurableSet {y : S | read y = residueCorrection
      (limitingCorrection (table i)) (translateValue h y.2)} :=
    measurableSet_eq_fun hread.measurable
      ((ComplexShiftLimits.measurableResidueCorrection _).comp
        ((continuous_translate h).measurable.comp measurable_snd))
  have he : ∀ᵐ x ∂μ.toMeasure, f x ∈ {y : S | read y = residueCorrection
      (limitingCorrection (table i)) (translateValue h y.2)} :=
    (ae_map_iff hf.measurable.aemeasurable hset).mp
      (by
        change ∀ᵐ y ∂(μ.map f).toMeasure, _ at hae
        rw [ProbabilityMeasure.toMeasure_map] at hae
        exact hae)
  filter_upwards [he] with x hx
  exact ((div_eq_iff (Circle.coe_ne_zero _)).mp hx).trans (mul_comm _ _)

open RotatedScaleSpec

private def scalarTuple {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
    (n : ℕ) : Torus D G := fun i => phase D G i n

private theorem rotatedXi_eq_action {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
    (V : ℕ → A) {r : ℕ} (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (act : B D G →+* Module.End ℂ (M D G V))
    (rightAct : B D G →+* Module.End ℂ (E D G V r))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (hright : ∀ a ξ x, rightAct a ξ x = ξ (act a x))
    (j n : ℕ) :
    rotatedXi D G V L j n = rightAct (scalarUnits D G (scalarTuple D G n)⁻¹ : B D G)
    (xi D G V L j n) := by
  let v := scalarTuple D G n
  ext x k
  rw [hright]
  change (L j ((x : A) * (embed D G (H D G n *
      (scalarUnits D G v⁻¹ : B D G)) : A))) k =
    (L j ((act (scalarUnits D G v⁻¹ : B D G) x : A) * (embed D G (H D G n) : A))) k
  let a : B D G := scalarUnits D G v⁻¹
  have hembed : embed D G (a * H D G n) = embed D G a * embed D G (H D G n) :=
    RetainedModule.embed_mul D G a (H D G n)
  change (L j ((x : A) * (embed D G (H D G n * a) : A))) k =
    (L j ((act a x : A) * (embed D G (H D G n) : A))) k
  rw [hact, mul_comm (H D G n) a, hembed, Subalgebra.coe_mul, mul_assoc]

/-- The scalar phase and the real rotation differ by precisely the
component phase left in the augmented site alphabet. -/
theorem rotatedObservation_eq_action {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
    (V : ℕ → A) {r : ℕ} (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ))
    (t : ℕ → Retained D G → ℝ)
    (act : B D G →+* Module.End ℂ (M D G V))
    (rightAct : B D G →+* Module.End ℂ (E D G V r))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (hright : ∀ a ξ x, rightAct a ξ x = ξ (act a x))
    (j n : ℕ) :
    rotatedObservation D G V L t j n =
      rightAct (scalarUnits D G (scalarTuple D G n / rotationPhase D G t j n) : B D G)
        (rotatedXi D G V L j n) := by
  let v := scalarTuple D G n
  let C := rotationPhase D G t j n
  have hXi := rotatedXi_eq_action D G V L act rightAct hact hright j n
  rw [RotatedScale.rotatedObservationAction D G V r L t act rightAct hact hright, hXi]
  change rightAct (↑((scalarUnits D G C)⁻¹) : B D G) (xi D G V L j n) =
    rightAct (scalarUnits D G (v / C) : B D G)
      (rightAct (scalarUnits D G v⁻¹ : B D G) (xi D G V L j n))
  have hunit : scalarUnits D G (v / C) * scalarUnits D G v⁻¹ = (scalarUnits D G C)⁻¹ := by
    rw [← map_mul, ← map_inv]
    congr 1
    rw [div_eq_mul_inv, mul_assoc, mul_inv_cancel_comm_assoc]
  rw [← Module.End.mul_apply, ← map_mul, ← Units.val_mul, hunit]

/-- Any joint limit with the chosen phases keeps the prior limit of all
rescalings by continuous projection. -/
theorem readingsPreserved {J : Type} [Countable J] {m r : ℕ}
    (N : ℕ → ℕ+) (t : ℕ → J → ℝ) (w : ℕ → J → CompletePhase)
    (p : ℕ → PhaseIndex → Phase) (O : ℕ → ℕ → ObservationSite m r)
    (default : Readings r) (ν : ProcessLaw (Readings r))
    (hν : Tendsto (fun j => ordinaryEmpiricalLaw default (fun n => (O j n).2.2.2) (N j))
      atTop (𝓝 ν))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (μ : ProbabilityMeasure (Joint J m r))
    (hμ : Tendsto (fun j => empirical (N (φ j)) (t (φ j)) (w (φ j)) (p (φ j))
      (O (φ j)) default) atTop (𝓝 μ)) :
    μ.map (fun x h => (x.2 h).2.2.2.2) = ν := by
  let f (x : Joint J m r) (h : ℤ) := (x.2 h).2.2.2.2
  have hf : Continuous f := by unfold f; fun_prop
  refine tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ hf) ?_
  refine (hν.comp hφ.tendsto_atTop).congr fun j => ?_
  rw [empirical, probability_map_comp _ (measurable_of_countable _) hf.measurable]
  simp only [Function.comp_apply, ShiftLawSpec.ordinaryEmpiricalLaw, ShiftLimits.ProcessSpec.empiricalLaw]
  congr 1
  funext n h
  by_cases hz : 0 < (n : ℤ) + h
  all_goals simp [f, ShiftLimits.ProcessSpec.shiftedRow, CoreSpec.signedExtension, hz]

private def augmentedSite {J : Type} {m r : ℕ}
    (t : J → ℝ) (w : J → CompletePhase) (p : PhaseIndex → Phase)
    (O : ℕ → ObservationSite m r) (n : ℕ) :
    (J → Circle) × PhaseSite J × ObservationSite m r :=
  (fun i => CharacterPhaseSpec.twist (t i) n, (fun i => w i n,
    fun i => completePart (p i) n, fun i => p i n), O n)

private def defaultSite (J : Type) {m r : ℕ} (default : Readings r) :
    (J → Circle) × PhaseSite J × ObservationSite m r :=
  (fun _ => 1, (fun _ => 1, fun _ => 1, fun _ => 1), (0, 0, 0, default))

private def splitAugmented {J : Type} {m r : ℕ}
    (x : ResidueSpecs.profiniteIntValue × ℝ ×
      Path ((J → Circle) × PhaseSite J × ObservationSite m r)) : Joint J m r :=
  ((x.1, x.2.1, fun h => (x.2.2 h).1), fun h => (x.2.2 h).2)

private theorem continuous_splitAugmented {J : Type} {m r : ℕ} :
    Continuous (@splitAugmented J m r) := by
  unfold splitAugmented
  fun_prop

private theorem signed_complete (v : CompletePhase) (z : ℤ) :
    signedExtension 1 v z = v.circleExtend z := by
  by_cases hz : 0 < z
  · simp [CoreSpec.signedExtension, ShiftLimits.Phase.circleExtend, hz]
  · exact (ite_eq_right hz).trans
      (ShiftLimits.Phase.circleExtend_of_nonpos v (le_of_not_gt hz)).symm

private theorem signed_frequency (t : ℝ) (z : ℤ) :
    signedExtension 1 (CharacterPhaseSpec.twist t) z = BackgroundSpec.frequencyPhase t z := by
  by_cases hz : 0 < z
  · have he : (z.toNat : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hz.le
    simp only [CoreSpec.signedExtension, BackgroundSpec.frequencyPhase, ite_eq_left hz]
    change Circle.exp (t * Real.log (z.toNat : ℝ)) = Circle.exp (t * Real.log (z : ℝ))
    rw [he]
  · simp [CoreSpec.signedExtension, BackgroundSpec.frequencyPhase, hz]

private instance augmentedMarkedBorel {J : Type} [Countable J] {m r : ℕ} :
    BorelSpace (profiniteIntValue × ℝ ×
      Path ((J → Circle) × PhaseSite J × ObservationSite m r)) := by
  letI : BorelSpace (PhaseSite J) := by infer_instance
  letI : BorelSpace (Coordinates m r) := by infer_instance
  letI : BorelSpace (Readings r) := by infer_instance
  letI : BorelSpace (ObservationSite m r) := by infer_instance
  letI : BorelSpace (Path ((J → Circle) × PhaseSite J × ObservationSite m r)) := by infer_instance
  infer_instance

private theorem augmentedSiteLaw {J : Type} [Countable J] {m r : ℕ}
    (N : ℕ+) (t : J → ℝ) (w : J → CompletePhase) (p : PhaseIndex → Phase)
    (O : ℕ → ObservationSite m r) (default : Readings r) :
    (markedEmpiricalLaw (defaultSite J default) (augmentedSite t w p O) N).map splitAugmented =
      empirical N t w p O default := by
  simp only [ShiftLawSpec.markedEmpiricalLaw, ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw, empirical]
  rw [probability_map_comp _ (measurable_of_countable _) continuous_splitAugmented.measurable]
  congr 1
  funext n
  apply Prod.ext
  · apply Prod.ext
    · rfl
    apply Prod.ext
    · rfl
    · funext h i
      change (signedExtension (defaultSite J default) (augmentedSite t w p O) ((n : ℤ)+h)).1 i =
        BackgroundSpec.frequencyPhase (t i) ((n : ℤ)+h)
      rw [← signed_frequency]
      by_cases hz : 0 < (n : ℤ) + h <;>
        simp [CoreSpec.signedExtension, defaultSite, augmentedSite, hz]
  · funext h
    let z := (n : ℤ) + h
    change (signedExtension (defaultSite J default) (augmentedSite t w p O) z).2 =
      ((fun i => (w i).circleExtend z,
        fun i => signedExtension 1 (completePart (p i)) z,
        fun i => signedExtension 1 (p i) z), signedExtension (0, 0, 0, default) O z)
    simp only [← signed_complete]
    by_cases hz : 0 < z <;>
      simp [CoreSpec.signedExtension, defaultSite, augmentedSite, hz]

/-- The torus coordinates can be adjoined to a tight observation row on
one prefix draw. The resulting subsequence retains both marks and paths. -/
theorem extractJointRotatedLaw {J : Type} [Countable J] {m r : ℕ}
    (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (t : ℕ → J → ℝ) (w : ℕ → J → CompletePhase) (p : ℕ → PhaseIndex → Phase)
    (O : ℕ → ℕ → ObservationSite m r) (default : Readings r)
    (htight : ExtractSpec.TightLaws
      (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (O j))) :
    ∃ (φ : ℕ → ℕ) (μ : ProbabilityMeasure (Joint J m r)),
      StrictMono φ ∧ Tendsto (fun j =>
        empirical (N (φ j)) (t (φ j)) (w (φ j)) (p (φ j)) (O (φ j)) default) atTop (𝓝 μ) := by
  let L := (J → Circle) × PhaseSite J × ObservationSite m r
  let K := (J → Circle) × PhaseSite J
  letI : PolishSpace Circle :=
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  let row (j : ℕ) : ℕ → L := augmentedSite (t j) (w j) (p j) (O j)
  let laws (j : ℕ) := (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (row j)
  have htl : ExtractSpec.TightLaws laws := by
    unfold ExtractSpec.TightLaws at htight ⊢
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight ⊢
    intro ε hε
    obtain ⟨U, hU, hmass⟩ := htight ε hε
    let jop (x : L) : K × ObservationSite m r := ((x.1, x.2.1), x.2.2)
    let meet (x : ((J → Circle) × PhaseSite J) × ObservationSite m r) : L := (x.1.1, x.1.2, x.2)
    have hc : Continuous meet := by unfold meet; fun_prop
    let K' : Set L := meet '' (Set.univ ×ˢ U)
    have hK' : IsCompact K' := (isCompact_univ.prod hU).image hc
    refine ⟨K', hK', ?_⟩
    rintro _ ⟨j, rfl⟩
    change (laws j).toMeasure K'ᶜ ≤ ε
    rw [show (laws j).toMeasure = (ShiftLimits.ProcessSpec.uniformPrefix (N j)).toMeasure.map
      (row j) from ProbabilityMeasure.toMeasure_map _,
      Measure.map_apply (measurable_of_countable _) hK'.measurableSet.compl]
    have hpre : row j ⁻¹' K'ᶜ = O j ⁻¹' Uᶜ := by
      ext n
      simp only [Set.mem_preimage, Set.mem_compl_iff, K', Set.mem_image]
      apply not_congr
      constructor
      · rintro ⟨x, hx, h⟩
        have he := congrArg (fun x : L => x.2.2) h
        change x.2 = O j n at he
        exact he ▸ hx.2
      · intro hn
        exact ⟨jop (row j n), ⟨Set.mem_univ _, hn⟩, rfl⟩
    rw [hpre, ← Measure.map_apply (measurable_of_countable _) hU.measurableSet.compl]
    exact hmass _ ⟨j, rfl⟩
  have hsite (j : ℕ) : ShiftLimits.ProcessSpec.marginal 0
      (ordinaryEmpiricalLaw (defaultSite J default) (row j) (N j)) = laws j := by
    simp only [ShiftLimits.ProcessSpec.marginal, ShiftLawSpec.ordinaryEmpiricalLaw,
      ShiftLimits.ProcessSpec.empiricalLaw]
    rw [probability_map_comp _ (measurable_of_countable _) (measurable_pi_apply (0 : ℤ))]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [laws, ProbabilityMeasure.toMeasure_map]
    refine Measure.map_congr ?_
    filter_upwards [ae_prefix_mem (N j : ℕ) (N j).pos] with n hn
    have hn' : 0 < n := Nat.succ_le_iff.mp hn.1
    simp [ShiftLimits.ProcessSpec.shiftedRow, CoreSpec.signedExtension, hn']
  obtain ⟨_, ρ, hρ⟩ := Extract.ordinaryExtraction N (defaultSite J default) row hN
    (by simpa only [hsite] using htl)
  obtain ⟨τ, hτ, _⟩ := Extract.markedExtraction (defaultSite J default) row N ρ hρ
  obtain ⟨φ, hφ, _, hφlim⟩ := hτ
  refine ⟨φ, τ.map splitAugmented, hφ, ?_⟩
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hφlim
    (continuous_splitAugmented (J := J) (m := m) (r := r))
  simpa only [Function.comp_apply, row, augmentedSiteLaw] using hl

open private embed_scalars from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RetainedModule

private def componentIdempotent {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
    (j : Retained D G) : B D G := by
  classical
  exact fun k => algebraMap ℂ _ (if j = k then 1 else 0)

/-- The scalar torus acts continuously on the finite coordinates of the
retained vector. This construction uses no topology on the ambient algebra. -/
def coordinateAction {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
    {V : ℕ → A} {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V))
    (x : Torus D G × Coordinates m r) : Coordinates m r := fun k l =>
  ∑ j : Retained D G, (x.1 j : ℂ) *
    (∑ i : Fin m, b.repr (act (componentIdempotent D G j) (b k)) i * x.2 i l)

theorem continuous_coordinateAction {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
    {V : ℕ → A} {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V)) :
    Continuous (coordinateAction (r := r) D G b act) := by
  apply continuous_pi fun k => continuous_pi fun l => ?_
  exact continuous_finsetSum _ fun j _ =>
    (continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)).mul
      (continuous_finsetSum _ fun i _ =>
        continuous_const.mul ((continuous_apply l).comp ((continuous_apply i).comp continuous_snd)))

theorem coordinateAction_apply {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
    {V : ℕ → A} {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (η : Torus D G) (ξ : E D G V r) (k : Fin m) :
    coordinateAction D G b act (η, fun i => ξ (b i)) k =
      ξ (act (scalarUnits D G η : B D G) (b k)) := by
  classical
  have hE (j : Retained D G) : embed D G (componentIdempotent D G j) = D.idempotent j.val := by
    let c (k : Retained D G) : ℂ := if j = k then 1 else 0
    calc
      embed D G (componentIdempotent D G j) =
          ∑ i : Retained D G, c i • D.idempotent i.val := embed_scalars D G c
      _ = c j • D.idempotent j.val := by
        apply Finset.sum_eq_single j
        · intro i _ hi
          simp [c, Ne.symm hi]
        · simp
      _ = D.idempotent j.val := by simp [c]
  have hM :
      act (scalarUnits D G η : B D G) (b k) =
        ∑ j : Retained D G, (η j : ℂ) • act (componentIdempotent D G j) (b k) := by
    apply Subtype.ext
    rw [hact, RotatedScale.scalarUnitsEmbed D G η]
    simp only [SetLike.val_smul, Submodule.coe_sum, hact, hE]
    change (b k : A) * W.val (∑ j : Retained D G, (η j : ℂ) • D.idempotent j.val) = _
    simp [map_sum, Finset.mul_sum, Algebra.mul_smul_comm]
  funext l
  change (∑ j : Retained D G, (η j : ℂ) *
    (∑ i : Fin m, b.repr (act (componentIdempotent D G j) (b k)) i * ξ (b i) l)) =
      ξ (act (scalarUnits D G η : B D G) (b k)) l
  rw [hM, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  have he := congrArg (fun x : M D G V => ξ x l)
    (b.sum_repr (act (componentIdempotent D G j) (b k)))
  simpa only [map_sum, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul] using he

private theorem prefixMarginal {E : Type*} [MeasurableSpace E]
    (N : ℕ+) (d : E) (f : ℕ → E) :
    ShiftLimits.ProcessSpec.marginal 0 (ordinaryEmpiricalLaw d f N) =
      (ShiftLimits.ProcessSpec.uniformPrefix N).map f := by
  simp only [ShiftLimits.ProcessSpec.marginal, ShiftLawSpec.ordinaryEmpiricalLaw,
    ShiftLimits.ProcessSpec.empiricalLaw]
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (measurable_pi_apply (0 : ℤ)) (measurable_of_countable _)]
  refine Measure.map_congr ?_
  filter_upwards [ae_prefix_mem (N : ℕ) N.pos] with n hn
  simp [ShiftLimits.ProcessSpec.shiftedRow, CoreSpec.signedExtension,
    Nat.succ_le_iff.mp hn.1]

private theorem tightPrefixProduct {E F : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    (N : ℕ → ℕ+) (f : ℕ → ℕ → E) (g : ℕ → ℕ → F)
    (hf : ExtractSpec.TightLaws (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (f j)))
    (hg : ExtractSpec.TightLaws (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (g j))) :
    ExtractSpec.TightLaws (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map
      (fun n => (f j n, g j n))) := by
  apply IsTightMeasureSet.prodMk
  · apply hf.subset
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨j, ?_⟩
    simp [Measure.fst, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_fst (measurable_of_countable _), Function.comp_def]
  · apply hg.subset
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    refine ⟨j, ?_⟩
    simp [Measure.snd, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_snd (measurable_of_countable _), Function.comp_def]

private theorem tightPrefixMap {E F : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F] [T2Space F]
    (N : ℕ → ℕ+) (f : ℕ → ℕ → E) (g : E → F) (hg : Continuous g)
    (hf : ExtractSpec.TightLaws (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (f j))) :
    ExtractSpec.TightLaws (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map (g ∘ f j)) := by
  apply (hf.map hg).subset
  rintro _ ⟨j, rfl⟩
  exact ⟨_, ⟨j, rfl⟩, by
    simp [ProbabilityMeasure.toMeasure_map,
      Measure.map_map hg.measurable (measurable_of_countable _)]⟩

/-- Joint tightness of the retained vectors and the prescribed readings
follows from tightness of the unrotated vector and compactness of the torus. -/
theorem tightRotatedObservations {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
    (V : ℕ → A) {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (act : B D G →+* Module.End ℂ (M D G V))
    (rightAct : B D G →+* Module.End ℂ (E D G V r))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (hright : ∀ a ξ x, rightAct a ξ x = ξ (act a x))
    (default : Readings r) (ν : ProcessLaw (Readings r))
    (hν : IsOrdinaryShiftLimitAlong default (ScaleReadingsSpec.linearScaleReadings V L) N ν)
    (hT : PhaseClassSpec.IsTight (fun j => (N j : ℕ)) ⟨fun j => (N j).pos, hν.1⟩
      (fun j n k => xi D G V L j n (b k))) :
    ExtractSpec.TightLaws (fun j => (ShiftLimits.ProcessSpec.uniformPrefix (N j)).map
      (fun n => ((fun k => xi D G V L j n (b k)),
        (fun k => rotatedXi D G V L j n (b k)),
        (fun k => rotatedObservation D G V L t j n (b k)),
        ScaleReadingsSpec.linearScaleReadings V L j n) : ℕ → ObservationSite m r)) := by
  let aXi (j n : ℕ) : Coordinates m r := fun k => xi D G V L j n (b k)
  let R := ScaleReadingsSpec.linearScaleReadings V L
  have hx := (Extract.tightNormTails N 0 aXi hν.1).mp hT
  simp only [prefixMarginal] at hx
  have hr := Extract.weakLimitTight _ _ (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    _ _ hν.2 (continuous_apply (0 : ℤ)))
  change ExtractSpec.TightLaws (fun j => ShiftLimits.ProcessSpec.marginal 0
    (ordinaryEmpiricalLaw default (R j) (N j))) at hr
  simp only [prefixMarginal] at hr
  let f (j n : ℕ) : Torus D G × Torus D G :=
    ((scalarTuple D G n)⁻¹, (rotationPhase D G t j n)⁻¹)
  let g (x : (Torus D G × Torus D G) × Coordinates m r × Readings r) :
      ObservationSite m r :=
    (x.2.1, coordinateAction D G b act (x.1.1, x.2.1),
      coordinateAction D G b act (x.1.2, x.2.1), x.2.2)
  have hg : Continuous g := by
    unfold g
    have h := continuous_coordinateAction (r := r) D G b act
    fun_prop
  have ht := tightPrefixMap N _ g hg
    (tightPrefixProduct N f (fun j n => (aXi j n, R j n))
      IsTightMeasureSet.of_compactSpace (tightPrefixProduct N aXi R hx hr))
  convert ht using 3
  rename_i j
  funext n
  dsimp only [Function.comp_apply, g, f]
  refine Prod.ext ?_ ?_
  · rfl
  apply Prod.ext
  · funext k
    change rotatedXi D G V L j n (b k) =
      coordinateAction D G b act ((scalarTuple D G n)⁻¹, aXi j n) k
    rw [coordinateAction_apply D G b act hact _ (xi D G V L j n), ← hright]
    exact congrArg (fun q : E D G V r => q (b k))
      (rotatedXi_eq_action D G V L act rightAct hact hright j n)
  · apply Prod.ext
    swap
    · rfl
    funext k
    change rotatedObservation D G V L t j n (b k) =
      coordinateAction D G b act ((rotationPhase D G t j n)⁻¹, aXi j n) k
    rw [coordinateAction_apply D G b act hact _ (xi D G V L j n), ← hright]
    have he := congrArg (fun q : E D G V r => q (b k))
      (RotatedScale.rotatedObservationAction D G V r L t act rightAct hact hright j n)
    simpa only [map_inv, RotatedScaleSpec.rotation] using he

open CharacterDataSpec ComponentFrequencySpec

private abbrev AdmissibleIndex {s : ℕ} (Γ : Submodule ℤ (CharacterExponent (Fin s))) :=
  RestrictedAdmissibleSpec.AdmissibleMixed (Γ : Set (CharacterExponent (Fin s))) PhaseIndex

private def drawJoint {s m r : ℕ} (N : ℕ+) (t : Fin s → ℝ) (w : Fin s → CompletePhase)
    (p : PhaseIndex → Phase) (O : ℕ → ObservationSite m r) (default : Readings r)
    (n : ℕ) : Joint (Fin s) m r :=
  (((n : ResidueSpecs.profiniteIntValue), (n : ℝ) / (N : ℕ),
    fun h i => BackgroundSpec.frequencyPhase (t i) ((n : ℤ) + h)),
   fun h =>
     let z := (n : ℤ) + h
     ((fun i => (w i).circleExtend z,
       fun i => signedExtension 1 (PhaseCorrectionsSpec.completePart (p i)) z,
       fun i => signedExtension 1 (p i) z),
      signedExtension (0, 0, 0, default) O z))

/-- Keep the already chosen marked limit while adjoining the residual
paths used to evaluate the on-lattice characters. -/
theorem extractComparisonsOfJointLimit {s m r : ℕ}
    (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (t : ℕ → Fin s → ℝ) (w : ℕ → Fin s → CompletePhase)
    (a : ApproximationData m r) (O : ℕ → ℕ → ObservationSite m r)
    (default : Readings r) (μ : ProbabilityMeasure (Joint (Fin s) m r))
    (Γ : Submodule ℤ (CharacterExponent (Fin s)))
    (ht : BackgroundSpec.HasPolynomialFrequencyGrowth N t)
    (hΓ : ∀ u ∈ Γ, FixedCharacterDistance N (fun j => characterMonomial (w j) u) (fun _ => 0))
    (ha : ∀ i, IsRestrictedPhaseRow (fun j => (N j : ℕ)) (fun j => a.phase j i))
    (hμ : Tendsto (fun j => empirical (N j) (t j) (w j) (a.phase j) (O j) default)
      atTop (𝓝 μ)) :
    let l (j : ℕ) (i : PhaseIndex) := completePhase (a.phase j i)
    let obs (j : ℕ) := drawJoint (N j) (t j) (w j) (a.phase j) (O j) default
    ∃ (φ : ℕ → ℕ) (d : AdmissibleIndex Γ → CharacterComparison)
      (r' : AdmissibleIndex Γ → ℝ) (c η : AdmissibleIndex Γ → Circle)
      (jointResidual : ProbabilityMeasure (RestrictedAdmissibleSpec.SamplePoint s PhaseIndex
        (AdmissibleIndex Γ) (Joint (Fin s) m r))),
      StrictMono φ ∧
      (∀ u, IsCharacterComparisonAlong (N ∘ φ)
        (fun j => mixedCharacter (w (φ j)) (l (φ j)) u.val) (d u) ∧
        ∃ R : ℝ, ∀ j, |(d u).frequency j| ≤ R) ∧
      Tendsto (fun j => RestrictedAdmissibleSpec.sampleLaw (N (φ j)) (w (φ j)) (l (φ j))
        (t (φ j)) d j (obs (φ j))) atTop (𝓝 jointResidual) ∧
      jointResidual.map (fun x => x.1.2.2) = μ ∧
      BackgroundSpec.IsBackgroundLimitAlong (N ∘ φ) (t ∘ φ) (jointResidual.map (fun x => x.1.1)) ∧
      (∀ᵐ x ∂jointResidual.toMeasure, ∀ (h : ℤ) (u : AdmissibleIndex Γ),
        RestrictedAdmissibleSpec.mixedValue (x.1.2.1 h).1 (x.1.2.1 h).2 u.val =
          RestrictedAdmissibleSpec.siteMultiplier (d u) (c u) (η u) (r' u)
            (ResidueSpecs.translateValue h x.1.1.1) x.1.1.2.1 * x.2 h u) := by
  dsimp only
  letI : PolishSpace Circle :=
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  letI : PolishSpace ResidueSpecs.profiniteIntValue :=
    inferInstanceAs (PolishSpace (∀ q : Nat.Primes, OrdinaryV89.PrimeIntegers q))
  obtain ⟨φ, d, r', c, η, jointResidual, hφ, hd, hlim, hmap, hbg, hgraph⟩ :=
    ArithmeticShiftLaws.extractRestrictedAdmissible N (Γ : Set _) w
      (fun j i => completePhase (a.phase j i)) t
      (fun j => drawJoint (N j) (t j) (w j) (a.phase j) (O j) default)
      μ hN ht hΓ (fun i => restrictedCompletePart (ha i)) hμ
  refine ⟨φ, d, r', c, η, jointResidual, hφ, fun u => ⟨(hd u).1, ?_⟩, hlim, hmap, hbg, hgraph⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto (d u).frequency (hd u).2.1).bddAbove
  obtain ⟨S, hS⟩ := (Metric.isBounded_range_of_tendsto (d u).frequency (hd u).2.1).bddBelow
  exact ⟨max R (-S), fun j => abs_le.mpr ⟨by
    have hj := hS (Set.mem_range_self j)
    linarith [le_max_right R (-S)], (hR (Set.mem_range_self j)).trans (le_max_left _ _)⟩⟩

open private integral_with_background from
  MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RestrictedExclusion
open private continuous_moment norm_moment from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Inadmissible

private def exclusionProjection {s m r : ℕ} (x : Joint (Fin s) m r) :
    InadmissibleSpec.JointPoint (Fin s ⊕ PhaseIndex) (Fin s) :=
  (x.1.1, x.1.2.1, fun h => (Sum.elim (x.2 h).1.1 (x.2 h).1.2.1, x.1.2.2 h))

private theorem continuous_exclusionProjection {s m r : ℕ} :
    Continuous (@exclusionProjection s m r) := by
  apply continuous_fst.fst.prodMk
  apply continuous_fst.snd.fst.prodMk
  apply continuous_pi
  intro h
  refine (continuous_pi fun i => ?_).prodMk ((continuous_apply h).comp continuous_fst.snd.snd)
  cases i with
  | inl i => exact (continuous_apply i).comp (((continuous_apply h).comp continuous_snd).fst.fst)
  | inr i => exact (continuous_apply i).comp (((continuous_apply h).comp continuous_snd).fst.snd.fst)

/-- A mixed block character with an off-lattice site has zero integral
against every measurable background event of the augmented limit. -/
theorem offLatticeMoment {s m r : ℕ} (N : ℕ → ℕ+)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop) (v : Fin s → CompletePhase)
    (t : ℕ → Fin s → ℝ) (p : ℕ → PhaseIndex → Phase) (O : ℕ → ℕ → ObservationSite m r)
    (default : Readings r) (μ : ProbabilityMeasure (Joint (Fin s) m r))
    (Γ : Submodule ℤ (CharacterExponent (Fin s)))
    (hI : APhaseEstimatesSpec.PhaseInverseEstimate ∨ Γ = ⊤)
    (hout : ∀ u ∉ Γ, ∀ C : ℕ, ∀ᶠ j in atTop, ¬ ComparisonSucceeds (N j)
      (characterMonomial (removeComponentFrequencies v t j) u) C)
    (hp : ∀ i, IsRestrictedPhaseRow (fun j => (N j : ℕ)) (fun j => p j i))
    (ht : BackgroundSpec.HasPolynomialFrequencyGrowth N t)
    (hμ : Tendsto (fun j => empirical (N j) (t j) (removeComponentFrequencies v t j)
      (p j) (O j) default) atTop (𝓝 μ))
    {k : ℕ} (h : Fin k → ℤ) (a : Fin k → CharacterExponent (Fin s ⊕ PhaseIndex))
    (hh : Function.Injective h)
    (ha : ∃ i, (Finsupp.sumFinsuppEquivProdFinsupp (a i)).1 ∉ Γ)
    (B : Set (BackgroundSpec.Point (Fin s))) (hB : MeasurableSet B) :
    ∫ x in Prod.fst ⁻¹' B,
      InadmissibleSpec.moment h a (exclusionProjection x) ∂μ.toMeasure = 0 := by
  let e := Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin s)
  let Γ' := Γ.map e.toLinearMap
  have hmem (a : CharacterExponent (Fin s)) : e a ∈ Γ' ↔ a ∈ Γ := by
    constructor
    · rintro ⟨b, hb, hab⟩
      exact e.injective hab ▸ hb
    · intro ha
      exact ⟨a, ha, rfl⟩
  have hI' : APhaseEstimatesSpec.PhaseInverseEstimate ∨ Γ' = ⊤ := by
    rcases hI with hI | hΓ
    · exact Or.inl hI
    · exact Or.inr (by simp [Γ', hΓ, LinearMap.range_eq_top.mpr e.surjective])
  let μ' := μ.map exclusionProjection
  have hl : ShiftLawSpec.IsPrefixLimitAlong N
      (fun j => ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw
        (InadmissibleSpec.jointRow (RestrictedExclusionSpec.augmentedRow v t
          (fun j i => completePhase (p j i)) j) (t j)) (N j)) μ' := by
    refine ⟨hN, ?_⟩
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
      continuous_exclusionProjection).congr fun j => ?_
    rw [empirical, probability_map_comp _ (measurable_of_countable _)
      continuous_exclusionProjection.measurable]
    congr 1
    funext n
    simp only [Function.comp_apply, exclusionProjection]
    congr 2
    funext h'
    apply Prod.ext
    swap
    · rfl
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact signed_complete (completePhase (p j i)) _
  have hz := (ArithmeticShiftLaws.restrictedConditionalMoment N v t Γ'
    (fun j i => completePhase (p j i)) t μ' hI'
    (fun u hu => hout u (fun hm => hu ((hmem u).mpr hm)))
    (fun i => restrictedCompletePart (hp i)) ht hl k h a hh
    (by obtain ⟨i, hi⟩ := ha; exact ⟨i, fun hm => hi ((hmem _).mp hm)⟩)).1
  let bg := @InadmissibleSpec.background (Fin s ⊕ PhaseIndex) (Fin s)
  have hbg : Measurable bg := by unfold bg InadmissibleSpec.background; fun_prop
  let W := B.indicator (fun _ => (1 : ℂ))
  have hW : Measurable W := measurable_const.indicator hB
  have hWb (x) : ‖W x‖ ≤ 1 := by by_cases hx : x ∈ B <;> simp [W, hx]
  have hzero := integral_with_background hbg (continuous_moment h a).measurable
    (fun x => (norm_moment h a x).le) hz hW 1 hWb
  have hf : Measurable (fun x => W (bg x) * InadmissibleSpec.moment h a x) :=
    (hW.comp hbg).mul (continuous_moment h a).measurable
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map continuous_exclusionProjection.measurable.aemeasurable
      hf.aestronglyMeasurable] at hzero
  rw [← integral_indicator (measurable_fst hB)]
  refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans hzero
  by_cases hx : x.1 ∈ B <;> simp [W, bg, InadmissibleSpec.background, exclusionProjection, hx]

open ComplexShiftLimits.EntropySpec (finiteKernelProduct)
open private lawWithParameter from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.JoinPersistence
open private probMap_comp from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy
open private conditionalLaw_map from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

private theorem measurable_mappedKernel {B E F : Type*}
    [MeasurableSpace B] [MeasurableSpace E] [MeasurableSpace F]
    (κ : B → ProbabilityMeasure E) (hκ : Measurable κ)
    (f : E × B → F) (hf : Measurable f) :
    Measurable (fun b => (κ b).map (fun x => f (x, b))) := by
  let K : Kernel B E := ⟨fun b => (κ b).toMeasure, measurable_subtype_coe.comp hκ⟩
  letI : IsMarkovKernel K := ⟨fun b => inferInstanceAs (IsProbabilityMeasure (κ b).toMeasure)⟩
  let Z := (K ×ₖ Kernel.id).map f
  letI : IsMarkovKernel Z := Kernel.IsMarkovKernel.map _ hf
  have hZ (b) : Z b = ((κ b).map (fun x => f (x, b))).toMeasure := by
    rw [show Z b = ((K b).prod (Measure.dirac b)).map f from by
      simp only [Z, Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply]]
    rw [Measure.prod_dirac, Measure.map_map hf measurable_prodMk_right]
    rfl
  have hEq : (fun b => (κ b).map (fun x => f (x, b))) =
      (fun b => (⟨Z b, inferInstance⟩ : ProbabilityMeasure F)) :=
    funext fun b => ProbabilityMeasure.toMeasure_injective (hZ b).symm
  rw [hEq]
  exact Z.measurable.subtype_mk

private theorem measurable_localBase {J : Type} (h : ℤ) :
    Measurable (@localBase J · h) :=
  ((continuous_translate h).measurable.comp measurable_fst).prodMk measurable_snd.fst

private theorem localProduct_transform {J : Type} {m r : ℕ} {E F : Type*}
    [MeasurableSpace E] [MeasurableSpace F] (μ : ProbabilityMeasure (Joint J m r))
    (Y : Joint J m r → Path E) (hY : ∀ h, Measurable (fun x => Y x h))
    (κ : Base → ProbabilityMeasure E) (hκ : HasLocalProduct μ Y κ)
    (f : E × Base → F) (hf : Measurable f) :
    HasLocalProduct μ (fun x h => f (Y x h, localBase x.1 h))
      (fun b => (κ b).map (fun y => f (y, b))) := by
  let P := μ.toMeasure
  let G := MeasurableSpace.comap (Prod.fst : Joint J m r → BackgroundSpec.Point J) inferInstance
  let B := @completedField (Joint J m r) Prod.instMeasurableSpace P G
  let _ : MeasurableSpace (Joint J m r) := Prod.instMeasurableSpace
  let V (x : Joint J m r) (h : ℤ) := localBase x.1 h
  have hB : B ≤ completedField P inferInstance := by
    rintro s ⟨u, hu, he⟩
    exact ⟨u, measurable_fst.comap_le _ hu, he⟩
  have hV (h : ℤ) : Measurable (fun x => V x h) :=
    (measurable_localBase h).comp measurable_fst
  have hVG (h : ℤ) : Measurable[B] (fun x => V x h) := by
    have hb : @Measurable (Joint J m r) (BackgroundSpec.Point J) G _ Prod.fst :=
      measurable_iff_comap_le.mpr le_rfl
    have hv : Measurable[G] (fun x => V x h) := (measurable_localBase h).comp hb
    exact hv.mono le_eventuallyMeasurableSpace le_rfl
  refine ⟨measurable_mappedKernel κ hκ.1 f hf, fun h => ?_, fun H => ?_⟩
  · have h := conditionalLaw_map
      (lawWithParameter hB (hY h) (hV h) (hVG h) (hκ.2.1 h)) hf
    simpa only [probMap_comp _ measurable_prodMk_right hf, Function.comp_def, V] using h
  · let g (q : (H → E) × (H → Base)) (i : H) := f (q.1 i, q.2 i)
    have hg : Measurable g := measurable_pi_iff.mpr fun i =>
      hf.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
    have hVB : Measurable[B] (fun x (i : H) => V x i) :=
      (@measurable_pi_iff (Joint J m r) H (fun _ => Base) B _ _).mpr fun i => hVG i
    have hblock := conditionalLaw_map
      (lawWithParameter hB (measurable_pi_iff.mpr fun i : H => hY i)
        (measurable_pi_iff.mpr fun i : H => hV i) hVB (hκ.2.2 H)) hg
    have he (x : Joint J m r) :
        (((finiteKernelProduct (fun x h => κ (V x h)) H x).map
          (fun y => (y, fun i : H => V x i))).map g) =
        finiteKernelProduct (fun x h => (κ (V x h)).map (fun y => f (y, V x h))) H x := by
      rw [probMap_comp _ measurable_prodMk_right hg]
      apply ProbabilityMeasure.toMeasure_injective
      let f' (i : H) (y : E) := f (y, V x i)
      have hf' (i : H) : Measurable (f' i) := hf.comp measurable_prodMk_right
      let (i : H) : IsProbabilityMeasure (Measure.map (f' i) (κ (V x i) : Measure E)) :=
        inferInstanceAs (IsProbabilityMeasure (((κ (V x i)).map (f' i)) : Measure F))
      exact Measure.pi_map_pi (fun i => (hf' i).aemeasurable)
    simpa only [he, Function.comp_def, V, g] using hblock

private theorem completePhase_apply_of_pos {p : Phase}
    (hp : IsCompletelyMultiplicative p) {n : ℕ} (hn : 0 < n) :
    completePhase p n = p n := by
  obtain ⟨g, hg⟩ := (ArithmeticShiftLaws.completePhase_iff p).mp hp
  have he : completePhase p = g := ShiftLimits.Phase.ext_on_primes
    fun q hq => (ShiftLimits.Phase.ofPrimeValues_apply_prime p q hq).trans (hg q hq.pos)
  exact he ▸ (hg n hn).symm

private theorem coordinateAction_zero {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
    {V : ℕ → A} {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V)) (η : Torus D G) :
    coordinateAction (r := r) D G b act (η, 0) = 0 := by
  ext k l
  simp [coordinateAction]

/-- The exact multiplication identity on each prefix draw passes to
the joint limit as a closed graph relation. -/
theorem rotatedActionOfJointLimit {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
    (V : ℕ → A) {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V))
    (rightAct : B D G →+* Module.End ℂ (E D G V r))
    (hact : ∀ a x, (act a x : A) = (x : A) * (embed D G a : A))
    (hright : ∀ a ξ x, rightAct a ξ x = ξ (act a x))
    {s : ℕ} (e : Retained D G ≃ Fin s)
    (N : ℕ → ℕ+) (L : ℕ → A →ₗ[ℂ] (Fin r → ℂ)) (t : ℕ → Retained D G → ℝ)
    (p : ℕ → PhaseIndex → Phase) (default : Readings r)
    (μ : ProbabilityMeasure (Joint (Fin s) m r))
    (hμ : Tendsto (fun j => empirical (N j) (fun i => t j (e.symm i))
      (removeComponentFrequencies (fun i => completePhase (phase D G (e.symm i)))
        (fun j i => t j (e.symm i)) j) (p j)
      (fun n => ((fun k => xi D G V L j n (b k)),
        (fun k => rotatedXi D G V L j n (b k)),
        (fun k => rotatedObservation D G V L t j n (b k)),
        ScaleReadingsSpec.linearScaleReadings V L j n)) default) atTop (𝓝 μ)) :
    ∀ᵐ x ∂μ.toMeasure, ∀ h : ℤ, (x.2 h).2.2.2.1 =
      coordinateAction D G b act (fun i => (x.2 h).1.1 (e i), (x.2 h).2.2.1) := by
  refine ae_all_iff.mpr fun h => ?_
  let f (x : Joint (Fin s) m r) := (x.2 h).2.2.2.1
  let g (x : Joint (Fin s) m r) :=
    coordinateAction D G b act (fun i => (x.2 h).1.1 (e i), (x.2 h).2.2.1)
  let S := {x | f x = g x}
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by
    apply (continuous_coordinateAction D G b act).comp
    fun_prop
  have hS : IsClosed S := isClosed_eq hf hg
  have he := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ hS
  have hmass (j : ℕ) : ((empirical (N j) (fun i => t j (e.symm i))
      (removeComponentFrequencies (fun i => completePhase (phase D G (e.symm i)))
        (fun j i => t j (e.symm i)) j) (p j)
      (fun n => ((fun k => xi D G V L j n (b k)),
        (fun k => rotatedXi D G V L j n (b k)),
        (fun k => rotatedObservation D G V L t j n (b k)),
        ScaleReadingsSpec.linearScaleReadings V L j n)) default) :
        Measure (Joint (Fin s) m r)) S = 1 := by
    rw [empirical, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (measurable_of_countable _) hS.measurableSet]
    refine (congrArg (ShiftLimits.ProcessSpec.uniformPrefix (N j)).toMeasure
      (Set.eq_univ_of_forall ?_)).trans measure_univ
    intro n
    let z := (n : ℤ) + h
    by_cases hz : 0 < (n : ℤ) + h
    · have hn : 0 < z.toNat := by dsimp only [z]; omega
      change (_ : Coordinates m r) = _
      simp only [f, g, CoreSpec.signedExtension, ite_eq_left hz]
      have hw : (fun i =>
          (removeComponentFrequencies (fun i => completePhase (phase D G (e.symm i)))
            (fun j i => t j (e.symm i)) j (e i)).circleExtend z) =
          scalarTuple D G z.toNat / rotationPhase D G t j z.toNat := by
        funext i
        rw [← signed_complete]
        simp only [CoreSpec.signedExtension, show 0 < z from hz, ite_eq_left]
        change completePhase (phase D G (e.symm (e i))) z.toNat /
            ShiftLimits.Phase.twist (t j (e.symm (e i))) z.toNat =
          phase D G i z.toNat / ShiftLimits.Phase.twist (t j i) z.toNat
        rw [Equiv.symm_apply_apply,
          completePhase_apply_of_pos ((RetainedModule.phases W D G).1 i).1 hn]
      rw [hw]
      funext k
      rw [coordinateAction_apply D G b act hact _ (rotatedXi D G V L j z.toNat), ← hright,
        rotatedObservation_eq_action D G V L t act rightAct hact hright]
    · change (_ : Coordinates m r) = _
      simp only [f, g, CoreSpec.signedExtension, ite_eq_right hz]
      exact (coordinateAction_zero D G b act _).symm
  simp only [hmass, limsup_const] at he
  exact (mem_ae_iff_prob_eq_one hS.measurableSet).mpr (le_antisymm (prob_le_one) he)

open ShiftLawSpec
private theorem norm_circleMonomial {I : Type*} (H : Finset I) (a : I → ℤ)
    (x : I → Circle) : ‖circleMonomial H a x‖ = 1 := by
  simp [ShiftLimits.MomentsSpec.circleMonomial, norm_prod, norm_zpow, Circle.norm_coe]

/-- To identify a conditional law on a countable torus, it suffices to test
characters against every event of the conditioning variable. -/
theorem torusDisintegratesOfMoments {Ω B I : Type*} [MeasurableSpace Ω]
    [MeasurableSpace B] [Countable I] (P : Measure Ω) [IsProbabilityMeasure P]
    (bg : Ω → B) (Y : Ω → I → Circle) (hbg : Measurable bg) (hY : Measurable Y)
    (κ : Kernel B (I → Circle)) [IsMarkovKernel κ]
    (h : ∀ (S : Set B), MeasurableSet S → ∀ (H : Finset I) (a : I → ℤ),
      (∫ x in bg ⁻¹' S, circleMonomial H a (Y x) ∂P) =
        ∫ b in S, ∫ y, circleMonomial H a y ∂κ b ∂P.map bg) :
    Disintegrates P bg Y κ := by
  let μ : ProbabilityMeasure (B × (I → Circle)) :=
    ⟨P.map (fun x => (bg x, Y x)), inferInstance⟩
  let ν : ProbabilityMeasure (B × (I → Circle)) := ⟨P.map bg ⊗ₘ κ, inferInstance⟩
  have hb : μ.map Prod.fst = ν.map Prod.fst := by
    apply ProbabilityMeasure.toMeasure_injective
    change (P.map (fun x => (bg x, Y x))).map Prod.fst = (P.map bg ⊗ₘ κ).fst
    rw [Measure.map_map measurable_fst (hbg.prodMk hY), Measure.fst_compProd]
    rfl
  have he : μ = ν := jointTorusExt μ ν hb fun S hS H a => by
    let M := circleMonomial H a
    have hM : Measurable M :=
      (ComplexShiftLimits.FourierTestsSpec.cylinderMonomial H a).continuous.measurable
    have hleft :
        ∫ x in Prod.fst ⁻¹' S, M x.2 ∂μ.toMeasure =
        ∫ x in bg ⁻¹' S, M (Y x) ∂P := by
      change ∫ x in Prod.fst ⁻¹' S, M x.2 ∂(P.map (fun x => (bg x, Y x))) = _
      rw [Measure.restrict_map (hbg.prodMk hY) (measurable_fst hS)]
      have hm' : Measurable (fun x : B × (I → Circle) => M x.2) :=
        hM.comp measurable_snd
      exact integral_map (hbg.prodMk hY).aemeasurable hm'.aestronglyMeasurable
    have hf : Integrable (fun x : B × (I → Circle) => M x.2) ν.toMeasure :=
      Integrable.of_bound (hM.comp measurable_snd).aestronglyMeasurable 1
        (Eventually.of_forall fun x => (norm_circleMonomial H a x.2).le)
    have hright :
        ∫ x in Prod.fst ⁻¹' S, M x.2 ∂ν.toMeasure =
          ∫ b in S, ∫ y, M y ∂κ b ∂P.map bg := by
      change ∫ x in Prod.fst ⁻¹' S, M x.2 ∂(P.map bg ⊗ₘ κ) = _
      rw [← Set.prod_univ, Measure.setIntegral_compProd hS MeasurableSet.univ hf.integrableOn]
      simp
    exact hleft.trans ((h S hS H a).trans hright.symm)
  exact congrArg ProbabilityMeasure.toMeasure he.symm

private def mergeAugmented {J : Type} {m r : ℕ} (x : Joint J m r) :
    ExtractSpec.Marked ((J → Circle) × PhaseSite J × ObservationSite m r) :=
  (x.1.1, x.1.2.1, fun h => (x.1.2.2 h, x.2 h))

private theorem continuous_mergeAugmented {J : Type} {m r : ℕ} :
    Continuous (@mergeAugmented J m r) := by unfold mergeAugmented; fun_prop

/-- The residue translated to site h, the position, and that site's full
augmented observation have a law independent of h. -/
theorem augmentedMarginalOfJointLimit {J : Type} [Countable J] {m r : ℕ}
    (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (t : ℕ → J → ℝ) (w : ℕ → J → CompletePhase) (p : ℕ → PhaseIndex → Phase)
    (O : ℕ → ℕ → ObservationSite m r) (default : Readings r)
    (μ : ProbabilityMeasure (Joint J m r))
    (hμ : Tendsto (fun j => empirical (N j) (t j) (w j) (p j) (O j) default)
      atTop (𝓝 μ)) (h : ℤ) :
    μ.map (fun x => (localBase x.1 h, x.1.2.2 h, x.2 h)) =
      μ.map (fun x => (centre x.1, x.1.2.2 0, x.2 0)) := by
  let E := (J → Circle) × PhaseSite J × ObservationSite m r
  letI : PolishSpace Circle :=
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  let d : E := defaultSite J default
  let row (j : ℕ) : ℕ → E := augmentedSite (t j) (w j) (p j) (O j)
  let ν : MarkedLaw E := μ.map mergeAugmented
  have hv : IsMarkedShiftLimit d row N ν := by
    refine ⟨id, strictMono_id, hN, ?_⟩
    refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
      continuous_mergeAugmented).congr fun j => ?_
    rw [← augmentedSiteLaw, probability_map_comp _ continuous_splitAugmented.measurable
      continuous_mergeAugmented.measurable]
    have hms : @mergeAugmented J m r ∘ splitAugmented = id := by
      funext x
      rcases x with ⟨z, u, y⟩
      rfl
    rw [hms]
    exact ProbabilityMeasure.toMeasure_injective Measure.map_id
  let Q := ν.map ExtractSpec.expandMarks
  have hQ := Extract.markedExpansion d row N ν hv
  have hstat := (Extract.expandedCollapse d row N Q hQ).2.2.1
  let R (y : ExtractSpec.Zhat × ℝ × E) : Base × E := ((y.1, y.2.1), y.2.2)
  have hR : Measurable R := by unfold R; fun_prop
  have hh := congrArg (fun (q : ProbabilityMeasure (ExtractSpec.Zhat × ℝ × E)) => q.map R)
    (marginal_eq_zero Q hstat h)
  have he (a : ℤ) : (ShiftLimits.ProcessSpec.marginal a Q).map R =
      μ.map (fun x => (localBase x.1 a, x.1.2.2 a, x.2 a)) := by
    have hExpand : Measurable (@ExtractSpec.expandMarks E) := by
      refine measurable_pi_iff.mpr fun z => ?_
      exact ((continuous_translate z).measurable.comp measurable_fst).prodMk
        (measurable_snd.fst.prodMk ((measurable_pi_apply z).comp measurable_snd.snd))
    simp only [ShiftLimits.ProcessSpec.marginal, Q, ν]
    rw [probability_map_comp _ (measurable_pi_apply a) hR,
      probability_map_comp _ hExpand (hR.comp (measurable_pi_apply a)),
      probability_map_comp _ continuous_mergeAugmented.measurable
        ((hR.comp (measurable_pi_apply a)).comp hExpand)]
    rfl
  rw [he h, he 0] at hh
  simpa [localBase, centre, ResidueSpecs.translateValue, ComplexShiftLimits.ResidueSpec.translate,
    ComplexShiftLimits.ResidueSpec.diagonal, ResidueSpecs.diagonalValue] using hh

private def complexCharacter {I : Type*} (x : I → Circle) (a : CharacterExponent I) : ℂ :=
  ((CharacterDataSpec.characterMonomial x a : Circle) : ℂ)

private theorem circleMonomial_onFinset {I : Type*} [DecidableEq I]
    (H : Finset I) (a : I → ℤ) (x : I → Circle) :
    complexCharacter x (Finsupp.onFinset H
        (fun i => if i ∈ H then a i else 0) (by simp_all)) =
      circleMonomial H a x := by
  unfold complexCharacter CharacterDataSpec.characterMonomial ShiftLimits.MomentsSpec.circleMonomial
  rw [Finsupp.prod_onFinset]
  · change Circle.coeHom (∏ i ∈ H, x i ^ _) = _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i hi
    rw [ite_eq_left hi]
    exact Circle.coe_zpow (x i) (a i)
  · intro i _
    exact zpow_zero _

private theorem measurable_finiteProduct {B E : Type*} [MeasurableSpace B]
    [MeasurableSpace E] (H : Finset ℤ) (κ : H → B → ProbabilityMeasure E)
    (hκ : ∀ i, Measurable (κ i)) :
    Measurable (fun b => (⟨Measure.pi (fun i : H => (κ i b).toMeasure),
      inferInstance⟩ : ProbabilityMeasure (H → E))) := by
  apply Measurable.subtype_mk
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨v, hv, rfl⟩
  simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod _ (fun i _ =>
    (Measure.measurable_coe (hv i (Set.mem_univ i))).comp (measurable_subtype_coe.comp (hκ i)))

private theorem measurable_character {I : Type*} [Countable I] (a : CharacterExponent I) :
    Measurable (fun x : I → Circle => complexCharacter x a) := by
  unfold complexCharacter CharacterDataSpec.characterMonomial Finsupp.prod
  have hp : Continuous (fun x : I → Circle => ∏ i ∈ a.support, x i ^ a i) :=
    continuous_finsetProd _ fun i _ => (continuous_apply i).zpow _
  exact (continuous_subtype_val.comp hp).measurable

private theorem measurable_kernelMoment {B I : Type*} [MeasurableSpace B] [Countable I]
    (κ : B → ProbabilityMeasure (I → Circle)) (hκ : Measurable κ)
    (a : CharacterExponent I) :
    Measurable (fun b => ∫ y, complexCharacter y a ∂(κ b).toMeasure) := by
  let K : Kernel B (I → Circle) := ⟨fun b => (κ b).toMeasure, measurable_subtype_coe.comp hκ⟩
  letI : IsMarkovKernel K := ⟨fun b => inferInstanceAs (IsProbabilityMeasure (κ b).toMeasure)⟩
  have hf : StronglyMeasurable (fun x : B × (I → Circle) => complexCharacter x.2 a) :=
    ((measurable_character a).comp measurable_snd).stronglyMeasurable
  exact (hf.integral_kernel_prod_right' (κ := K)).measurable

/-- Product character identities with every background event identify the
conditional law of each finite block of torus-valued sites. -/
theorem torusLocalProductOfMoments {J : Type} {m r : ℕ} {I : Type} [Countable I]
    (μ : ProbabilityMeasure (Joint J m r)) (Y : Joint J m r → Path (I → Circle))
    (hY : ∀ h, Measurable (fun x => Y x h)) (κ : Base → ProbabilityMeasure (I → Circle))
    (hκ : Measurable κ)
    (hm : ∀ (H : Finset ℤ) (a : H → CharacterExponent I) (S : Set (BackgroundSpec.Point J)),
      MeasurableSet S →
      (∫ x in Prod.fst ⁻¹' S, ∏ h : H, complexCharacter (Y x h) (a h) ∂μ.toMeasure) =
        ∫ x in Prod.fst ⁻¹' S, ∏ h : H,
          (∫ y, complexCharacter y (a h) ∂(κ (localBase x.1 h)).toMeasure) ∂μ.toMeasure) :
    HasLocalProduct μ Y κ := by
  classical
  let P := μ.toMeasure
  let bg : Joint J m r → BackgroundSpec.Point J := Prod.fst
  have hbg : Measurable bg := measurable_fst
  have hblock (H : Finset ℤ) :
      IsConditionalLaw P (completedField P (MeasurableSpace.comap bg inferInstance))
        (fun x (i : H) => Y x i)
        (finiteKernelProduct (fun x i => κ (localBase x.1 i)) H) := by
    let F := H → I → Circle
    let W := (H × I) → Circle
    let read (x : Joint J m r) (i : H) := Y x i
    let K (b : BackgroundSpec.Point J) : ProbabilityMeasure F :=
      finiteKernelProduct (fun b i => κ (localBase b i)) H b
    have hK : Measurable K :=
      measurable_finiteProduct H (fun i b => κ (localBase b i))
        (fun i => hκ.comp (measurable_localBase i))
    let flatten (y : F) (i : H × I) := y i.1 i.2
    let unflatten (y : W) (i : H) (j : I) := y (i, j)
    have hflat : Measurable flatten := measurable_pi_iff.mpr fun i =>
      (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)
    have hunflat : Measurable unflatten :=
      measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_pi_apply (i, j)
    let k : Kernel (BackgroundSpec.Point J) W :=
      ⟨fun b => ((K b).map flatten).toMeasure,
        (Measure.measurable_map flatten hflat).comp (measurable_subtype_coe.comp hK)⟩
    letI : IsMarkovKernel k := ⟨fun b =>
      inferInstanceAs (IsProbabilityMeasure ((K b).map flatten).toMeasure)⟩
    have hread : Measurable read := measurable_pi_iff.mpr fun i => hY i
    have hD : Disintegrates P bg (flatten ∘ read) k := by
      apply torusDisintegratesOfMoments P bg _ hbg (hflat.comp hread) k
      intro S hS T a
      let U (i : H) := (T.filter (fun ij => ij.1 = i)).image Prod.snd
      let au (i : H) : CharacterExponent I :=
        Finsupp.onFinset (U i) (fun j => if j ∈ U i then a (i, j) else 0) (by simp_all)
      have he (y : F) :
          circleMonomial T a (flatten y) = ∏ i : H, complexCharacter (y i) (au i) := by
        simp_rw [au, circleMonomial_onFinset]
        unfold ShiftLimits.MomentsSpec.circleMonomial
        rw [← Finset.prod_fiberwise T Prod.fst]
        apply Finset.prod_congr rfl
        intro i _
        unfold U
        rw [Finset.prod_image]
        · apply Finset.prod_congr rfl
          intro q hq
          have h := (Finset.mem_filter.mp hq).2
          subst i
          rfl
        · intro x hx y hy hxy
          exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hxy
      have heng (b : BackgroundSpec.Point J) :
          (∫ y, circleMonomial T a y ∂k b) =
            ∏ i : H, ∫ y, complexCharacter y (au i) ∂(κ (localBase b i)).toMeasure := by
        change ∫ y, circleMonomial T a y ∂((K b).map flatten).toMeasure = _
        have hmT : Measurable (circleMonomial T a) :=
          (ComplexShiftLimits.FourierTestsSpec.cylinderMonomial T a).continuous.measurable
        rw [ProbabilityMeasure.toMeasure_map, integral_map hflat.aemeasurable hmT.aestronglyMeasurable]
        simp only [he]
        change (∫ y, ∏ i : H, complexCharacter (y i) (au i) ∂Measure.pi
          (fun i : H => (κ (localBase b i)).toMeasure)) = _
        exact integral_fintype_prod_eq_prod (fun i : H => fun y => complexCharacter y (au i))
      simp only [Function.comp_apply, he]
      have hh := hm H au S hS
      have hm' : Measurable (fun b : BackgroundSpec.Point J => ∏ i : H,
          ∫ y, complexCharacter y (au i) ∂(κ (localBase b i)).toMeasure) :=
        Finset.measurable_prod _ (fun i _ =>
          (measurable_kernelMoment κ hκ (au i)).comp (measurable_localBase i))
      rw [Measure.restrict_map hbg hS]
      refine hh.trans ((integral_map hbg.aemeasurable hm'.aestronglyMeasurable).symm.trans ?_)
      apply integral_congr_ae
      exact Eventually.of_forall fun b => (heng b).symm
    have hL := conditionalLaw_map
      (completedLawOfDisintegration P bg (flatten ∘ read) k hbg (hflat.comp hread) hD) hunflat
    have he (x : Joint J m r) : ((K (bg x)).map flatten).map unflatten = K (bg x) := by
      rw [probMap_comp _ hflat hunflat]
      exact ProbabilityMeasure.toMeasure_injective Measure.map_id
    change IsConditionalLaw P _ (fun x (i : H) => Y x i)
      (fun x => ((K (bg x)).map flatten).map unflatten) at hL
    simp only [he] at hL
    exact hL
  refine ⟨hκ, fun h => ?_, hblock⟩
  let i : ({h} : Finset ℤ) := ⟨h, Finset.mem_singleton_self _⟩
  have he (x : Joint J m r) :
      (finiteKernelProduct (fun x j => κ (localBase x.1 j)) {h} x).map (fun y => y i) =
        κ (localBase x.1 h) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact (measurePreserving_eval (μ := fun j : ({h} : Finset ℤ) =>
      (κ (localBase x.1 j)).toMeasure) i).map_eq
  simpa only [Function.comp_def, he] using conditionalLaw_map (hblock {h}) (measurable_pi_apply i)

open private measurable_multiplier from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RestrictedAdmissible

private def sampleProjection {s : ℕ} {E : Type} {Γ : Submodule ℤ (CharacterExponent (Fin s))}
    (x : RestrictedAdmissibleSpec.SamplePoint s PhaseIndex (AdmissibleIndex Γ) E) :
    InadmissibleSpec.JointPoint (Fin s ⊕ PhaseIndex) (Fin s) :=
  (x.1.1.1, x.1.1.2.1, fun h => (Sum.elim (x.1.2.1 h).1 (x.1.2.1 h).2, x.1.1.2.2 h))

private theorem continuous_sampleProjection {s : ℕ} {E : Type} [TopologicalSpace E]
    {Γ : Submodule ℤ (CharacterExponent (Fin s))} :
    Continuous (@sampleProjection s E Γ) := by
  apply continuous_fst.fst.fst.prodMk
  apply continuous_fst.fst.snd.fst.prodMk
  apply continuous_pi
  intro h
  refine (continuous_pi fun i => ?_).prodMk ((continuous_apply h).comp continuous_fst.fst.snd.snd)
  cases i with
  | inl i => exact (continuous_apply i).comp (((continuous_apply h).comp continuous_fst.snd.fst).fst)
  | inr i => exact (continuous_apply i).comp (((continuous_apply h).comp continuous_fst.snd.fst).snd)

private theorem sampleProjectionLaw {s m r : ℕ}
    (N : ℕ → ℕ+) (t : ℕ → Fin s → ℝ) (w : ℕ → Fin s → CompletePhase)
    (p : ℕ → PhaseIndex → Phase) (O : ℕ → ℕ → ObservationSite m r) (default : Readings r)
    (μ : ProbabilityMeasure (Joint (Fin s) m r)) {Γ : Submodule ℤ (CharacterExponent (Fin s))}
    (d : AdmissibleIndex Γ → CharacterComparison)
    (τ : ProbabilityMeasure (RestrictedAdmissibleSpec.SamplePoint s PhaseIndex
      (AdmissibleIndex Γ) (Joint (Fin s) m r)))
    (hμ : Tendsto (fun j => empirical (N j) (t j) (w j) (p j) (O j) default) atTop (𝓝 μ))
    (hτ : Tendsto (fun j => RestrictedAdmissibleSpec.sampleLaw (N j) (w j)
      (fun i => completePhase (p j i)) (t j) d j
      (drawJoint (N j) (t j) (w j) (p j) (O j) default)) atTop (𝓝 τ)) :
    τ.map sampleProjection = μ.map exclusionProjection := by
  apply tendsto_nhds_unique
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hτ continuous_sampleProjection)
  refine (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ
    continuous_exclusionProjection).congr fun j => ?_
  rw [empirical, RestrictedAdmissibleSpec.sampleLaw,
    probability_map_comp _ (measurable_of_countable _) continuous_sampleProjection.measurable,
    probability_map_comp _ (measurable_of_countable _) continuous_exclusionProjection.measurable]
  congr 1
  funext n
  simp only [Function.comp_apply, sampleProjection, exclusionProjection]
  congr 2
  funext h
  apply Prod.ext
  swap
  · rfl
  funext i
  cases i with
  | inl i => rfl
  | inr i => exact signed_complete (completePhase (p j i)) _

private def rawSite {s m r : ℕ} (x : Joint (Fin s) m r) (h : ℤ) : Fin s ⊕ PhaseIndex → Circle :=
  Sum.elim (x.2 h).1.1 (x.2 h).1.2.1

private theorem measurable_rawSite {s m r : ℕ} (h : ℤ) :
    Measurable (fun x : Joint (Fin s) m r => rawSite x h) := by
  apply measurable_pi_iff.mpr
  intro i
  have hread := (measurable_pi_apply h).comp
    (measurable_snd : Measurable (Prod.snd : Joint (Fin s) m r → _))
  cases i with
  | inl i => exact (measurable_pi_apply i).comp (measurable_fst.fst.comp hread)
  | inr i => exact (measurable_pi_apply i).comp (measurable_fst.snd.fst.comp hread)

private theorem mixedCharacterValue {s : ℕ} (w : Fin s → Circle) (l : PhaseIndex → Circle)
    (a : CharacterExponent (Fin s ⊕ PhaseIndex)) :
    complexCharacter (Sum.elim w l) a =
      ((RestrictedAdmissibleSpec.mixedValue w l
        (Finsupp.sumFinsuppEquivProdFinsupp a) : Circle) : ℂ) := by
  unfold complexCharacter CharacterDataSpec.characterMonomial RestrictedAdmissibleSpec.mixedValue
  conv_lhs => rw [← Finsupp.comapDomain_sumElim_comapDomain a, Finsupp.prod_sumElim]
  rfl

private theorem setIntegral_map_preimage {Ω F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace F] (P : Measure Ω)
    (f : Ω → F) (hf : Measurable f) (S : Set F) (hS : MeasurableSet S)
    (g : F → ℂ) (hg : Measurable g) :
    (∫ x in S, g x ∂P.map f) = ∫ x in f ⁻¹' S, g (f x) ∂P := by
  rw [Measure.restrict_map hf hS]
  exact integral_map hf.aemeasurable hg.aestronglyMeasurable

private theorem onLatticeMoment {s m r : ℕ}
    {Γ : Submodule ℤ (CharacterExponent (Fin s))}
    (d : AdmissibleIndex Γ → CharacterComparison) (r' : AdmissibleIndex Γ → ℝ)
    (c η : AdmissibleIndex Γ → Circle)
    (μ : ProbabilityMeasure (Joint (Fin s) m r))
    (τ : ProbabilityMeasure (RestrictedAdmissibleSpec.SamplePoint s PhaseIndex
      (AdmissibleIndex Γ) (Joint (Fin s) m r)))
    (hmap : τ.map sampleProjection = μ.map exclusionProjection)
    (hMom : RestrictedAdmissibleSpec.HasAdmissibleMoments d r' c η τ)
    (H : Finset ℤ) (a : H → CharacterExponent (Fin s ⊕ PhaseIndex))
    (ha : ∀ i, (Finsupp.sumFinsuppEquivProdFinsupp (a i)).1 ∈ Γ)
    (S : Set (BackgroundSpec.Point (Fin s))) (hS : MeasurableSet S) :
    (∫ x in Prod.fst ⁻¹' S, ∏ i : H, complexCharacter (rawSite x i) (a i) ∂μ.toMeasure) =
      ∫ x in Prod.fst ⁻¹' S, ∏ i : H,
        ((RestrictedAdmissibleSpec.siteMultiplier
          (d ⟨_, ha i⟩) (c ⟨_, ha i⟩) (η ⟨_, ha i⟩) (r' ⟨_, ha i⟩)
          (localBase x.1 i).1 x.1.2.1 : Circle) : ℂ) *
        (∫ y, (y.2 0 ⟨_, ha i⟩ : ℂ) ∂τ.toMeasure) ∂μ.toMeasure := by
  classical
  let a' (i : ℤ) : AdmissibleIndex Γ :=
    if hi : i ∈ H then ⟨Finsupp.sumFinsuppEquivProdFinsupp (a ⟨i, hi⟩), ha ⟨i, hi⟩⟩
    else ⟨0, Γ.zero_mem⟩
  let bg := @InadmissibleSpec.background (Fin s ⊕ PhaseIndex) (Fin s)
  let U := bg ⁻¹' S
  have hb : Measurable bg := by unfold bg InadmissibleSpec.background; fun_prop
  have hU : MeasurableSet U := hb hS
  let F (x : InadmissibleSpec.JointPoint (Fin s ⊕ PhaseIndex) (Fin s)) :=
    ∏ i : H, complexCharacter (x.2.2 i).1 (a i)
  let G (x : InadmissibleSpec.JointPoint (Fin s ⊕ PhaseIndex) (Fin s)) :=
    ∏ i : H, ((RestrictedAdmissibleSpec.siteMultiplier
      (d (a' i)) (c (a' i)) (η (a' i)) (r' (a' i))
      (localBase (bg x) i).1 (bg x).2.1 : Circle) : ℂ) *
      (∫ y, (y.2 0 (a' i) : ℂ) ∂τ.toMeasure)
  have hF : Measurable F := Finset.measurable_prod _ (fun i _ =>
    (measurable_character (a i)).comp (measurable_fst.comp
      ((measurable_pi_apply (i : ℤ)).comp measurable_snd.snd)))
  have hG : Measurable G := by
    apply Finset.measurable_prod
    intro i _
    apply Measurable.mul_const
    exact measurable_subtype_coe.comp
      ((measurable_multiplier (d (a' i)) (c (a' i)) (η (a' i)) (r' (a' i)) i).comp hb)
  have transfer (f : InadmissibleSpec.JointPoint (Fin s ⊕ PhaseIndex) (Fin s) → ℂ)
      (hf : Measurable f) :
      (∫ x in exclusionProjection ⁻¹' U, f (exclusionProjection x) ∂μ.toMeasure) =
      ∫ x in sampleProjection ⁻¹' U, f (sampleProjection x) ∂τ.toMeasure := by
    rw [← setIntegral_map_preimage _ _ continuous_exclusionProjection.measurable U hU f hf,
      ← setIntegral_map_preimage _ _ continuous_sampleProjection.measurable U hU f hf,
      ← ProbabilityMeasure.toMeasure_map, ← ProbabilityMeasure.toMeasure_map, hmap]
  have hcore :
      (∫ x in sampleProjection ⁻¹' U, F (sampleProjection x) ∂τ.toMeasure) =
        ∫ x in sampleProjection ⁻¹' U, G (sampleProjection x) ∂τ.toMeasure := by
    have hU' : (sampleProjection ⁻¹' U) =
        (fun x : RestrictedAdmissibleSpec.SamplePoint s PhaseIndex (AdmissibleIndex Γ)
          (Joint (Fin s) m r) => x.1.1) ⁻¹' S := by
      ext x
      change bg (sampleProjection x) ∈ S ↔ x.1.1 ∈ S
      rfl
    rw [hU']
    simpa only [F, G, sampleProjection, bg, InadmissibleSpec.background,
      localBase, mixedCharacterValue, ← Finset.prod_attach H, Finset.attach_eq_univ,
      show ∀ i : H, (a' i).val = Finsupp.sumFinsuppEquivProdFinsupp (a i) by
        intro i; simp [a', i.property]] using hMom H a' S hS
  refine (transfer F hF).trans (hcore.trans ((transfer G hG).symm.trans ?_))
  apply integral_congr_ae
  exact Eventually.of_forall fun x => Finset.prod_congr rfl (fun i _ => by
    simp [a', bg, InadmissibleSpec.background, exclusionProjection, i.property])

private theorem centreMoment {Ω I : Type*} [MeasurableSpace Ω] [Countable I]
    (P : Measure Ω) [IsProbabilityMeasure P] (B₀ : Ω → Base) (Y : Ω → I → Circle)
    (hB : Measurable B₀) (hY : Measurable Y) (a : CharacterExponent I)
    (S : Set Base) (hS : MeasurableSet S) :
    (∫ x in B₀ ⁻¹' S, complexCharacter (Y x) a ∂P) =
      ∫ b in S, ∫ y, complexCharacter y a ∂condDistrib Y B₀ P b ∂P.map B₀ := by
  let f (x : Base × (I → Circle)) := complexCharacter x.2 a
  let κ := condDistrib Y B₀ P
  have hf : Measurable f := (measurable_character a).comp measurable_snd
  have hint : Integrable f (P.map B₀ ⊗ₘ κ) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun _ => (Circle.norm_coe _).le)
  have hD := compProd_map_condDistrib (μ := P) hB.aemeasurable hY.aemeasurable
  change (P.map B₀ ⊗ₘ κ) = _ at hD
  calc
    _ = ∫ x in S ×ˢ Set.univ, f x ∂P.map (fun x => (B₀ x, Y x)) :=
      (by
        have hS' : (fun x => (B₀ x, Y x)) ⁻¹' (S ×ˢ Set.univ) = B₀ ⁻¹' S := by
          ext x
          simp
        simpa only [hS', f] using
          (setIntegral_map_preimage P _ (hB.prodMk hY) _ (hS.prod MeasurableSet.univ) f hf).symm)
    _ = ∫ x in S ×ˢ Set.univ, f x ∂(P.map B₀ ⊗ₘ κ) := by rw [hD]
    _ = _ := by
      rw [Measure.setIntegral_compProd hS MeasurableSet.univ hint.integrableOn]
      simp [f, κ]

private theorem localBase_zero (J : Type) (b : BackgroundSpec.Point J) :
    localBase b 0 = centre b := by simp [localBase, centre, ResidueSpecs.translateValue,
      ResidueSpecs.diagonalValue]

/-- A common local formula for the character coefficients identifies both
the centre kernel and its finite products over a prescribed background. -/
theorem torusLocalProductOfLocalMoments {J : Type} {m r : ℕ} {I : Type} [Countable I]
    (μ : ProbabilityMeasure (Joint J m r)) (Y : Joint J m r → Path (I → Circle))
    (hY : ∀ h, Measurable (fun x => Y x h))
    (hbase : ∀ h, μ.map (fun x => localBase x.1 h) = μ.map (centre ∘ Prod.fst))
    (M : CharacterExponent I → Base → ℂ)
    (hM : ∀ a, Measurable (M a)) (hMb : ∀ a b, ‖M a b‖ ≤ 1)
    (hm : ∀ (H : Finset ℤ) (a : H → CharacterExponent I) (S : Set (BackgroundSpec.Point J)),
      MeasurableSet S →
      (∫ x in Prod.fst ⁻¹' S, ∏ h : H, complexCharacter (Y x h) (a h) ∂μ.toMeasure) =
        ∫ x in Prod.fst ⁻¹' S, ∏ h : H, M (a h) (localBase x.1 h) ∂μ.toMeasure) :
    ∃ κ : Base → ProbabilityMeasure (I → Circle), HasLocalProduct μ Y κ := by
  let P := μ.toMeasure
  let B₀ : Joint J m r → Base := centre ∘ Prod.fst
  let K := condDistrib (fun x => Y x 0) B₀ P
  let κ (b : Base) : ProbabilityMeasure (I → Circle) := ⟨K b, inferInstance⟩
  have hκ : Measurable κ := K.measurable.subtype_mk
  have hcentre : Measurable (@centre J) := measurable_fst.prodMk measurable_snd.fst
  have hB : Measurable B₀ := hcentre.comp measurable_fst
  let moments (a : CharacterExponent I) (b : Base) :=
    ∫ y, complexCharacter y a ∂(κ b).toMeasure
  have hma (a : CharacterExponent I) : moments a =ᵐ[P.map B₀] M a := by
    have hm' : Measurable (moments a) := measurable_kernelMoment κ hκ a
    have hmb (b : Base) : ‖moments a b‖ ≤ 1 := by
      have h := norm_integral_le_of_norm_le_const (μ := (κ b).toMeasure)
        (Eventually.of_forall fun y => show ‖complexCharacter y a‖ ≤ 1 from (Circle.norm_coe _).le)
      simpa using h
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _
      (Integrable.of_bound hm'.aestronglyMeasurable 1 (Eventually.of_forall hmb))
      (Integrable.of_bound (hM a).aestronglyMeasurable 1 (Eventually.of_forall (hMb a))) ?_
    intro S hS _
    change (∫ b in S, ∫ y, complexCharacter y a ∂K b ∂P.map B₀) = _
    rw [← centreMoment P B₀ _ hB (hY 0) a S hS,
      setIntegral_map_preimage P B₀ hB S hS _ (hM a)]
    let H : Finset ℤ := {0}
    have hs := hm H (fun _ => a) (centre ⁻¹' S) (hcentre hS)
    simpa [H, B₀, ← Set.preimage_comp, localBase_zero] using hs
  refine ⟨κ, torusLocalProductOfMoments μ Y hY κ hκ ?_⟩
  intro H a S hS
  rw [hm H a S hS]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  have hma' (i : H) : ∀ᵐ x ∂P, moments (a i) (localBase x.1 i) = M (a i) (localBase x.1 i) := by
    have hh := congrArg ProbabilityMeasure.toMeasure (hbase i)
    simp only [ProbabilityMeasure.toMeasure_map] at hh
    have h := hma (a i)
    change moments (a i) =ᵐ[P.map B₀] M (a i) at h
    rw [← hh] at h
    exact (ae_map_iff ((measurable_localBase i).comp measurable_fst).aemeasurable
      (measurableSet_eq_fun (measurable_kernelMoment κ hκ (a i)) (hM (a i)))).mp h
  filter_upwards [ae_all_iff.mpr hma'] with x hx
  exact Finset.prod_congr rfl (fun i _ => (hx i).symm)

private theorem admissibleMomentCases {s m r : ℕ}
    (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (t : ℕ → Fin s → ℝ) (w : ℕ → Fin s → CompletePhase)
    (p : ℕ → PhaseIndex → Phase) (O : ℕ → ℕ → ObservationSite m r) (default : Readings r)
    (Γ : Submodule ℤ (CharacterExponent (Fin s)))
    (d : AdmissibleIndex Γ → CharacterComparison) (r' : AdmissibleIndex Γ → ℝ)
    (c η : AdmissibleIndex Γ → Circle)
    (τ : ProbabilityMeasure (RestrictedAdmissibleSpec.SamplePoint s PhaseIndex
      (AdmissibleIndex Γ) (Joint (Fin s) m r)))
    (hd : ∀ a, IsCharacterComparisonAlong N
      (fun j => mixedCharacter (w j) (fun i => completePhase (p j i)) a.val) (d a))
    (hτ : Tendsto (fun j => RestrictedAdmissibleSpec.sampleLaw (N j) (w j)
      (fun i => completePhase (p j i)) (t j) d j
      (drawJoint (N j) (t j) (w j) (p j) (O j) default)) atTop (𝓝 τ))
    (hbg : BackgroundSpec.IsBackgroundLimitAlong N t (τ.map (fun x => x.1.1)))
    (hgraph : ∀ᵐ x ∂τ.toMeasure, ∀ (h : ℤ) (u : AdmissibleIndex Γ),
        RestrictedAdmissibleSpec.mixedValue (x.1.2.1 h).1 (x.1.2.1 h).2 u.val =
          RestrictedAdmissibleSpec.siteMultiplier (d u) (c u) (η u) (r' u)
            (ResidueSpecs.translateValue h x.1.1.1) x.1.1.2.1 * x.2 h u)
    (h : APhaseEstimatesSpec.PhaseResidualFactorization ∨
      (Γ = ⊤ ∧ ∀ u, ∃ b : Circle, RestrictedAdmissibleSpec.ConcentratesAt N
        (residualPhase (d u) (fun j => mixedCharacter (w j)
          (fun i => completePhase (p j i)) u.val)) b)) :
    RestrictedAdmissibleSpec.HasAdmissibleMoments d r' c η τ := by
  letI : PolishSpace Circle :=
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  letI : PolishSpace ResidueSpecs.profiniteIntValue :=
    inferInstanceAs (PolishSpace (∀ q : Nat.Primes, OrdinaryV89.PrimeIntegers q))
  rcases h with hL | ⟨hΓ, hc⟩
  · exact ArithmeticShiftLaws.restrictedAdmissibleMoments hL N (Γ : Set _) w
      (fun j i => completePhase (p j i)) t _ d r' c η τ hd hbg hτ hgraph
  · subst Γ
    exact ArithmeticShiftLaws.restrictedDeterministicMoments N w
      (fun j i => completePhase (p j i)) t _ d r' c η τ hN hτ hc hgraph

private theorem rawPhaseLocalProduct {s m r : ℕ}
    (N : ℕ → ℕ+) (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (v : Fin s → CompletePhase) (t : ℕ → Fin s → ℝ)
    (p : ℕ → PhaseIndex → Phase) (O : ℕ → ℕ → ObservationSite m r) (default : Readings r)
    (μ : ProbabilityMeasure (Joint (Fin s) m r))
    (Γ : Submodule ℤ (CharacterExponent (Fin s)))
    (hI : APhaseEstimatesSpec.PhaseInverseEstimate ∨ Γ = ⊤)
    (hout : ∀ u ∉ Γ, ∀ C : ℕ, ∀ᶠ j in atTop, ¬ ComparisonSucceeds (N j)
      (characterMonomial (removeComponentFrequencies v t j) u) C)
    (hp : ∀ i, IsRestrictedPhaseRow (fun j => (N j : ℕ)) (fun j => p j i))
    (ht : BackgroundSpec.HasPolynomialFrequencyGrowth N t)
    (hμ : Tendsto (fun j => empirical (N j) (t j) (removeComponentFrequencies v t j)
      (p j) (O j) default) atTop (𝓝 μ))
    (d : AdmissibleIndex Γ → CharacterComparison) (r' : AdmissibleIndex Γ → ℝ)
    (c η : AdmissibleIndex Γ → Circle)
    (τ : ProbabilityMeasure (RestrictedAdmissibleSpec.SamplePoint s PhaseIndex
      (AdmissibleIndex Γ) (Joint (Fin s) m r)))
    (hmap : τ.map sampleProjection = μ.map exclusionProjection)
    (hMom : RestrictedAdmissibleSpec.HasAdmissibleMoments d r' c η τ) :
    ∃ κ : Base → ProbabilityMeasure (Fin s ⊕ PhaseIndex → Circle),
      HasLocalProduct μ rawSite κ := by
  classical
  let w := removeComponentFrequencies v t
  let M₀ (u : AdmissibleIndex Γ) (b : Base) :=
    ((RestrictedAdmissibleSpec.siteMultiplier (d u) (c u) (η u) (r' u) b.1 b.2 : Circle) : ℂ) *
      (∫ y, (y.2 0 u : ℂ) ∂τ.toMeasure)
  let M (a : CharacterExponent (Fin s ⊕ PhaseIndex)) (b : Base) : ℂ :=
    if ha : (Finsupp.sumFinsuppEquivProdFinsupp a).1 ∈ Γ then
      M₀ ⟨Finsupp.sumFinsuppEquivProdFinsupp a, ha⟩ b
    else 0
  have hbase (h : ℤ) : μ.map (fun x => localBase x.1 h) = μ.map (centre ∘ Prod.fst) := by
    have he := augmentedMarginalOfJointLimit N hN t w p O default μ hμ h
    have hread (a : ℤ) : Measurable (fun x : Joint (Fin s) m r =>
        (localBase x.1 a, x.1.2.2 a, x.2 a)) :=
      ((measurable_localBase a).comp measurable_fst).prodMk
        (((measurable_pi_apply a).comp measurable_fst.snd.snd).prodMk
          ((measurable_pi_apply a).comp measurable_snd))
    have hh := congrArg (fun q => q.map (Prod.fst : Base × (Fin s → Circle) × _ → Base)) he
    simp only [← localBase_zero (Fin s), probability_map_comp _ (hread _) measurable_fst] at hh
    simpa only [Function.comp_def, localBase_zero] using hh
  have hM (a) : Measurable (M a) := by
    by_cases ha : (Finsupp.sumFinsuppEquivProdFinsupp a).1 ∈ Γ
    · let u : AdmissibleIndex Γ := ⟨_, ha⟩
      let f (b : Base) : BackgroundSpec.Point (Fin s) := (b.1, b.2, fun _ _ => 1)
      have hf : Measurable f := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
      have hMultiplier : Measurable (fun b : Base =>
          RestrictedAdmissibleSpec.siteMultiplier (d u) (c u) (η u) (r' u) b.1 b.2) := by
        have h := (measurable_multiplier (d u) (c u) (η u) (r' u) 0).comp hf
        simpa [f, ResidueSpecs.translateValue, ResidueSpecs.diagonalValue, Function.comp_def] using h
      simp only [M, dite_eq_left ha]
      change Measurable (M₀ u)
      exact (measurable_subtype_coe.comp hMultiplier).mul_const _
    · simpa only [M, dite_eq_right ha] using (measurable_const : Measurable (fun _ : Base => (0 : ℂ)))
  have hMb (a b) : ‖M a b‖ ≤ 1 := by
    by_cases ha : (Finsupp.sumFinsuppEquivProdFinsupp a).1 ∈ Γ
    · simp only [M, dite_eq_left ha, M₀, norm_mul, Circle.norm_coe, one_mul]
      have hh := norm_integral_le_of_norm_le_const (μ := τ.toMeasure)
        (Eventually.of_forall fun y => (Circle.norm_coe (y.2 0 ⟨_, ha⟩)).le)
      simpa using hh
    · simp only [M, dite_eq_right ha, norm_zero, zero_le_one]
  refine torusLocalProductOfLocalMoments μ rawSite measurable_rawSite hbase M hM hMb ?_
  intro H a S hS
  by_cases ha : ∀ i, (Finsupp.sumFinsuppEquivProdFinsupp (a i)).1 ∈ Γ
  · simpa only [M, dite_eq_left (ha _), M₀, localBase] using onLatticeMoment d r' c η μ τ hmap hMom H a ha S hS
  · obtain ⟨i, hi⟩ := not_forall.mp ha
    let e := Fintype.equivFin H
    have hz := offLatticeMoment N hN v t p O default μ Γ hI hout hp ht hμ
      (fun j => (e.symm j : ℤ)) (fun j => a (e.symm j))
      (Subtype.coe_injective.comp e.symm.injective) (by
        refine ⟨e i, ?_⟩
        simpa using hi) S hS
    have he (x : Joint (Fin s) m r) :
        InadmissibleSpec.moment (fun j => (e.symm j : ℤ)) (fun j => a (e.symm j))
          (exclusionProjection x) = ∏ i : H, complexCharacter (rawSite x i) (a i) :=
      Fintype.prod_equiv e.symm _ _ (fun _ => rfl)
    rw [← integral_congr_ae (Eventually.of_forall he), hz]
    symm
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun x => Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [M, dite_eq_right hi])

private def circleOfComplex (z : ℂ) : Circle :=
  if h : ‖z‖ = 1 then ⟨z, mem_sphere_zero_iff_norm.mpr h⟩ else 1

private theorem measurable_circleOfComplex : Measurable circleOfComplex := by
  have h : MeasurableSet {z : ℂ | ‖z‖ = 1} :=
    measurableSet_eq_fun continuous_norm.measurable measurable_const
  have hc : Measurable (fun z : ℂ => if ‖z‖ = 1 then z else (1 : ℂ)) :=
    measurable_id.ite h measurable_const
  have he : (fun z => (circleOfComplex z : ℂ)) =
      (fun z : ℂ => if ‖z‖ = 1 then z else 1) := by
    funext z
    by_cases hz : ‖z‖ = 1 <;> simp [circleOfComplex, hz]
  have hm : Measurable (fun z => (circleOfComplex z : ℂ)) := he.symm ▸ hc
  exact hm.subtype_mk (h := fun z => (circleOfComplex z).property)

private theorem circleOfComplex_coe (z : Circle) : circleOfComplex (z : ℂ) = z := by
  apply Circle.ext
  simp [circleOfComplex, Circle.norm_coe]

private def correctedSite {s : ℕ}
    (table : PhaseIndex → Nat.Primes → ℕ → Circle)
    (x : (Fin s ⊕ PhaseIndex → Circle) × Base) : PhaseSite (Fin s) :=
  (fun i => x.1 (.inl i), fun i => x.1 (.inr i), fun i =>
    circleOfComplex ((x.1 (.inr i) : ℂ) *
      residueCorrection (limitingCorrection (table i)) x.2.1))

private theorem measurable_correctedSite {s : ℕ}
    (table : PhaseIndex → Nat.Primes → ℕ → Circle) :
    Measurable (@correctedSite s table) := by
  apply Measurable.prodMk
  · exact measurable_pi_iff.mpr fun i => (measurable_pi_apply (Sum.inl i : Fin s ⊕ PhaseIndex)).comp measurable_fst
  apply Measurable.prodMk
  · exact measurable_pi_iff.mpr fun i => (measurable_pi_apply (Sum.inr i : Fin s ⊕ PhaseIndex)).comp measurable_fst
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_circleOfComplex.comp
    ((measurable_subtype_coe.comp ((measurable_pi_apply (Sum.inr i : Fin s ⊕ PhaseIndex)).comp measurable_fst)).mul
      ((ComplexShiftLimits.measurableResidueCorrection _).comp measurable_snd.fst))

private theorem conditionalLaw_observed_congr {Ω E : Type*}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    {B : MeasurableSpace Ω} {X Y : Ω → E} {K : Ω → ProbabilityMeasure E}
    (h : @IsConditionalLaw Ω E mΩ _ P B X K) (he : X =ᵐ[P] Y) :
    @IsConditionalLaw Ω E mΩ _ P B Y K := by
  refine ⟨h.1, fun s hs t ht => (h.2 s hs t ht).trans ?_⟩
  apply measure_congr
  filter_upwards [he] with x hx
  change (x ∈ t ∧ X x ∈ s) = (x ∈ t ∧ Y x ∈ s)
  rw [hx]

private theorem localProduct_observed_congr {J : Type} {m r : ℕ} {E : Type*}
    [MeasurableSpace E] (μ : ProbabilityMeasure (Joint J m r))
    {Y Y' : Joint J m r → Path E} {κ : Base → ProbabilityMeasure E}
    (h : HasLocalProduct μ Y κ) (he : ∀ᵐ x ∂μ.toMeasure, ∀ h, Y x h = Y' x h) :
    HasLocalProduct μ Y' κ := by
  refine ⟨h.1, fun i => conditionalLaw_observed_congr (h.2.1 i) (he.mono fun x hx => hx i),
    fun H => conditionalLaw_observed_congr (h.2.2 H) (he.mono fun x hx => funext fun i => hx i)⟩

open private completed_mono from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel

private theorem centreLaw_of_localProduct {J : Type} {m r : ℕ} {E : Type*}
    [MeasurableSpace E] (μ : ProbabilityMeasure (Joint J m r))
    {Y : Joint J m r → Path E} {κ : Base → ProbabilityMeasure E}
    (h : HasLocalProduct μ Y κ) : IsCentreLaw μ Y κ := by
  have hc : Measurable (@centre J) := measurable_fst.prodMk measurable_snd.fst
  have hle : (MeasurableSpace.comap (centre ∘ Prod.fst : Joint J m r → Base) inferInstance) ≤
      MeasurableSpace.comap (Prod.fst : Joint J m r → BackgroundSpec.Point J) inferInstance := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := hs
    exact ⟨centre ⁻¹' t, hc ht, rfl⟩
  have h₀ := h.2.1 0
  simp only [localBase_zero] at h₀
  refine ⟨?_, fun s hs t ht => h₀.2 s hs t (completed_mono hle _ ht)⟩
  exact (h.1.comp (measurable_iff_comap_le.mpr le_rfl)).mono
    le_eventuallyMeasurableSpace le_rfl

private theorem decodedLocalProducts {A : Type*} [CommRing A] [Algebra ℂ A]
    {W : Subalgebra ℂ A} (D : LocalFactorDecomposition W) (G : ℕ → W)
    {V : ℕ → A} {m r : ℕ} (b : Module.Basis (Fin m) ℂ (M D G V))
    (act : B D G →+* Module.End ℂ (M D G V))
    {s : ℕ} (e : Retained D G ≃ Fin s) (μ : ProbabilityMeasure (Joint (Fin s) m r))
    (table : PhaseIndex → Nat.Primes → ℕ → Circle)
    (recover : (PhaseIndex → Circle) → Coordinates m r) (hm : Measurable recover)
    (hrec : ∀ᵐ x ∂μ.toMeasure, ∀ h, (x.2 h).2.2.1 = recover (x.2 h).1.2.2)
    (hcor : ∀ᵐ x ∂μ.toMeasure, ∀ h i, ((x.2 h).1.2.2 i : ℂ) =
      ((x.2 h).1.2.1 i : ℂ) * residueCorrection (limitingCorrection (table i)) (localBase x.1 h).1)
    (hAct : ∀ᵐ x ∂μ.toMeasure, ∀ h, (x.2 h).2.2.2.1 =
      coordinateAction D G b act (fun i => (x.2 h).1.1 (e i), (x.2 h).2.2.1))
    (κ : Base → ProbabilityMeasure (Fin s ⊕ PhaseIndex → Circle))
    (hκ : HasLocalProduct μ rawSite κ) :
    ∃ (σ : Base → ProbabilityMeasure (PhaseSite (Fin s)))
      (ρ : Base → ProbabilityMeasure (Coordinates m r)),
      HasLocalProduct μ (fun x h => (x.2 h).1) σ ∧
      HasLocalProduct μ (fun x h => (x.2 h).2.2.2.1) ρ := by
  obtain ⟨σ, hσ⟩ : ∃ σ, HasLocalProduct μ (fun x h => (x.2 h).1) σ := by
    refine ⟨_, localProduct_observed_congr μ
      (localProduct_transform μ rawSite measurable_rawSite κ hκ
        (correctedSite table) (measurable_correctedSite table)) ?_⟩
    filter_upwards [hcor] with x hx
    intro h
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    change circleOfComplex (((x.2 h).1.2.1 i : ℂ) * residueCorrection
      (limitingCorrection (table i)) (localBase x.1 h).1) = _
    rw [← hx h i, circleOfComplex_coe]
  let F (x : PhaseSite (Fin s) × Base) :=
    coordinateAction D G b act (fun i => x.1.1 (e i), recover x.1.2.2)
  have hF : Measurable F := (continuous_coordinateAction D G b act).measurable.comp
    ((measurable_pi_iff.mpr fun i => (measurable_pi_apply (e i)).comp measurable_fst.fst).prodMk
      (hm.comp measurable_fst.snd.snd))
  refine ⟨σ, _, hσ, localProduct_observed_congr μ
    (localProduct_transform μ (fun x h => (x.2 h).1)
      (fun h => measurable_fst.comp ((measurable_pi_apply h).comp measurable_snd))
      σ hσ F hF) ?_⟩
  filter_upwards [hrec, hAct] with x hx hy
  intro h
  rw [hy h, hx h]

set_option maxHeartbeats 1000000 in
/-- Joint extraction and conditional products for the rotated retained observations. -/
theorem rotatedProduct : rotatedProductStatement := by
  intro A _ _ _ V Q W D G hV hQ hW hG hG' r m b N L H hT J e t Γ v tFin w
    ht hΓ hout hI default ν hν X aXi Y
  let R := ScaleReadingsSpec.linearScaleReadings V L
  let O (j n : ℕ) : ObservationSite m r := (aXi j n, X j n, Y j n, R j n)
  obtain ⟨a, ha⟩ := approximationDataOfObservation RestrictedApprox.restrictedApprox
    V Q W D G hV hQ hW hG hG' r m b (fun j => (N j : ℕ)) L H hT
  obtain ⟨act, rightAct, hact, hright⟩ :=
    RetainedModule.actions V Q W D G r hV hQ hW
  have hXi := ArithmeticShiftLaws.scaleTight V hV Q hQ W hW D G hG hG' r
    (fun j => (N j : ℕ)) H L hT 1 le_rfl m b
  have hO := tightRotatedObservations D G V b N L t act rightAct hact hright default ν hν
    (by simpa only [one_mul, Nat.floor_natCast] using hXi)
  obtain ⟨φ₁, c, table, C, hφ₁, hc, htable, hC⟩ :=
    extractParameters ha (fun j i n => rotationPhase D G t j n i)
  obtain ⟨φ₂, μ, hφ₂, hμ₀⟩ := extractJointRotatedLaw
    (N ∘ φ₁) (H.2.comp hφ₁.tendsto_atTop) (tFin ∘ φ₁) (w ∘ φ₁) (a.phase ∘ φ₁)
    (O ∘ φ₁) default (hO.subset (by rintro _ ⟨j, rfl⟩; exact ⟨φ₁ j, rfl⟩))
  let φ₀ := φ₁ ∘ φ₂
  have hφ₀ : StrictMono φ₀ := hφ₁.comp hφ₂
  let a₀ : ApproximationData m r := ⟨a.test, a.terms, a.coeff ∘ φ₀, a.phase ∘ φ₀⟩
  have ht₀ : BackgroundSpec.HasPolynomialFrequencyGrowth (N ∘ φ₀) (tFin ∘ φ₀) := by
    intro i
    obtain ⟨K, hK, hKi⟩ := ht (e.symm i)
    exact ⟨K, hK, fun j => hKi (φ₀ j)⟩
  have hΓ₀ (u) (hu : u ∈ Γ) : FixedCharacterDistance (N ∘ φ₀)
      (fun j => characterMonomial ((w ∘ φ₀) j) u) (fun _ => 0) := by
    obtain ⟨q, χ, K, hK⟩ := hΓ u hu
    exact ⟨q, χ, K, hφ₀.tendsto_atTop.eventually hK⟩
  have ha₀ (i : PhaseIndex) :
      IsRestrictedPhaseRow (fun j => (N (φ₀ j) : ℕ)) (fun j => a₀.phase j i) := by
    obtain ⟨hm, K, u, hu⟩ := ha.2.1 i
    exact ⟨fun j => hm (φ₀ j), K, u ∘ φ₀, fun j => hu (φ₀ j)⟩
  obtain ⟨φ₃, d, r', c', η, jointResidual, hφ₃, hd, hResidual, hmap, hbg, hgraph⟩ :=
    extractComparisonsOfJointLimit (N ∘ φ₀) (H.2.comp hφ₀.tendsto_atTop)
      (tFin ∘ φ₀) (w ∘ φ₀) a₀ (O ∘ φ₀) default μ Γ ht₀ hΓ₀ ha₀ hμ₀
  let φ := φ₀ ∘ φ₃
  have hφ : StrictMono φ := hφ₀.comp hφ₃
  have hμ : Tendsto (fun j => empirical (N (φ j)) (tFin (φ j)) (w (φ j))
        (a.phase (φ j)) (O (φ j)) default) atTop (𝓝 μ) :=
    hμ₀.comp hφ₃.tendsto_atTop
  have hc' (i) : Tendsto (fun j => a.coeff (φ j) i) atTop (𝓝 (c i)) :=
    (hc i).comp (hφ₂.tendsto_atTop.comp hφ₃.tendsto_atTop)
  have htab (i p k) : Tendsto (fun j => a.phase (φ j) i (p.val ^ k)) atTop (𝓝 (table i p k)) :=
    (htable i p k).comp (hφ₂.tendsto_atTop.comp hφ₃.tendsto_atTop)
  obtain ⟨recover, hrecover, hrec⟩ := recoverObservationOfJointLimit N H.2 tFin w a O
    default ha φ hφ c hc' μ hμ
  have hcor := phaseCorrectionsOfJointLimit (N ∘ φ) (H.2.comp hφ.tendsto_atTop)
    (tFin ∘ φ) (w ∘ φ) (a.phase ∘ φ) (O ∘ φ) default table
    (fun j i => (ha.2.1 i).1 (φ j)) htab μ hμ
  let Independence : Prop :=
    APhaseEstimatesSpec.PhaseResidualFactorization ∨
      (Γ = ⊤ ∧ ∀ u, ∃ c₀ : Circle, RestrictedAdmissibleSpec.ConcentratesAt (N ∘ φ)
        (residualPhase (d u)
          (fun j => mixedCharacter (w (φ j))
            (fun i => completePhase (a.phase (φ j) i)) u.val)) c₀)
  obtain ⟨ρ, hρ, hprod⟩ : ∃ ρ : Base → ProbabilityMeasure (Coordinates m r),
      IsCentreLaw μ (fun x h => (x.2 h).2.2.2.1) ρ ∧
      (Independence → ∃ σ : Base → ProbabilityMeasure (PhaseSite J),
        HasLocalProduct μ (fun x h => (x.2 h).1) σ ∧
        HasLocalProduct μ (fun x h => (x.2 h).2.2.2.1) ρ) := by
    classical
    by_cases hInd : Independence
    · have hN := H.2.comp hφ.tendsto_atTop
      have hMom := admissibleMomentCases (N ∘ φ) hN (tFin ∘ φ) (w ∘ φ)
        (a.phase ∘ φ) (O ∘ φ) default Γ d r' c' η jointResidual
        (fun u => (hd u).1) hResidual hbg hgraph hInd
      have hProjection := sampleProjectionLaw (N ∘ φ) (tFin ∘ φ) (w ∘ φ)
        (a.phase ∘ φ) (O ∘ φ) default μ d jointResidual hμ hResidual
      have hout' (u) (hu : u ∉ Γ) (C : ℕ) := hφ.tendsto_atTop.eventually (hout u hu C)
      obtain ⟨κ, hκ⟩ := rawPhaseLocalProduct (N ∘ φ) hN v (tFin ∘ φ)
        (a.phase ∘ φ) (O ∘ φ) default μ Γ hI hout'
        (fun i => ha₀ i |>.elim fun hm ⟨K, u, hu⟩ =>
          ⟨fun j => hm (φ₃ j), K, u ∘ φ₃, fun j => hu (φ₃ j)⟩)
        hbg.1 hμ d r' c' η jointResidual hProjection hMom
      have hAction := rotatedActionOfJointLimit D G V b act rightAct hact hright e
        (N ∘ φ) (L ∘ φ) (t ∘ φ) (a.phase ∘ φ) default μ hμ
      obtain ⟨σ, ρ, hσ, hρ⟩ := decodedLocalProducts D G b act e μ table recover hrecover
        hrec hcor hAction κ hκ
      exact ⟨ρ, centreLaw_of_localProduct μ hρ, fun _ => ⟨σ, hσ, hρ⟩⟩
    · obtain ⟨ρ, _, hρ⟩ := centreLawExists μ
      exact ⟨ρ, hρ, fun h => (hInd h).elim⟩
  have hf := readingsPreserved N tFin w a.phase O default ν hν.2 φ hφ μ hμ
  refine ⟨a, φ, c, table, C, d, μ, recover, ρ, ha, hφ, hc', htab, ?_, hd, hμ, hf,
    hrecover, ?_, hρ, hprod⟩
  · intro p
    exact (hC p).comp (hφ₂.tendsto_atTop.comp hφ₃.tendsto_atTop)
  · filter_upwards [hrec, hcor] with x hx hy
    exact fun h => ⟨hx h, hy h⟩

end
end ArithmeticShiftLaws.RotatedProduct
