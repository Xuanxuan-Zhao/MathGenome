import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CenterHullRounding
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Base
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bern
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.ProbabilityMassFunction.Constructions

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace LocalUniformity.CenterHullRounding

noncomputable section

open CenterHullRoundingSpec PairingSpec

private theorem mem_mul_of_mem_divide (I : ShortInterval) {p : ℕ} (hp : 0 < p)
    {m : ℤ} (hm : m ∈ (I.divide p).integers) :
    (p : ℤ) * m ∈ I.integers := by
  rw [mem_integers] at hm ⊢
  have := (mem_divide I (p : ℝ) (m : ℝ) (by exact_mod_cast hp)).mp hm
  simpa [mul_comm] using this

private theorem divide_divide (I : ShortInterval) (p q : ℝ) :
    (I.divide p).divide q = I.divide (p * q) := by
  simp [ShortInterval.divide, div_div]

private def realAverage (I : ShortInterval) (f : ℤ → ℝ) : ℝ :=
  (∑ n ∈ I.integers, f n) / I.length

private theorem average_real (I : ShortInterval) (W f : ℤ → ℝ) :
    (I.average (fun n => (f n : ℂ)) W).re =
      realAverage I (fun n => W n * f n) := by
  unfold realAverage ShortInterval.average
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_div, Complex.ofReal_re]

private theorem norm_average_le (I : ShortInterval) (hI : 0 < I.length)
    (W g : ℤ → ℝ) (f : IntegerSequence) (hW : ∀ n, 0 ≤ W n)
    (hf : ∀ n ∈ I.integers, ‖f n‖ ≤ g n) :
    ‖I.average f W‖ ≤ realAverage I (fun n => W n * g n) := by
  rw [ShortInterval.average, norm_div, Complex.norm_real, Real.norm_of_nonneg hI.le,
    realAverage]
  apply div_le_div_of_nonneg_right _ hI.le
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW n)]
  exact mul_le_mul_of_nonneg_left (hf n hn) (hW n)

/-- A finite set of concentration tests can be imposed without losing a
large value of a bounded observable with large mean. -/
private theorem exists_draw_of_large_mean
    {Ω J : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω] [Fintype J]
    (m : Measure Ω) [IsProbabilityMeasure m] (F : Ω → ℝ) (err : J → Ω → ℝ)
    (r u B q : ℝ) (hr : 0 < r) (hB : 0 ≤ B)
    (hF : ∀ ω, F ω ≤ B) (hmean : r ≤ ∫ ω, F ω ∂m)
    (hprob : ∀ j, m.real {ω | u < err j ω} ≤ q)
    (hsmall : B * ((Fintype.card J : ℝ) * q) < r / 2) :
    ∃ ω, r / 2 ≤ F ω ∧ ∀ j, err j ω ≤ u := by
  classical
  let bad : Set Ω := ⋃ j, {ω | u < err j ω}
  have hb : MeasurableSet bad := (Set.to_countable bad).measurableSet
  have hbad : m.real bad ≤ (Fintype.card J : ℝ) * q := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hprob j)
  by_contra! hn
  have hbnd ω : F ω ≤ r / 2 + bad.indicator (fun _ => B) ω := by
    by_cases hω : ω ∈ bad
    · rw [Set.indicator_of_mem hω]
      linarith only [hF ω, hr]
    · rw [Set.indicator_of_notMem hω, add_zero]
      apply le_of_not_gt
      intro h
      obtain ⟨j, hj⟩ := hn ω h.le
      exact hω (Set.mem_iUnion.mpr ⟨j, hj⟩)
  have hInt := integral_mono (μ := m) (f := F)
    (g := fun ω => r / 2 + bad.indicator (fun _ => B) ω)
    Integrable.of_finite Integrable.of_finite hbnd
  rw [integral_add (integrable_const _) Integrable.of_finite, integral_const, probReal_univ,
    one_smul, integral_indicator_const B hb, smul_eq_mul, mul_comm (m.real bad) B] at hInt
  linarith only [hmean, hInt, hsmall, mul_le_mul_of_nonneg_left hbad hB]

private theorem uniform_deviation_tail
    {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    (m : Measure Ω) [IsProbabilityMeasure m] (Y : ι → Ω → ℂ) (B u : ℝ)
    (hB : 0 ≤ B) (hu : 0 < u) (hY : ∀ j ω, ‖Y j ω‖ ≤ B)
    (hInd : iIndepFun Y m) :
    m.real {ω | u < ‖∑ j, (Y j ω - ∫ x, Y j x ∂m)‖} ≤
      BernSpec.tailBound 4 (1 / 32) (2 * B) ((Fintype.card ι : ℝ) * (2 * B)^2) u := by
  classical
  let Y' : ι → Ω → ℂ := fun j ω => Y j ω - ∫ x, Y j x ∂m
  have hInd' : iIndepFun Y' m :=
    hInd.comp (fun j z => z - ∫ x, Y j x ∂m) (fun j => measurable_id.sub_const _)
  have hmean j : ∫ ω, Y' j ω ∂m = 0 := by
    simp [Y', integral_sub Integrable.of_finite (integrable_const _), integral_const,
      probReal_univ]
  have hnorm j : ‖∫ ω, Y j ω ∂m‖ ≤ B :=
    (norm_integral_le_integral_norm _).trans (by
      simpa using integral_mono (μ := m) (f := fun x => ‖Y j x‖) (g := fun _ => B)
        Integrable.of_finite (integrable_const _) (hY j))
  have hY' j ω : ‖Y' j ω‖ ≤ 2 * B := by
    have := (norm_sub_le (Y j ω) (∫ x, Y j x ∂m)).trans (add_le_add (hY j ω) (hnorm j))
    simpa [Y', two_mul] using this
  have hBounds :
      BernSpec.Bounds m Y' (2 * B) ((Fintype.card ι : ℝ) * (2 * B) ^ 2) := by
    refine ⟨fun j => Eventually.of_forall (hY' j), ?_⟩
    have hh j : (∫ ω, ‖Y' j ω‖ ^ 2 ∂m) ≤ (2 * B) ^ 2 := by
      simpa using integral_mono (μ := m) (f := fun ω => ‖Y' j ω‖ ^ 2)
        (g := fun _ => (2 * B) ^ 2) Integrable.of_finite (integrable_const _)
        (fun ω => pow_le_pow_left₀ (norm_nonneg _) (hY' j ω) 2)
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hh j)
  exact Bern.complex m Y' hInd' (fun j => measurable_of_countable _) hmean
    _ _ u (by positivity) (by positivity) hu hBounds

private theorem half_sub_mem_sampleHull {I : ShortInterval} {S : Set IntegerSequence}
    {x y : IntervalSample I} (hx : x ∈ SampleHull S I) (hy : y ∈ SampleHull S I) :
    (1 / 2 : ℝ) • (x - y) ∈ SampleHull (signedFamily S) I := by
  let A := sampleOn I '' S
  let B := sampleOn I '' signedFamily S
  have hsub : A ⊆ B := Set.image_mono (Set.subset_union_left)
  have hneg : (fun x : IntervalSample I => -x) '' A ⊆ B := by
    rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
    exact ⟨-F, Or.inr ⟨F, hF, rfl⟩, rfl⟩
  have hy' : -y ∈ SampleHull (signedFamily S) I := by
    have hcl : (fun x : IntervalSample I => -x) '' closure (convexHull ℝ A) ⊆
        closure ((fun x : IntervalSample I => -x) '' convexHull ℝ A) :=
      image_closure_subset_closure_image continuous_neg
    apply closure_mono ?_ (hcl ⟨y, hy, rfl⟩)
    have hh := (-(LinearMap.id : IntervalSample I →ₗ[ℝ] IntervalSample I)).image_convexHull A
    change (fun x : IntervalSample I => -x) '' convexHull ℝ A = _ at hh
    rw [hh]
    exact convexHull_mono hneg
  have hc : Convex ℝ (SampleHull (signedFamily S) I) := (convex_convexHull _ _).closure
  simpa [smul_sub, sub_eq_add_neg] using
    hc (closure_mono (convexHull_mono hsub) hx) hy' (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)

private theorem approximate_sample_mixture {I : ShortInterval} {S : Set IntegerSequence}
    {x : IntervalSample I} (hx : x ∈ SampleHull S I) {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : Type) (_ : Fintype α) (w : α → ℝ) (u : α → IntegerSequence),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, u j ∈ S) ∧
      ∀ n : I.integers, ‖(∑ j, w j • u j n) - x n‖ < ε := by
  classical
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.mp hx ε hε
  obtain ⟨α, hα, w, u, hw, hw', hu, hmean⟩ := mem_convexHull_iff_exists_fintype.mp hy
  choose F hF hFu using hu
  refine ⟨α, hα, w, F, hw, hw', hF, fun n => ?_⟩
  have he j : F j n = u j n := congrFun (hFu j) n
  simp only [he]
  have hym : (∑ j, w j • u j n) = y n := by
    rw [← hmean, Finset.sum_apply]
    rfl
  rw [hym]
  exact (norm_le_pi_norm (y - x) n).trans_lt (by simpa [dist_eq_norm, norm_sub_rev] using hd)

private def finiteLaw {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∀ j, 0 ≤ w j)
    (h₁ : ∑ j, w j = 1) : PMF α :=
  PMF.ofFintype (fun j => ENNReal.ofReal (w j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hw j), h₁, ENNReal.ofReal_one])

private theorem finiteLaw_integral {α E : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (w : α → ℝ) (hw : ∀ j, 0 ≤ w j) (h₁ : ∑ j, w j = 1) (F : α → E) :
    (∫ j, F j ∂(finiteLaw w hw h₁).toMeasure) = ∑ j, w j • F j := by
  rw [PMF.integral_eq_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [finiteLaw, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw j)]

private theorem integral_finiteLaw_eval {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (α : ι → Type*) [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)]
    (w : ∀ i, α i → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hw₁ : ∀ i, ∑ j, w i j = 1)
    (i : ι) (f : α i → E) :
    let m : ∀ i, Measure (α i) := fun i => (finiteLaw (w i) (hw i) (hw₁ i)).toMeasure
    (∫ ω : ∀ i, α i, f (ω i) ∂Measure.pi m) = ∑ j, w i j • f j := by
  let m : ∀ i, Measure (α i) := fun i => (finiteLaw (w i) (hw i) (hw₁ i)).toMeasure
  let μ := Measure.pi m
  have (i : ι) : IsProbabilityMeasure (m i) := PMF.toMeasure.isProbabilityMeasure _
  calc
    _ = ∫ x, f x ∂Measure.map (fun ω : ∀ i, α i => ω i) μ :=
      (integral_map (measurable_pi_apply i).aemeasurable
        (Integrable.of_finite : Integrable f _).aestronglyMeasurable).symm
    _ = ∫ x, f x ∂m i := by
      rw [show Measure.map (fun ω : ∀ i, α i => ω i) μ = m i from (measurePreserving_eval m i).map_eq]
    _ = _ := finiteLaw_integral _ _ _ _

set_option linter.style.haveILetI false in
private theorem exists_draw_of_weighted_family
    {ι J : Type*} [Fintype ι] [Fintype J] (α : ι → Type*) [∀ i, Fintype (α i)]
    (w : ∀ i, α i → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hw₁ : ∀ i, ∑ j, w i j = 1)
    (F : ∀ i, α i → ℝ) (Y : J → ∀ i, α i → ℂ)
    (r u B D : ℝ) (hr : 0 < r) (hu : 0 < u) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hF : ∀ ω : (∀ i, α i), (∑ i, F i (ω i)) ≤ B) (hmean : r ≤ ∑ i, ∑ j, w i j * F i j)
    (hY : ∀ k i j, ‖Y k i j‖ ≤ D)
    (hsmall : B * ((Fintype.card J : ℝ) *
      BernSpec.tailBound 4 (1 / 32) (2 * D) ((Fintype.card ι : ℝ) * (2 * D)^2) u) < r / 2) :
    ∃ ω : ∀ i, α i, r / 2 ≤ ∑ i, F i (ω i) ∧ ∀ k,
      ‖∑ i, (Y k i (ω i) - ∑ j, w i j • Y k i j)‖ ≤ u := by
  classical
  letI : ∀ i, MeasurableSpace (α i) := fun _ => ⊤
  letI : ∀ i, MeasurableSingletonClass (α i) := fun _ => ⟨fun _ => trivial⟩
  let m (i : ι) : Measure (α i) := (finiteLaw (w i) (hw i) (hw₁ i)).toMeasure
  let (i : ι) : IsProbabilityMeasure (m i) := PMF.toMeasure.isProbabilityMeasure _
  let Ω := ∀ i, α i
  let μ := Measure.pi m
  have hmeanR (i : ι) : (∫ ω : Ω, F i (ω i) ∂μ) = ∑ j, w i j * F i j :=
    integral_finiteLaw_eval α w hw hw₁ i (F i)
  have hmeanC (k : J) (i : ι) : (∫ ω : Ω, Y k i (ω i) ∂μ) = ∑ j, w i j • Y k i j :=
    integral_finiteLaw_eval α w hw hw₁ i (Y k i)
  let FO (ω : Ω) := ∑ i, F i (ω i)
  let err (k : J) (ω : Ω) := ‖∑ i, (Y k i (ω i) - ∑ j, w i j • Y k i j)‖
  have hm : r ≤ ∫ ω, FO ω ∂μ := by
    unfold FO
    rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
    rw [Finset.sum_congr rfl (fun i _ => hmeanR i)]
    exact hmean
  have hprob (k : J) :
      μ.real {ω | u < err k ω} ≤
        BernSpec.tailBound 4 (1 / 32) (2 * D) ((Fintype.card ι : ℝ) * (2 * D)^2) u := by
    have hInd : iIndepFun (fun i (ω : Ω) => Y k i (ω i)) μ :=
      iIndepFun_pi fun i => (measurable_of_countable (Y k i)).aemeasurable
    have hb := uniform_deviation_tail μ (fun i (ω : Ω) => Y k i (ω i)) D u hD hu
      (fun i ω => hY k i (ω i)) hInd
    refine le_trans ?_ hb
    refine measureReal_mono ?_ (measure_ne_top μ _)
    intro ω hω
    change u < ‖∑ i, (Y k i (ω i) - ∫ x : Ω, Y k i (x i) ∂μ)‖
    have he : (∑ i, (Y k i (ω i) - ∫ x : Ω, Y k i (x i) ∂μ)) =
        ∑ i, (Y k i (ω i) - ∑ j, w i j • Y k i j) :=
      Finset.sum_congr rfl fun i _ => congrArg (Y k i (ω i) - ·) (hmeanC k i)
    rw [he]
    exact hω
  exact exists_draw_of_large_mean μ FO err r u B _ hr hB hF hm hprob hsmall

private theorem approximate_difference_mixtures {I : ShortInterval} {s : Finset ℕ}
    {S : Set IntegerSequence} {x : GridArray} (hx : InGridDifference S I s x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (α : s → Type) (_ : ∀ p, Fintype (α p)) (w : ∀ p, α p → ℝ)
      (u : ∀ p, α p → IntegerSequence),
      (∀ p j, 0 ≤ w p j) ∧ (∀ p, ∑ j, w p j = 1) ∧
      (∀ p j, u p j ∈ signedFamily S) ∧
      ∀ p : s, ∀ n ∈ (I.divide p.val).integers,
        ‖(∑ j, w p j • u p j n) - (1 / 2 : ℝ) • x p.val n‖ < ε := by
  classical
  have hex (p : s) :
      ∃ (α : Type) (_ : Fintype α) (w : α → ℝ) (u : α → IntegerSequence),
        (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧ (∀ j, u j ∈ signedFamily S) ∧
        ∀ n : (I.divide p.val).integers,
          ‖(∑ j, w j • u j n) - (1 / 2 : ℝ) • x p.val n‖ < ε := by
    obtain ⟨a, ha, b, hb, he⟩ := hx p.val p.property
    have hh : (1 / 2 : ℝ) • sampleOn (I.divide p.val) (x p.val) ∈
        SampleHull (signedFamily S) (I.divide p.val) := by
      rw [he]
      exact half_sub_mem_sampleHull ha hb
    exact approximate_sample_mixture hh hε
  choose α hα w u hp hsum hmem happ using hex
  exact ⟨α, hα, w, u, hp, hsum, hmem, fun p n hn => happ p ⟨n, hn⟩⟩

private def averageLinear {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (I : ShortInterval) (W : ℤ → ℝ) (L : ℤ → E →L[ℝ] ℂ) : E →L[ℝ] ℂ :=
  ((I.length : ℂ)⁻¹) • ∑ n ∈ I.integers, (W n : ℂ) • L n

@[simp] private theorem averageLinear_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (I : ShortInterval) (W : ℤ → ℝ) (L : ℤ → E →L[ℝ] ℂ) (x : E) :
    averageLinear I W L x = I.average (fun n => L n x) W := by
  simp [averageLinear, ShortInterval.average, div_eq_mul_inv, mul_comm]

private def conjugateLinear : ℂ →L[ℝ] ℂ := Complex.conjCLE

@[simp] private theorem conjugateLinear_apply (z : ℂ) : conjugateLinear z = conjugate z := rfl

private def oneGridRightLinear (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (x : GridArray) : IntegerSequence →L[ℝ] ℂ :=
  ∑ p ∈ s, ν p • averageLinear (I.divide p) W (fun n =>
    x p n • conjugateLinear.comp (ContinuousLinearMap.proj ((p : ℤ) * n)))

@[simp] private theorem oneGridRightLinear_apply (I : ShortInterval) (s : Finset ℕ)
    (ν : ℕ → ℝ) (W : ℤ → ℝ) (G : IntegerSequence) (x : GridArray) :
    oneGridRightLinear I s ν W x G = oneGrid I s ν W x G := by
  simp [oneGridRightLinear, oneGrid, weightedAverage, smul_eq_mul]
private def massSum (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ) : ℝ :=
  ∑ p ∈ s, ν p * realAverage (I.divide p) W

private theorem mass_eq (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ) :
    oneGridMass I s ν W = massSum I s ν W := by
  change Complex.reCLM (oneGrid I s ν W (fun _ _ => 1) (fun _ => 1)) = _
  simp only [oneGrid, weightedAverage, map_sum, map_smul, Complex.reCLM_apply,
    smul_eq_mul, conjugate, star_one, mul_one, massSum]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  simpa using average_real (I.divide p) W (fun _ => 1)

private theorem oneGrid_bound_by_mass {I : ShortInterval} {s : Finset ℕ} {ν : ℕ → ℝ}
    {W : ℤ → ℝ} (hI : 0 < I.length) (hp : ∀ p ∈ s, 0 < p)
    (hν : ∀ p ∈ s, 0 ≤ ν p) (hW : ∀ n, 0 ≤ W n)
    (x : GridArray) (G : IntegerSequence) {a b : ℝ}
    (ha : 0 ≤ a) (hx : ∀ p ∈ s, ∀ n ∈ (I.divide p).integers, ‖x p n‖ ≤ a)
    (hG : ∀ n ∈ I.integers, ‖G n‖ ≤ b) :
    ‖oneGrid I s ν W x G‖ ≤ (a * b) * massSum I s ν W := by
  have hav p (hps : p ∈ s) :
      ‖(I.divide p).average (fun m => x p m * conjugate (G ((p : ℤ) * m))) W‖ ≤
        (a * b) * realAverage (I.divide p) W := by
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp p hps
    refine (norm_average_le (I.divide p) (div_pos hI hp0) W (fun _ => a * b) _ hW ?_).trans_eq ?_
    · intro n hn
      rw [norm_mul, conjugate, norm_star]
      exact mul_le_mul (hx p hps n hn) (hG _ (mem_mul_of_mem_divide I (hp p hps) hn))
        (norm_nonneg _) ha
    · simp only [realAverage, ← Finset.sum_mul, ← mul_div_assoc]
      ring
  unfold oneGrid weightedAverage massSum
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hps
  simp only [Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hν p hps)]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hav p hps) (hν p hps)

private theorem oneGrid_lipschitz_test {I : ShortInterval} {s : Finset ℕ} {ν : ℕ → ℝ}
    {W : ℤ → ℝ} (hI : 0 < I.length) (hp : ∀ p ∈ s, 0 < p)
    (hν : ∀ p ∈ s, 0 ≤ ν p) (hW : ∀ n, 0 ≤ W n)
    (x : GridArray) (F G : IntegerSequence) {a b : ℝ}
    (ha : 0 ≤ a) (hx : ∀ p ∈ s, ∀ n ∈ (I.divide p).integers, ‖x p n‖ ≤ a)
    (hFG : ∀ n ∈ I.integers, ‖F n - G n‖ ≤ b) :
    ‖oneGrid I s ν W x F - oneGrid I s ν W x G‖ ≤ (a * b) * massSum I s ν W := by
  simpa only [← oneGridRightLinear_apply, ← map_sub] using
    oneGrid_bound_by_mass hI hp hν hW x (F - G) ha hx hFG

private theorem signedFamily_unit {S : Set IntegerSequence}
    (hS : ∀ f ∈ S, OneBoundedOnIntegers f) {f : IntegerSequence} (hf : f ∈ signedFamily S) :
    OneBoundedOnIntegers f := by
  rcases hf with hf | ⟨g, hg, rfl⟩
  · exact hS f hf
  · intro n
    simpa using hS g hg n

private theorem half_grid_unit {I : ShortInterval} {s : Finset ℕ} {S : Set IntegerSequence}
    {x : GridArray} (hS : ∀ f ∈ S, OneBoundedOnIntegers f) (hx : InGridDifference S I s x) :
    GridUnit I s ((1 / 2 : ℝ) • x) := by
  intro p hp n hn
  obtain ⟨a, ha, b, hb, he⟩ := hx p hp
  let J := I.divide p
  have hsubset : sampleOn J '' signedFamily S ⊆ Metric.closedBall (0 : IntervalSample J) 1 := by
    rintro _ ⟨f, hf, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun m => signedFamily_unit hS hf m
  have hHull : SampleHull (signedFamily S) J ⊆ Metric.closedBall (0 : IntervalSample J) 1 :=
    closure_minimal (convexHull_min hsubset (convex_closedBall _ _)) Metric.isClosed_closedBall
  have hh : (1 / 2 : ℝ) • sampleOn J (x p) ∈ SampleHull (signedFamily S) J := by
    change (1 / 2 : ℝ) • sampleOn (I.divide p) (x p) ∈ _
    rw [he]
    exact half_sub_mem_sampleHull ha hb
  have h := hHull hh
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one] at h
  exact h ⟨n, hn⟩

private def oneRowLinear (I : ShortInterval) (ν : ℕ → ℝ) (W : ℤ → ℝ) (p : ℕ)
    (G : IntegerSequence) : IntegerSequence →L[ℝ] ℂ :=
  ν p • averageLinear (I.divide p) W (fun n =>
    conjugate (G ((p : ℤ) * n)) • ContinuousLinearMap.proj n)

@[simp] private theorem oneRowLinear_apply (I : ShortInterval) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (p : ℕ) (G f : IntegerSequence) :
    oneRowLinear I ν W p G f = oneGridRow I ν W p f G := by
  simp [oneRowLinear, oneGridRow, mul_comm]

private def twoRowLinear (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ)
    (p : ℕ) (y : GridArray) : IntegerSequence →L[ℝ] ℂ :=
  ν p • ∑ q ∈ s, ν q • averageLinear (I.divide ((p : ℝ) * q)) W (fun n =>
    conjugate (y q ((p : ℤ) * n)) • ContinuousLinearMap.proj ((q : ℤ) * n))

private theorem twoGrid_eq_rows (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (x y : GridArray) :
    twoGrid I s ν W x y = ∑ p : s, twoRowLinear I s ν W p y (x p) := by
  rw [Finset.sum_coe_sort s (fun p => twoRowLinear I s ν W p y (x p))]
  simp only [twoGrid, twoGridTerm, weightedAverage, twoRowLinear, smul_apply, sum_apply,
    averageLinear_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]

private theorem oneGrid_eq_rows (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (x : GridArray) (G : IntegerSequence) :
    oneGrid I s ν W x G = ∑ p : s, oneRowLinear I ν W p G (x p) := by
  rw [Finset.sum_coe_sort s (fun p => oneRowLinear I ν W p G (x p))]
  simp only [oneRowLinear_apply, oneGridRow, oneGrid, weightedAverage]

private def crossMass (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ) : ℝ :=
  ∑ p ∈ s, ν p * ∑ q ∈ s, ν q * realAverage (I.divide ((p : ℝ) * q)) W

private theorem realAverage_nonneg (I : ShortInterval) (hI : 0 ≤ I.length)
    (W : ℤ → ℝ) (hW : ∀ n, 0 ≤ W n) : 0 ≤ realAverage I W :=
  div_nonneg (Finset.sum_nonneg (fun n _ => hW n)) hI

private theorem twoGrid_bound_by_mass {I : ShortInterval} {s : Finset ℕ} {ν : ℕ → ℝ}
    {W : ℤ → ℝ} (hI : 0 < I.length) (hp : ∀ p ∈ s, 0 < p)
    (hν : ∀ p ∈ s, 0 ≤ ν p) (hW : ∀ n, 0 ≤ W n)
    (x y : GridArray) {ε : ℝ} (hx : ∀ p ∈ s, ∀ n ∈ (I.divide p).integers, ‖x p n‖ ≤ ε)
    (hy : GridUnit I s y) :
    ‖twoGrid I s ν W x y‖ ≤ ε * crossMass I s ν W := by
  have hterm p (hps : p ∈ s) q (hqs : q ∈ s) :
      ‖twoGridTerm I W x y p q‖ ≤ ε * realAverage (I.divide ((p : ℝ) * q)) W := by
    have hp' : 0 < (p : ℝ) := by exact_mod_cast hp p hps
    have hq' : 0 < (q : ℝ) := by exact_mod_cast hp q hqs
    unfold twoGridTerm
    refine (norm_average_le _ (div_pos hI (mul_pos hp' hq')) W (fun _ => ε) _ hW ?_).trans_eq ?_
    · intro n hn
      have hnp : n ∈ ((I.divide p).divide q).integers := by rwa [divide_divide]
      have hnq : n ∈ ((I.divide q).divide p).integers := by rwa [divide_divide, mul_comm]
      rw [norm_mul, conjugate, norm_star]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hy q hqs _
        (mem_mul_of_mem_divide _ (hp p hps) hnq))).trans
        (hx p hps _ (mem_mul_of_mem_divide _ (hp q hqs) hnp))
    · simp only [realAverage, ← Finset.sum_mul, ← mul_div_assoc]
      ring
  unfold twoGrid weightedAverage crossMass
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hps
  rw [norm_smul, Real.norm_of_nonneg (hν p hps), mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (hν p hps)
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hqs
  rw [norm_smul, Real.norm_of_nonneg (hν q hqs), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hterm p hps q hqs) (hν q hqs)

private theorem phase_projection (c : ℂ) (hc : 0 < ‖c‖) :
    ∃ L : ℂ →L[ℝ] ℝ, L c = ‖c‖ ∧ ∀ z, L z ≤ ‖z‖ := by
  let phase := conjugate c / (‖c‖ : ℂ)
  have hphase : ‖phase‖ = 1 := by simp [phase, conjugate, hc.ne']
  refine ⟨Complex.reCLM.comp (phase • ContinuousLinearMap.id ℝ ℂ), ?_, ?_⟩
  · change (phase * c).re = ‖c‖
    rw [show phase * c = ((‖c‖ : ℝ) : ℂ) from ?_, Complex.ofReal_re]
    dsimp [phase]
    rw [div_mul_eq_mul_div, conjugate, ← starRingEnd_apply, Complex.conj_mul', pow_two,
      mul_div_cancel_left₀ _ (by exact_mod_cast hc.ne')]
  · intro z
    change (phase * z).re ≤ ‖z‖
    simpa [norm_mul, hphase] using Complex.re_le_norm (phase * z)

private def assembleRows (s : Finset ℕ) (f : s → IntegerSequence) : GridArray :=
  fun p => if hp : p ∈ s then f ⟨p, hp⟩ else 0

@[simp] private theorem assembleRows_apply {s : Finset ℕ} (f : s → IntegerSequence) (p : s) :
    assembleRows s f p = f p := by simp [assembleRows, p.property]

/-- A single choice of signed rows suffices for the cross pairing and both
collections of net probes. -/
theorem rounding : roundingStatement := by
  classical
  intro I s ν W S x y q net r u ζ D B hI hprime hν hW _hinv hS hx hy hnet
    hr hu _hζ hD hB hcross hrow hBbound hsmall
  have hp (p : ℕ) (hps : p ∈ s) : 0 < p := (hprime p hps).pos
  let xhalf : GridArray := (1 / 2 : ℝ) • x
  have hxhalf : GridUnit I s xhalf := half_grid_unit hS hx
  have hweight (b : Bool) (n : ℤ) : 0 ≤ probeWeight W b n := by
    cases b <;> simp [probeWeight, hW]
  let C := 1 + |crossMass I s ν W| +
    |massSum I s ν (probeWeight W true)| + |massSum I s ν (probeWeight W false)|
  have hC : 0 < C := by dsimp [C]; positivity
  have hCcross : crossMass I s ν W ≤ C := by
    dsimp [C]
    linarith [le_abs_self (crossMass I s ν W),
      abs_nonneg (massSum I s ν (probeWeight W true)),
      abs_nonneg (massSum I s ν (probeWeight W false))]
  have hCone (b : Bool) : massSum I s ν (probeWeight W b) ≤ C := by
    dsimp [C]
    cases b <;> linarith [abs_nonneg (crossMass I s ν W),
      le_abs_self (massSum I s ν (probeWeight W true)),
      le_abs_self (massSum I s ν (probeWeight W false)),
      abs_nonneg (massSum I s ν (probeWeight W true)),
      abs_nonneg (massSum I s ν (probeWeight W false))]
  let ε := min (r / 4) u / C
  have hε : 0 < ε := div_pos (lt_min (by linarith) hu) hC
  have hεC : ε * C = min (r / 4) u := div_mul_cancel₀ _ hC.ne'
  obtain ⟨α, hα, w, f, hw, hw₁, hf, happ⟩ := approximate_difference_mixtures hx hε
  let : ∀ p, Fintype (α p) := hα
  let mean := assembleRows s (fun p => ∑ j, w p j • f p j)
  have hmean_err (p : ℕ) (hps : p ∈ s) (n : ℤ) (hn : n ∈ (I.divide p).integers) :
      ‖(mean - xhalf) p n‖ ≤ ε := by
    simpa only [Pi.sub_apply, mean, assembleRows, dite_eq_left hps, Finset.sum_apply, Pi.smul_apply, xhalf]
      using (happ ⟨p, hps⟩ n hn).le
  have hcross_err :
      ‖twoGrid I s ν W mean y - twoGrid I s ν W xhalf y‖ ≤ r / 4 := by
    have hb := twoGrid_bound_by_mass hI hp hν hW _ y hmean_err hy
    have hsub : twoGrid I s ν W (mean - xhalf) y =
        twoGrid I s ν W mean y - twoGrid I s ν W xhalf y := by
      simp only [twoGrid_eq_rows, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]
    rw [hsub] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left hCcross hε.le).trans
      (hεC.trans_le (min_le_left _ _)))
  have hprobe_err (b : Bool) (j : Fin q) :
      ‖oneGrid I s ν (probeWeight W b) mean (net j) -
        oneGrid I s ν (probeWeight W b) xhalf (net j)‖ ≤ u := by
    have hb := oneGrid_bound_by_mass hI hp hν (hweight b) (mean - xhalf) (net j)
      hε.le hmean_err (hnet j)
    have hsub : oneGrid I s ν (probeWeight W b) (mean - xhalf) (net j) =
        oneGrid I s ν (probeWeight W b) mean (net j) -
        oneGrid I s ν (probeWeight W b) xhalf (net j) := by
      simp only [oneGrid_eq_rows, Pi.sub_apply, map_sub, Finset.sum_sub_distrib]
    rw [hsub, mul_one] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left (hCone b) hε.le).trans
      (hεC.trans_le (min_le_right _ _)))
  have hcross_half : r / 2 ≤ ‖twoGrid I s ν W xhalf y‖ := by
    have heq : twoGrid I s ν W xhalf y = (1 / 2 : ℝ) • twoGrid I s ν W x y := by
      simp only [twoGrid_eq_rows, xhalf, Pi.smul_apply, map_smul, Finset.smul_sum]
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith
  let c := twoGrid I s ν W mean y
  have hc : r / 4 ≤ ‖c‖ := by
    have hb := norm_le_norm_add_norm_sub' (twoGrid I s ν W xhalf y) c
    rw [norm_sub_rev] at hb
    dsimp [c] at hb ⊢
    linarith
  obtain ⟨L, hLc, hL⟩ := phase_projection c (by linarith)
  let F (p : s) (j : α p) : ℝ := L (twoRowLinear I s ν W p y (f p j))
  let Y (k : Bool × Fin q) (p : s) (j : α p) : ℂ :=
    oneRowLinear I ν (probeWeight W k.1) p (net k.2) (f p j)
  let draw (ω : ∀ p, α p) := assembleRows s (fun p => f p (ω p))
  have hdraw_unit (ω : ∀ p, α p) : GridUnit I s (draw ω) := by
    intro p hps n _
    change ‖assembleRows s (fun p => f p (ω p)) (⟨p, hps⟩ : s) n‖ ≤ 1
    rw [assembleRows_apply]
    exact signedFamily_unit hS (hf _ _) n
  have hdraw_cross (ω : ∀ p, α p) : ∑ p, F p (ω p) = L (twoGrid I s ν W (draw ω) y) := by
    simp only [twoGrid_eq_rows, draw, assembleRows_apply, map_sum, F]
  have hF : ∀ ω : ∀ p, α p, ∑ p, F p (ω p) ≤ B := by
    intro ω
    rw [hdraw_cross]
    exact (hL _).trans (hBbound _ (hdraw_unit ω))
  have hFmean : r / 4 ≤ ∑ p, ∑ j, w p j * F p j := by
    have h : L c = ∑ p, ∑ j, w p j * F p j := by
      simp only [c, twoGrid_eq_rows, mean, assembleRows_apply, map_sum, map_smul, F, smul_eq_mul]
    rw [← h, hLc]
    exact hc
  have hY : ∀ k p j, ‖Y k p j‖ ≤ D := by
    intro k p j
    dsimp [Y]
    rw [oneRowLinear_apply]
    exact hrow p p.property _ (hf p j) k.1 k.2
  have hsmall' : B * ((Fintype.card (Bool × Fin q) : ℝ) *
      BernSpec.tailBound 4 (1 / 32) (2 * D)
        ((Fintype.card s : ℝ) * (2 * D)^2) u) < (r / 4) / 2 := by
    convert hsmall using 1 <;> norm_num [Fintype.card_coe, div_div]
  obtain ⟨ω, hω, hdev⟩ := exists_draw_of_weighted_family α w hw hw₁ F Y
    (r / 4) u B D (by linarith) hu hB hD hF hFmean hY hsmall'
  let z := draw ω
  refine ⟨z, ?_, ?_, ?_⟩
  · intro p hps
    refine ⟨f ⟨p, hps⟩ (ω ⟨p, hps⟩), hf _ _, ?_⟩
    change sampleOn _ (assembleRows s (fun p => f p (ω p)) (⟨p, hps⟩ : s)) = _
    rw [assembleRows_apply]
  · rw [hdraw_cross] at hω
    exact (by linarith : r / 8 ≤ L (twoGrid I s ν W z y)).trans (hL _)
  · intro b G _hG hcover
    obtain ⟨j, hj⟩ := hcover
    have hnet_dev :
        ‖oneGrid I s ν (probeWeight W b) z (net j) -
          oneGrid I s ν (probeWeight W b) mean (net j)‖ ≤ u := by
      simpa only [oneGrid_eq_rows, z, draw, mean, assembleRows_apply, Y, map_sum, map_smul,
        ← Finset.sum_sub_distrib] using hdev (b, j)
    have hnet_total :
        ‖oneGrid I s ν (probeWeight W b) z (net j) -
          oneGrid I s ν (probeWeight W b) xhalf (net j)‖ ≤ u + u :=
      (norm_sub_le_norm_sub_add_norm_sub _ (oneGrid I s ν (probeWeight W b) mean (net j)) _).trans
        (add_le_add hnet_dev (hprobe_err b j))
    have hzG := oneGrid_lipschitz_test hI hp hν (hweight b) z G (net j)
      zero_le_one (hdraw_unit ω) hj
    have hxG := oneGrid_lipschitz_test hI hp hν (hweight b) xhalf G (net j)
      zero_le_one hxhalf hj
    rw [← mass_eq] at hzG hxG
    have ha := norm_sub_le_norm_sub_add_norm_sub (oneGrid I s ν (probeWeight W b) z G)
      (oneGrid I s ν (probeWeight W b) z (net j))
      (oneGrid I s ν (probeWeight W b) xhalf G)
    have hb := norm_sub_le_norm_sub_add_norm_sub (oneGrid I s ν (probeWeight W b) z (net j))
      (oneGrid I s ν (probeWeight W b) xhalf (net j))
      (oneGrid I s ν (probeWeight W b) xhalf G)
    rw [norm_sub_rev (oneGrid I s ν (probeWeight W b) xhalf (net j))
      (oneGrid I s ν (probeWeight W b) xhalf G)] at hb
    change ‖oneGrid I s ν (probeWeight W b) z G -
      oneGrid I s ν (probeWeight W b) xhalf G‖ ≤ _
    linarith

end
end LocalUniformity.CenterHullRounding
