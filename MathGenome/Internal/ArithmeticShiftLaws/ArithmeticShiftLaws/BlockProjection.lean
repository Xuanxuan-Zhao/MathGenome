import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BlockProjection
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.MeanProjection
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionalStrength
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.IidErgodicProduct
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration
import Batteries.Tactic.OpenPrivate

open Filter Function MeasureTheory MeasurableSpace ProbabilityTheory Set ShiftLimits.ProcessSpec
open ComplexShiftLimits.EntropySpec
open ComplexShiftLimits.MeanProjection.Specs (invariantFieldValue koopmanValue)
open scoped Topology ENNReal InnerProductSpace ComplexConjugate

namespace ArithmeticShiftLaws.BlockProjection

open ArithmeticShiftLaws.BlockProjection.Specs

open private integralConditionalLaw from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionalStrength
open private map_completion from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ConditionOnKernel
open private shift_preserving coe_koopman_iterate coe_koopman_average from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.MeanProjection
open private closed_eq_top_of_indicators from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.IidErgodicProduct

noncomputable section

private theorem completedField_mono {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) {m₁ m₂ : MeasurableSpace Ω} (h : m₁ ≤ m₂) :
    @completedField Ω mΩ μ m₁ ≤ @completedField Ω mΩ μ m₂ :=
  fun _ ⟨t, ht, he⟩ => ⟨t, h _ ht, he⟩

variable {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]

/-- The conditional-product joining of the main construction supplies the block
sampling hypotheses. -/
theorem productSampling_of_conditionalProductJoining
    [StandardBorelSpace A] [StandardBorelSpace E]
    {joint : ProcessLaw (A × E)} {K : Path (A × E) → Path (ProbabilityMeasure E)}
    (h : ConditionalLawSpec.isConditionalProductJoiningValue joint K) :
    ProductSampling joint K :=
  ⟨h.1, h.2.2.2⟩

private theorem measurable_background : Measurable (background : Path (A × E) → Path A) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).fst

private theorem measurable_block (J : Finset ℤ) :
    Measurable (fun x : Path (A × E) => fun i : J => (x i).2) :=
  Measurable.of_eval fun i => (measurable_pi_apply (i : ℤ)).snd

private theorem observed_background_eq (μ : Measure (Path (A × E))) :
    observedField μ background Set.univ = completedField μ (backgroundField (A := A) (E := E)) := by
  let U : Set ℤ := Set.univ
  let e : U ≃ ℤ := Equiv.Set.univ ℤ
  let B : Path (A × E) → (↥U → A) := fun x i => background x i
  have h₁ : Measurable (fun (x : Path A) (i : (Set.univ : Set ℤ)) => x i) :=
    Measurable.of_eval fun i => measurable_pi_apply (i : ℤ)
  have h₂ : Measurable (fun (x : ↥U → A) (i : ℤ) => x (e.symm i)) :=
    Measurable.of_eval fun i => measurable_pi_apply (e.symm i)
  have he : (fun (x : ↥U → A) (i : ℤ) => x (e.symm i)) ∘ B = background := by
    funext x i
    exact congrArg (background x) (e.apply_symm_apply i)
  apply congrArg (completedField μ)
  change MeasurableSpace.comap B _ = backgroundField
  exact le_antisymm (h₁.comp (comap_measurable background)).comap_le
    (he ▸ (h₂.comp (comap_measurable B))).comap_le

private theorem setIntegral_preimage_eq {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    {μ : Measure Ω} {ν : Measure D} {Y : Ω → D} (hY : MeasurePreserving Y μ ν)
    {s : Set D} (hs : MeasurableSet s) {f : D → ℂ} (hf : Measurable f) :
    (∫ x in Y ⁻¹' s, f (Y x) ∂μ) = ∫ y in s, f y ∂ν := by
  rw [← integral_indicator (hY.measurable hs), ← integral_indicator hs, ← hY.map_eq]
  change (∫ x, (Y ⁻¹' s).indicator (f ∘ Y) x ∂μ) = _
  simpa only [indicator_comp_right] using
    (integral_map hY.measurable.aemeasurable (hf.indicator hs).aestronglyMeasurable).symm

-- Testing on measurable representatives identifies conditioning before and after completion.
private theorem completion_condExp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f : Ω → ℂ} (hf : @Measurable Ω ℂ mΩ _ f) (hfint : Integrable f μ) :
    (@MeasureTheory.condExp Ω ℂ m mΩ _ _ μ f) =ᵐ[μ]
      (@MeasureTheory.condExp (@NullMeasurableSpace Ω mΩ μ) ℂ (@completedField Ω mΩ μ m) _ _ _
        (@Measure.completion Ω mΩ μ) f) := by
  let Ωc := @NullMeasurableSpace Ω mΩ μ
  let mC : MeasurableSpace Ωc := @NullMeasurableSpace.instMeasurableSpace Ω mΩ μ
  let : MeasurableSpace Ωc := mC
  let μc : Measure Ωc := @Measure.completion Ω mΩ μ
  let : IsFiniteMeasure μc := ⟨@measure_lt_top Ω mΩ μ _ univ⟩
  have hid : @Measurable Ωc Ω _ mΩ id := le_eventuallyMeasurableSpace
  have hmap : @Measure.map Ωc Ω _ mΩ id μc = μ :=
    (@map_completion Ω Ω mΩ mΩ μ id (@measurable_id Ω mΩ)).trans (@Measure.map_id Ω mΩ μ)
  have hp : @MeasurePreserving Ωc Ω mC mΩ id μc μ := @MeasurePreserving.mk Ωc Ω mC mΩ id μc μ hid hmap
  have hm' : @completedField Ω mΩ μ m ≤ mC :=
    @completedField_mono Ω mΩ μ m mΩ hm
  let G := @MeasureTheory.condExp Ω ℂ m mΩ _ _ μ f
  have hG : @StronglyMeasurable Ω ℂ _ m G := stronglyMeasurable_condExp
  change G =ᵐ[μc] _
  let : SigmaFinite (μc.trim hm') := (isFiniteMeasure_trim (μ := μc) hm').toSigmaFinite
  refine @ae_eq_condExp_of_forall_setIntegral_eq Ωc ℂ _ mC μc _ _ _ hm' _ f G
    (@MeasurePreserving.integrable_comp_of_integrable Ωc Ω ℂ mC μc mΩ _ _ μ f id hp hfint) ?_ ?_ ?_
  · intro s hs _
    exact (@MeasurePreserving.integrable_comp_of_integrable Ωc Ω ℂ mC μc mΩ _ _ μ G id hp
      (@integrable_condExp Ω ℂ m mΩ μ f _ _ _)).integrableOn
  · intro s hs _
    obtain ⟨t, ht, hst⟩ := hs
    have ht' : @MeasurableSet Ω mΩ t := hm _ ht
    calc
      (∫ x in s, G x ∂μc) = ∫ x in t, G x ∂μc := setIntegral_congr_set hst
      _ = ∫ x in t, G x ∂μ := @setIntegral_preimage_eq Ωc Ω mC mΩ μc μ id hp t ht' (fun x => G x) (hG.mono hm).measurable
      _ = ∫ x in t, f x ∂μ := setIntegral_condExp hm hfint ht
      _ = ∫ x in t, f x ∂μc := (@setIntegral_preimage_eq Ωc Ω mC mΩ μc μ id hp t ht' f hf).symm
      _ = ∫ x in s, f x ∂μc := setIntegral_congr_set hst.symm
  · exact (hG.mono le_eventuallyMeasurableSpace).aestronglyMeasurable

private theorem bounded_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℂ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all μ hC)

private theorem law_condExp {Ω D : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace D]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {Y : Ω → D} (hY : @Measurable Ω D mΩ _ Y) {k : Ω → ProbabilityMeasure D}
    (h : @IsConditionalLaw Ω D mΩ _ μ (@completedField Ω mΩ μ m) Y k)
    (g : D → ℂ) (hg : Measurable g) (C : ℝ) (hC : ∀ y, ‖g y‖ ≤ C) :
    μ[g ∘ Y | m] =ᵐ[μ] fun x => ∫ y, g y ∂(k x : Measure D) := by
  have hgY : @Measurable Ω ℂ mΩ _ (g ∘ Y) := hg.comp hY
  have hc := @completion_condExp Ω mΩ μ _ m hm (g ∘ Y) hgY
    (@bounded_integrable Ω mΩ μ _ _ hgY C (fun x => hC (Y x)))
  have hk := @integralConditionalLaw Ω D mΩ _ μ _ (@completedField Ω mΩ μ m) Y k
    (@completedField_mono Ω mΩ μ m mΩ hm) hY h ℂ _ _ _ _ _ _ g hg C hC
  exact hc.trans hk.symm

private theorem block_condExp (joint : ProcessLaw (A × E))
    (K : Path (A × E) → Path (ProbabilityMeasure E)) (h : ProductSampling joint K)
    (J : Finset ℤ) (g : (J → E) → ℂ) (hg : Measurable g) (C : ℝ) (hC : ∀ y, ‖g y‖ ≤ C) :
    let μ : Measure (Path (A × E)) := joint
    μ[(fun x => g (fun i => (x i).2)) | backgroundField] =ᵐ[μ]
      fun x => ∫ y, g y ∂(finiteKernelProduct K J x : Measure (J → E)) := by
  intro μ
  have hlaw := h.2 J
  rw [observed_background_eq] at hlaw
  exact law_condExp measurable_background.comap_le (measurable_block J) hlaw g hg C hC

-- For each background value, compute the three finite block integrals in a single product measure.
private theorem disjoint_condExp (joint : ProcessLaw (A × E))
    (K : Path (A × E) → Path (ProbabilityMeasure E)) (h : ProductSampling joint K)
    {J L : Finset ℤ} (hd : Disjoint J L)
    (f : (J → E) → ℂ) (g : (L → E) → ℂ) (hf : Measurable f) (hg : Measurable g)
    (C D : ℝ) (hC : ∀ y, ‖f y‖ ≤ C) (hD : ∀ y, ‖g y‖ ≤ D) :
    let μ : Measure (Path (A × E)) := joint
    let F : Path (A × E) → ℂ := fun x => f (fun i => (x i).2)
    let G : Path (A × E) → ℂ := fun x => g (fun i => (x i).2)
    μ[F * G | backgroundField] =ᵐ[μ]
      μ[F | backgroundField] * μ[G | backgroundField] := by
  classical
  intro μ F G
  let j : J → ↥(J ∪ L) := fun i => ⟨i, Finset.mem_union_left L i.prop⟩
  let l : L → ↥(J ∪ L) := fun i => ⟨i, Finset.mem_union_right J i.prop⟩
  let fg : ((J ∪ L : Finset ℤ) → E) → ℂ :=
    fun y => f (y ∘ j) * g (y ∘ l)
  have hj : Measurable (fun y : ((J ∪ L : Finset ℤ) → E) => y ∘ j) :=
    Measurable.of_eval fun i => measurable_pi_apply (j i)
  have hl : Measurable (fun y : ((J ∪ L : Finset ℤ) → E) => y ∘ l) :=
    Measurable.of_eval fun i => measurable_pi_apply (l i)
  have hfg : Measurable fg := (hf.comp hj).mul (hg.comp hl)
  have hCD y : ‖fg y‖ ≤ max 0 C * max 0 D := by
    rw [show fg y = _ from rfl, norm_mul]
    exact mul_le_mul ((hC _).trans (le_max_right _ _)) ((hD _).trans (le_max_right _ _))
      (norm_nonneg _) (le_max_left _ _)
  have hJ := block_condExp joint K h J f hf C hC
  have hL := block_condExp joint K h L g hg D hD
  have hU := block_condExp joint K h (J ∪ L) fg hfg _ hCD
  filter_upwards [hJ, hL, hU] with x hxJ hxL hxU
  change μ[F * G | backgroundField] x = _
    at hxU
  rw [hxU, Pi.mul_apply, hxJ, hxL]
  let q : ℤ → Measure E := fun i => K x i
  let (i : ℤ) : IsProbabilityMeasure (q i) := (K x i).property
  change (∫ y, fg y ∂Measure.pi (fun i : ↥(J ∪ L) => q i)) =
    (∫ y, f y ∂Measure.pi (fun i : J => q i)) * (∫ y, g y ∂Measure.pi (fun i : L => q i))
  rw [← integral_restrict_infinitePi q hfg.aestronglyMeasurable,
    ← integral_restrict_infinitePi q hf.aestronglyMeasurable,
    ← integral_restrict_infinitePi q hg.aestronglyMeasurable]
  have hd' : Disjoint (↑J : Set ℤ) (↑L : Set ℤ) := by exact_mod_cast hd
  have hi := (iIndepFun_infinitePi (P := q) (X := fun _ y => y) (fun _ => measurable_id))
    |>.indepFun_set _ _ hd' (fun i => measurable_pi_apply i)
  exact (hi.comp hf hg).integral_mul_eq_mul_integral
    (hf.comp (Measurable.of_eval fun i : J => measurable_pi_apply (i : ℤ))).aestronglyMeasurable
    (hg.comp (Measurable.of_eval fun i : L => measurable_pi_apply (i : ℤ))).aestronglyMeasurable


private theorem translate_shift {D : Type*} (x : Path D) (n : ℕ) (i : ℤ) :
    (shift^[n] x) i = x (i + (n : ℤ)) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', shift, ih]
    push_cast
    congr 1
    ring

private theorem eventual_disjoint (J : Finset ℤ) :
    ∀ᶠ n : ℕ in atTop, Disjoint J (J.image (fun i => i + (n : ℤ))) := by
  classical
  let B := ∑ i ∈ J, i.natAbs
  filter_upwards [eventually_ge_atTop (2 * B + 1)] with n hn
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨j, hjJ, rfl⟩ := Finset.mem_image.mp hj
  have hjB : j.natAbs ≤ B :=
    Finset.single_le_sum (f := fun i : ℤ => i.natAbs) (fun _ _ => Nat.zero_le _) hjJ
  have hiB : (j + (n : ℤ)).natAbs ≤ B :=
    Finset.single_le_sum (f := fun i : ℤ => i.natAbs) (fun _ _ => Nat.zero_le _) hi
  omega

private theorem koopman_projection_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    (r : Lp ℂ 2 μ) (hr : ∀ᶠ n : ℕ in atTop,
      ⟪r, (koopmanValue hT : Lp ℂ 2 μ → Lp ℂ 2 μ)^[n] r⟫_ℂ = 0) :
    ∃ hm : invariantFieldValue μ T ≤ (inferInstance : MeasurableSpace Ω),
      letI : Fact (invariantFieldValue μ T ≤ (inferInstance : MeasurableSpace Ω)) := ⟨hm⟩
      (lpMeas ℂ ℂ (invariantFieldValue μ T) 2 μ).starProjection r = 0 := by
  obtain ⟨hm, hlim⟩ := MeanProjection.koopmanMeanProjection hT r
  let : Fact (invariantFieldValue μ T ≤ (inferInstance : MeasurableSpace Ω)) := ⟨hm⟩
  let L := lpMeas ℂ ℂ (invariantFieldValue μ T) 2 μ
  let U : Lp ℂ 2 μ → Lp ℂ 2 μ := koopmanValue hT
  obtain ⟨N, hN⟩ := eventually_atTop.mp hr
  -- Past N the correlation sum is constant, so pairing the averages with r tends to zero.
  let c := ∑ j ∈ Finset.range N, ⟪r, U^[j] r⟫_ℂ
  have he : ∀ᶠ n : ℕ in atTop, ⟪r, birkhoffAverage ℂ U id n r⟫_ℂ = (n : ℂ)⁻¹ * c := by
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [birkhoffAverage, birkhoffSum, id_eq, inner_smul_right, inner_sum, c]
    congr 1
    exact (Finset.sum_subset (Finset.range_mono hn) fun j _ hj =>
      hN j (Nat.le_of_not_gt fun hj' => hj (Finset.mem_range.mpr hj'))).symm
  have hz : Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * c) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hc := (Complex.continuous_ofReal.tendsto 0).comp ht
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_zero, zero_mul] using hc.mul_const c
  have hp : ⟪r, L.starProjection r⟫_ℂ = 0 :=
    tendsto_nhds_unique (((innerSL ℂ r).continuous.tendsto _).comp hlim)
      (hz.congr' (he.mono fun _ hx => hx.symm))
  have horth := L.starProjection_inner_eq_zero r (L.starProjection r)
    (L.starProjection_apply_mem r)
  rw [inner_sub_left, hp, zero_sub, neg_eq_zero, inner_self_eq_zero] at horth
  exact ⟨hm, horth⟩


private theorem condExp_mul_left {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {a f : Ω → ℂ} (ha : StronglyMeasurable[m] a) (hf : Integrable f μ)
    (C : ℝ) (hC : ∀ᵐ x ∂μ, ‖a x‖ ≤ C) :
    μ[a * f | m] =ᵐ[μ] a * μ[f | m] :=
  condExp_stronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ) hm ha hf C hC

private theorem condExp_weighted_product {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {a b f g : Ω → ℂ} (ha : StronglyMeasurable[m] a) (hb : StronglyMeasurable[m] b)
    (A B C D : ℝ) (hA : ∀ x, ‖a x‖ ≤ A) (hB : ∀ x, ‖b x‖ ≤ B)
    (hf : @Measurable Ω ℂ mΩ _ f) (hg : @Measurable Ω ℂ mΩ _ g)
    (hC : ∀ x, ‖f x‖ ≤ C) (hD : ∀ x, ‖g x‖ ≤ D)
    (h : μ[f * g | m] =ᵐ[μ] μ[f | m] * μ[g | m]) :
    μ[(a * f) * (b * g) | m] =ᵐ[μ] μ[a * f | m] * μ[b * g | m] := by
  have hbound {u v : Ω → ℂ} {c d : ℝ} (hu : ∀ x, ‖u x‖ ≤ c) (hv : ∀ x, ‖v x‖ ≤ d) :
      ∀ x, ‖(u * v) x‖ ≤ c * d := fun x => by
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul (hu _) (hv _) (norm_nonneg _) ((norm_nonneg _).trans (hu x))
  have ha' := @condExp_mul_left Ω mΩ μ _ m hm a f ha
    (@bounded_integrable Ω mΩ μ _ f hf C hC) A (ae_of_all μ hA)
  have hb' := @condExp_mul_left Ω mΩ μ _ m hm b g hb
    (@bounded_integrable Ω mΩ μ _ g hg D hD) B (ae_of_all μ hB)
  have hab := @condExp_mul_left Ω mΩ μ _ m hm (a * b) (f * g) (ha.mul hb)
    (@bounded_integrable Ω mΩ μ _ (f * g) (hf.mul hg) _ (hbound hC hD))
    (A * B) (ae_of_all μ (hbound hA hB))
  have hmul : (a * f) * (b * g) = (a * b) * (f * g) := by
    funext x
    simp only [Pi.mul_apply]
    ring
  rw [hmul]
  filter_upwards [ha', hb', hab, h] with x hax hbx habx hx
  simp only [Pi.mul_apply] at hax hbx habx hx ⊢
  rw [habx, hax, hbx]
  rw [hx]
  ring

private theorem corr_of_centered {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {F G P' : Ω → ℂ} (hF : Integrable F μ) (hG : Integrable G μ)
    (hP' : StronglyMeasurable[m] P') (C D H : ℝ)
    (hC : ∀ᵐ x ∂μ, ‖F x‖ ≤ C) (hD : ∀ᵐ x ∂μ, ‖G x‖ ≤ D) (hH : ∀ᵐ x ∂μ, ‖P' x‖ ≤ H)
    (h : μ[(fun x => conj (F x) * G x) | m] =ᵐ[μ]
      fun x => conj (μ[F | m] x) * μ[G | m] x) :
    (∫ x, conj (F x - μ[F | m] x) * (G x - P' x) ∂μ) = 0 := by
  let P := μ[F | m]
  have hP : StronglyMeasurable[m] P := stronglyMeasurable_condExp
  let c := Complex.conjCLE.toContinuousLinearMap
  have hPc : StronglyMeasurable[m] (fun x => conj (P x)) :=
    c.continuous.comp_stronglyMeasurable hP
  have hcF : Integrable (fun x => conj (F x)) μ := c.integrable_comp hF
  have hcP : Integrable (fun x => conj (P x)) μ :=
    c.integrable_comp (integrable_condExp (f := F) (m := m) (μ := μ))
  have he : μ[(fun x => conj (F x)) | m] =ᵐ[μ] fun x => conj (P x) :=
    (c.comp_condExp_comm (m := m) hF).symm
  have hCP : ∀ᵐ x ∂μ, ‖conj (P x)‖ ≤ C := by
    simpa only [Complex.norm_conj] using (ae_bdd_norm_condExp_of_ae_bdd_norm (m := m) hC)
  have h₁ := @condExp_mul_left Ω mΩ μ _ m hm _ G hPc hG C hCP
  have h₂ := @condExp_mul_left Ω mΩ μ _ m hm P' _ hP' hcF H hH
  have h₃ := @condExp_mul_left Ω mΩ μ _ m hm P' _ hP' hcP H hH
  have h₄ := condExp_of_stronglyMeasurable hm hPc hcP
  have hprod {u v : Ω → ℂ} (hu : AEStronglyMeasurable[mΩ] u μ) (hv : AEStronglyMeasurable[mΩ] v μ)
      {c d : ℝ} (hc : ∀ᵐ x ∂μ, ‖u x‖ ≤ c) (hd : ∀ᵐ x ∂μ, ‖v x‖ ≤ d) :
      Integrable (u * v) μ := by
    apply (integrable_const (c * d)).mono' (hu.mul hv)
    filter_upwards [hc, hd] with x hx h'x
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul hx h'x (norm_nonneg _) ((norm_nonneg _).trans hx)
  let u : Ω → ℂ := fun x => conj (F x)
  let v : Ω → ℂ := fun x => conj (P x)
  have hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ C := by simpa [u] using hC
  have hVP := (hP'.mono hm).aestronglyMeasurable (μ := μ)
  have hUG : Integrable (u * G) μ := hprod hcF.1 hG.1 hu hD
  have hVG : Integrable (v * G) μ := hprod hcP.1 hG.1 hCP hD
  have hPU : Integrable (P' * u) μ := hprod hVP hcF.1 hH hu
  have hPV : Integrable (P' * v) μ := hprod hVP hcP.1 hH hCP
  have hex : (fun x => conj (F x - P x) * (G x - P' x)) =
      ((u * G - v * G) - (P' * u - P' * v)) := by
    funext x
    simp only [Pi.sub_apply, Pi.mul_apply, map_sub, u, v]
    ring
  have hsplit : (∫ x, conj (F x - P x) * (G x - P' x) ∂μ) =
      ((∫ x, (u * G) x ∂μ) - ∫ x, (v * G) x ∂μ) -
        ((∫ x, (P' * u) x ∂μ) - ∫ x, (P' * v) x ∂μ) := by
    rw [hex]
    calc
      _ = (∫ x, ((u * G - v * G) x) ∂μ) - ∫ x, ((P' * u - P' * v) x) ∂μ :=
        integral_sub (hUG.sub hVG) (hPU.sub hPV)
      _ = _ := congrArg₂ (· - ·) (integral_sub hUG hVG) (integral_sub hPU hPV)
  rw [hsplit,
    ← integral_condExp (m := m) hm (f := u * G),
    ← integral_condExp (m := m) hm (f := v * G),
    ← integral_condExp (m := m) hm (f := P' * u),
    ← integral_condExp (m := m) hm (f := P' * v)]
  have hleft : μ[u * G | m] =ᵐ[μ] μ[v * G | m] := h.trans h₁.symm
  have hright : μ[P' * u | m] =ᵐ[μ] μ[P' * v | m] := by
    filter_upwards [h₂, h₃, he] with x hx₂ hx₃ hxe
    change μ[P' * u | m] x = (P' * μ[u | m]) x at hx₂
    change μ[P' * v | m] x = (P' * μ[v | m]) x at hx₃
    rw [hx₂, hx₃]
    simp only [Pi.mul_apply]
    rw [show μ[u | m] x = v x from hxe, show μ[v | m] = v from h₄]
  rw [integral_congr_ae hleft, integral_congr_ae hright, sub_self, sub_self, sub_zero]


private theorem block_correlation (joint : ProcessLaw (A × E))
    (K : Path (A × E) → Path (ProbabilityMeasure E)) (h : ProductSampling joint K)
    (b : Path A → ℂ) (J : Finset ℤ) (g : (J → E) → ℂ)
    (hb : Measurable b) (hg : Measurable g)
    (C D : ℝ) (hC : ∀ x, ‖b x‖ ≤ C) (hD : ∀ x, ‖g x‖ ≤ D)
    (n : ℕ) (hd : Disjoint J (J.image (fun i => i + (n : ℤ)))) :
    let μ : Measure (Path (A × E)) := joint
    let F : Path (A × E) → ℂ := fun x => b (background x) * g (fun i => (x i).2)
    let R := F - μ[F | backgroundField]
    (∫ x, conj (R x) * R (shift^[n] x) ∂μ) = 0 := by
  classical
  intro μ F R
  let L := J.image (fun i => i + (n : ℤ))
  let j : J → L := fun i => ⟨i + (n : ℤ), Finset.mem_image_of_mem _ i.prop⟩
  let g₁ : (J → E) → ℂ := fun y => conj (g y)
  let g₂ : (L → E) → ℂ := fun y => g (y ∘ j)
  have hg₁ : Measurable g₁ := Complex.continuous_conj.measurable.comp hg
  have hg₂ : Measurable g₂ := hg.comp (Measurable.of_eval fun i => measurable_pi_apply (j i))
  have h₁ : ∀ y, ‖g₁ y‖ ≤ D := fun y => by simpa [g₁] using hD y
  have h₂ : ∀ y, ‖g₂ y‖ ≤ D := fun y => hD _
  let T : Path (A × E) → Path (A × E) := shift^[n]
  let T₀ : Path A → Path A := shift^[n]
  have hT := (shift_preserving joint h.1).iterate n
  have hT₀ : Measurable T₀ :=
    (Measurable.of_eval fun i => measurable_pi_apply (i + 1) :
      Measurable (shift : Path A → Path A)).iterate n
  have hcomm : background ∘ T = T₀ ∘ background := by
    funext x i
    simp [T, T₀, Function.comp_apply, background, translate_shift]
  have hTB : Measurable[backgroundField (A := A) (E := E),
      backgroundField (A := A) (E := E)] T := by
    rw [measurable_iff_comap_le]
    change MeasurableSpace.comap T (MeasurableSpace.comap background _) ≤ backgroundField
    rw [MeasurableSpace.comap_comp, hcomm, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hT₀.comap_le
  let a : Path (A × E) → ℂ := fun x => conj (b (background x))
  let b' : Path (A × E) → ℂ := fun x => b (T₀ (background x))
  let Y : Path (A × E) → ℂ := fun x => g₁ (fun i => (x i).2)
  let Z : Path (A × E) → ℂ := fun x => g₂ (fun i => (x i).2)
  have hB := measurable_background (A := A) (E := E)
  have ha : StronglyMeasurable[backgroundField] a :=
    (Complex.continuous_conj.measurable.comp (hb.comp (comap_measurable background))).stronglyMeasurable
  have hb' : StronglyMeasurable[backgroundField] b' :=
    (hb.comp (hT₀.comp (comap_measurable background))).stronglyMeasurable
  have hY : Measurable Y := hg₁.comp (measurable_block J)
  have hZ : Measurable Z := hg₂.comp (measurable_block L)
  have hF : Measurable F := (hb.comp hB).mul (hg.comp (measurable_block J))
  have hFbound : ∀ x, ‖F x‖ ≤ C * D := by
    intro x
    change ‖b (background x) * g (fun i => (x i).2)‖ ≤ C * D
    rw [norm_mul]
    exact mul_le_mul (hC _) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC (background x)))
  have hiF := bounded_integrable (μ := μ) hF hFbound
  have hFb := ae_of_all μ hFbound
  have hprod := condExp_weighted_product hB.comap_le ha hb' C C D D
    (fun x => by simpa [a] using hC (background x)) (fun x => hC _)
    hY hZ (fun x => h₁ _) (fun x => h₂ _)
    (disjoint_condExp joint K h hd g₁ g₂ hg₁ hg₂ D D h₁ h₂)
  have hleft : a * Y = fun x => conj (F x) := by
    funext x
    simp [a, Y, F, g₁, map_mul]
  have hright : b' * Z = F ∘ T := by
    funext x
    have hx := congrFun hcomm x
    simp only [Function.comp_apply] at hx
    change b (T₀ (background x)) * g (fun i => (x (i + (n : ℤ))).2) =
      b (background (T x)) * g (fun i => (T x i).2)
    simp [hx, T, translate_shift]
  rw [hleft, hright] at hprod
  have hc := Complex.conjCLE.toContinuousLinearMap.comp_condExp_comm
    (m := backgroundField (A := A) (E := E)) hiF
  have hfactor : μ[(fun x => conj (F x) * F (T x)) | backgroundField] =ᵐ[μ]
      fun x => conj (μ[F | backgroundField] x) * μ[F ∘ T | backgroundField] x := by
    filter_upwards [hprod, hc] with x hx hcx
    change conj (μ[F | backgroundField] x) = μ[(fun x => conj (F x)) | backgroundField] x at hcx
    rw [hcx]
    exact hx
  have hP' := (stronglyMeasurable_condExp (μ := μ) (f := F) (m := backgroundField)).comp_measurable hTB
  have hFb' := hT.quasiMeasurePreserving.ae hFb
  have hP'b := hT.quasiMeasurePreserving.ae
    (ae_bdd_norm_condExp_of_ae_bdd_norm (m := backgroundField) hFb)
  exact corr_of_centered hB.comap_le hiF (hT.integrable_comp_of_integrable hiF)
    hP' _ _ _ hFb hFb' hP'b hfactor

theorem centeredBlockAverages : CenteredBlockAverages := by
  intro A E _ _ joint K h b J g hb hb' hg hg'
  obtain ⟨C, hC⟩ := hb'
  obtain ⟨D, hD⟩ := hg'
  intro μ F R
  have hc := block_correlation joint K h b J g hb hg C D hC hD
  refine ⟨hc, ?_⟩
  have hF : MemLp F 2 μ := by
    apply MemLp.of_bound ((hb.comp measurable_background).mul
      (hg.comp (measurable_block J))).aestronglyMeasurable (C * D)
    apply ae_of_all
    intro x
    change ‖b (background x) * g (fun i => (x i).2)‖ ≤ C * D
    rw [norm_mul]
    exact mul_le_mul (hC _) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC (background x)))
  have hR : MemLp R 2 μ := hF.sub (hF.condExp (by norm_num))
  let r := hR.toLp R
  let hT := shift_preserving joint h.1
  let U : Lp ℂ 2 μ → Lp ℂ 2 μ := koopmanValue hT
  have hri (n : ℕ) : ((U^[n] r : Lp ℂ 2 μ) : Path (A × E) → ℂ) =ᵐ[μ] R ∘ shift^[n] :=
    (coe_koopman_iterate hT r n).trans
      ((hT.iterate n).quasiMeasurePreserving.ae_eq_comp hR.coeFn_toLp)
  have hz : ∀ᶠ n : ℕ in atTop, ⟪r, U^[n] r⟫_ℂ = 0 := by
    filter_upwards [eventual_disjoint J] with n hn
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (hc n hn)
    filter_upwards [hR.coeFn_toLp, hri n] with x hx hnx
    rw [hx, hnx, RCLike.inner_apply]
    exact mul_comm _ _
  obtain ⟨hm, hp⟩ := koopman_projection_zero hT r hz
  let M (n : ℕ) := birkhoffAverage ℂ U id n r
  have hM (n : ℕ) : (M n : Path (A × E) → ℂ) =ᵐ[μ] birkhoffAverage ℂ shift R n :=
    (coe_koopman_average hT r n).trans
      (hT.quasiMeasurePreserving.birkhoffAverage_ae_eq_of_ae_eq ℂ hR.coeFn_toLp n)
  have hN (n : ℕ) : MemLp (birkhoffAverage ℂ shift R n) 2 μ :=
    (Lp.memLp (M n)).ae_eq (hM n)
  refine ⟨hN, ?_⟩
  have hrep (n : ℕ) : (hN n).toLp (birkhoffAverage ℂ shift R n) = M n :=
    Lp.ext ((hN n).coeFn_toLp.trans (hM n).symm)
  have hlim := (MeanProjection.koopmanMeanProjection hT r).choose_spec
  simpa only [hrep, M, U, hp] using hlim


private theorem invariant_condExp_block (joint : ProcessLaw (A × E))
    (K : Path (A × E) → Path (ProbabilityMeasure E)) (h : ProductSampling joint K)
    (b : Path A → ℂ) (J : Finset ℤ) (g : (J → E) → ℂ)
    (hb : Measurable b) (hb' : ∃ C : ℝ, ∀ x, ‖b x‖ ≤ C)
    (hg : Measurable g) (hg' : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) :
    let μ : Measure (Path (A × E)) := joint
    let F : Path (A × E) → ℂ := fun x => b (background x) * g (fun i => (x i).2)
    let I := invariantFieldValue μ shift
    MemLp F 2 μ ∧ μ[F | I] =ᵐ[μ] μ[μ[F | backgroundField] | I] := by
  intro μ F I
  obtain ⟨C, hC⟩ := hb'
  obtain ⟨D, hD⟩ := hg'
  have hF : MemLp F 2 μ := by
    apply MemLp.of_bound ((hb.comp measurable_background).mul
      (hg.comp (measurable_block J))).aestronglyMeasurable (C * D)
    apply ae_of_all
    intro x
    change ‖b (background x) * g (fun i => (x i).2)‖ ≤ C * D
    rw [norm_mul]
    exact mul_le_mul (hC _) (hD _) (norm_nonneg _) ((norm_nonneg _).trans (hC (background x)))
  refine ⟨hF, ?_⟩
  let R := F - μ[F | backgroundField]
  have hR : MemLp R 2 μ := hF.sub (hF.condExp (by norm_num))
  obtain ⟨_, hN, hz⟩ := centeredBlockAverages joint K h b J g hb ⟨C, hC⟩ hg ⟨D, hD⟩
  obtain ⟨p, hpN, hp, hpc⟩ := MeanProjection.stationaryMeanConditionalExpectation joint h.1 R hR
  have hp0 : p = 0 := tendsto_nhds_unique hp hz
  have hzero : μ[R | I] =ᵐ[μ] 0 := by
    rw [hp0] at hpc
    exact hpc.symm.trans (Lp.coeFn_zero ℂ 2 μ)
  have hsub := condExp_sub (hF.integrable (by norm_num))
    (integrable_condExp (μ := μ) (f := F) (m := backgroundField)) I
  filter_upwards [hzero, hsub] with x hx hxs
  exact sub_eq_zero.mp (hxs.symm.trans hx)

theorem cylinderInvariantProjection : CylinderInvariantProjection := by
  classical
  intro A E _ _ joint K h J f hf hb μ I
  choose C hC using hb
  let g : (J → E) → ℂ := fun y => ∏ i : J, f i (y i)
  have hg : Measurable g :=
    Finset.measurable_prod _ fun i _ => (hf i i.prop).comp (measurable_pi_apply i)
  have hC' : ∀ y, ‖g y‖ ≤ ∏ i : J, max 0 (C i i.prop) := by
    intro y
    change ‖∏ i : J, f i (y i)‖ ≤ _
    rw [norm_prod]
    exact Finset.prod_le_prod₀
      (by intro i _; exact norm_nonneg (f i (y i)))
      (fun i _ => (hC i i.prop (y i)).trans (le_max_right _ _))
  have hgen := (invariant_condExp_block joint K h (fun _ => 1) J g measurable_const
    ⟨1, by simp⟩ hg ⟨_, hC'⟩).2
  have hE := block_condExp joint K h J g hg _ hC'
  have hgf : (fun x : Path (A × E) => (1 : ℂ) * g (fun i => (x i).2)) =
      fun x => ∏ i ∈ J, f i (x i).2 := by
    funext x
    simp only [one_mul, g]
    exact Finset.prod_attach J (fun i => f i (x i).2)
  rw [hgf] at hgen
  refine hgen.trans (condExp_congr_ae ?_)
  have hgEq : (fun x : Path (A × E) => ∏ i ∈ J, f i (x i).2) =
      fun x => g (fun i => (x i).2) := by simpa only [one_mul] using hgf.symm
  rw [hgEq]
  refine hE.trans (Eventually.of_forall fun x => ?_)
  change (∫ y, g y ∂Measure.pi (fun i : J => (K x i : Measure E))) = kernelCylinder K J f x
  rw [show g = (fun y => ∏ i : J, f i (y i)) from rfl, integral_fintype_prod_eq_prod]
  exact Finset.prod_attach J (fun i => ∫ y, f i y ∂(K x i : Measure E))


private theorem block_projection_eq (joint : ProcessLaw (A × E))
    (K : Path (A × E) → Path (ProbabilityMeasure E)) (h : ProductSampling joint K)
    (b : Path A → ℂ) (J : Finset ℤ) (g : (J → E) → ℂ)
    (hb : Measurable b) (hb' : ∃ C : ℝ, ∀ x, ‖b x‖ ≤ C)
    (hg : Measurable g) (hg' : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C) :
    let μ : Measure (Path (A × E)) := joint
    ∀ (v : Lp ℂ 2 μ), (v : Path (A × E) → ℂ) =ᵐ[μ]
      (fun x => b (background x) * g (fun i => (x i).2)) →
    letI : Fact (invariantFieldValue μ shift ≤ MeasurableSpace.pi) := ⟨ComplexShiftLimits.MeanProjection.invariantField_le⟩
    letI : Fact (backgroundField (A := A) (E := E) ≤ MeasurableSpace.pi) := ⟨measurable_background.comap_le⟩
    (lpMeas ℂ ℂ (invariantFieldValue μ shift) 2 μ).starProjection v =
      (lpMeas ℂ ℂ (invariantFieldValue μ shift) 2 μ).starProjection ((lpMeas ℂ ℂ (backgroundField (A := A) (E := E)) 2 μ).starProjection v) := by
  intro μ v hv
  let F : Path (A × E) → ℂ := fun x => b (background x) * g (fun i => (x i).2)
  obtain ⟨hF, hce⟩ := invariant_condExp_block joint K h b J g hb hb' hg hg'
  have hv' : hF.toLp F = v := Lp.ext (hF.coeFn_toLp.trans hv.symm)
  have hI : invariantFieldValue μ shift ≤ MeasurableSpace.pi := ComplexShiftLimits.MeanProjection.invariantField_le
  have hB : backgroundField (A := A) (E := E) ≤ MeasurableSpace.pi := measurable_background.comap_le
  let : Fact (invariantFieldValue μ shift ≤ MeasurableSpace.pi) := ⟨hI⟩
  let : Fact (backgroundField (A := A) (E := E) ≤ MeasurableSpace.pi) := ⟨hB⟩
  have hq := Projections.conditionalProjection _ hB F hF
  rw [hv'] at hq
  let Q := (lpMeas ℂ ℂ (backgroundField (A := A) (E := E)) 2 μ).starProjection v
  have hp := Projections.conditionalProjection _ hI F hF
  rw [hv'] at hp
  have hpq := Projections.conditionalProjection _ hI (Q : Path (A × E) → ℂ) (Lp.memLp Q)
  rw [Lp.toLp_coeFn] at hpq
  exact Lp.ext (hp.trans (hce.trans ((condExp_congr_ae hq.symm).trans hpq.symm)))

private theorem joint_invariants_le_background (joint : ProcessLaw (A × E))
    (K : Path (A × E) → Path (ProbabilityMeasure E)) (h : ProductSampling joint K) :
    let μ : Measure (Path (A × E)) := joint
    (lpMeas ℂ ℂ (invariantFieldValue μ shift) 2 μ) ≤
      lpMeas ℂ ℂ (backgroundField (A := A) (E := E)) 2 μ := by
  classical
  intro μ
  let : Fact (invariantFieldValue μ shift ≤ MeasurableSpace.pi) := ⟨ComplexShiftLimits.MeanProjection.invariantField_le⟩
  let : Fact (backgroundField (A := A) (E := E) ≤ MeasurableSpace.pi) := ⟨measurable_background.comap_le⟩
  let P := (lpMeas ℂ ℂ (invariantFieldValue μ shift) 2 μ).starProjection
  let Q := (lpMeas ℂ ℂ (backgroundField (A := A) (E := E)) 2 μ).starProjection
  -- The two projections agree after conditioning on every generating rectangle.
  let W := P - P.comp Q
  let V : ClosedSubmodule ℂ (Lp ℂ 2 μ) :=
    ⟨LinearMap.ker W.toLinearMap, isClosed_eq W.continuous continuous_const⟩
  let obs : Path (A × E) → Path E := fun x i => (x i).2
  let pair : Path (A × E) → Path A × Path E := fun x => (background x, obs x)
  have hpair : Measurable pair := measurable_background.prodMk
    (Measurable.of_eval fun i => (measurable_pi_apply i).snd)
  have hpinv : Measurable (fun p : Path A × Path E => pairPaths p.1 p.2) :=
    Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  have hm : (inferInstance : MeasurableSpace (Path (A × E))) =
      MeasurableSpace.comap pair inferInstance := by
    apply le_antisymm _ hpair.comap_le
    have hid := hpinv.comp (comap_measurable pair)
    change Measurable[MeasurableSpace.comap pair inferInstance] (id : Path (A × E) → _) at hid
    simpa using hid.comap_le
  let C : Set (Set (Path E)) := squareCylinders fun _ => {s : Set E | MeasurableSet s}
  have hCu : (univ : Set (Path E)) ∈ C :=
    ⟨∅, fun _ => univ, by simp, by simp⟩
  let D : Set (Set (Path A × Path E)) := Set.image2 (· ×ˢ ·) {s : Set (Path A) | MeasurableSet s} C
  have hDu : (univ : Set (Path A × Path E)) ∈ D :=
    ⟨univ, by change MeasurableSet (univ : Set (Path A)); exact MeasurableSet.univ,
      univ, hCu, Set.univ_prod_univ⟩
  have hD : MeasurableSpace.generateFrom D = (inferInstance : MeasurableSpace (Path A × Path E)) :=
    generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet generateFrom_squareCylinders
      isCountablySpanning_measurableSet ⟨fun _ => univ, fun _ => hCu, Set.iUnion_const _⟩
  let C' := (fun s => pair ⁻¹' s) '' D
  have hC' : (inferInstance : MeasurableSpace (Path (A × E))) = MeasurableSpace.generateFrom C' := by
    rw [hm, ← hD, MeasurableSpace.comap_generateFrom]
  have hDpi : IsPiSystem D := MeasurableSpace.isPiSystem_measurableSet.prod
    (isPiSystem_squareCylinders (fun _ => MeasurableSpace.isPiSystem_measurableSet)
      (fun _ => MeasurableSet.univ))
  have htop : V = ⊤ := by
    apply closed_eq_top_of_indicators V hC' (hDpi.comap pair)
      (show (univ : Set (Path (A × E))) ∈ C' from ⟨univ, hDu, preimage_univ⟩)
    rintro _ ⟨_, ⟨d, hd, _, ⟨J, e, he, rfl⟩, rfl⟩, rfl⟩ hs
    let b := d.indicator (fun _ => (1 : ℂ))
    let c : Set (J → E) := univ.pi fun i => e i
    let g := c.indicator (fun _ => (1 : ℂ))
    have hcm : MeasurableSet c := MeasurableSet.pi (Set.to_countable _) fun i _ =>
      he (i : ℤ) (mem_univ _)
    have hb : Measurable b := measurable_const.indicator hd
    have hg : Measurable g := measurable_const.indicator hcm
    have hb' : ∃ C : ℝ, ∀ x, ‖b x‖ ≤ C := ⟨1, fun x => by
      by_cases hx : x ∈ d <;> simp [b, hx]⟩
    have hg' : ∃ C : ℝ, ∀ x, ‖g x‖ ≤ C := ⟨1, fun x => by
      by_cases hx : x ∈ c <;> simp [g, hx]⟩
    let v := indicatorConstLp 2 hs (measure_ne_top μ _) (1 : ℂ)
    have hv : (v : Path (A × E) → ℂ) =ᵐ[μ]
        fun x => b (background x) * g (fun i => (x i).2) := by
      apply indicatorConstLp_coeFn.trans (Eventually.of_forall fun x => ?_)
      have hc : (fun i : J => (x i).2) ∈ c ↔ obs x ∈ (↑J : Set ℤ).pi e := by
        simp only [c, Set.mem_pi, Finset.mem_coe]
        exact ⟨fun hg i hi => hg ⟨i, hi⟩ (mem_univ _), fun hg i _ => hg i i.prop⟩
      by_cases hx : background x ∈ d <;> by_cases hy : obs x ∈ (↑J : Set ℤ).pi e <;>
        simp [b, g, hx, hy, hc, pair]
    change P v - P (Q v) = 0
    exact sub_eq_zero.mpr (block_projection_eq joint K h b J g hb hb' hg hg' v hv)
  have hW (v : Lp ℂ 2 μ) : P v = P (Q v) := by
    have hv : v ∈ V := htop ▸ (show v ∈ (⊤ : ClosedSubmodule ℂ (Lp ℂ 2 μ)) from trivial)
    exact sub_eq_zero.mp (show P v - P (Q v) = 0 from hv)
  apply Submodule.orthogonal_le_orthogonal_iff.mp
  intro v hv
  have hq0 : Q v = 0 := (Submodule.starProjection_apply_eq_zero_iff _).mpr hv
  exact (Submodule.starProjection_apply_eq_zero_iff _).mp
    (show P v = 0 by rw [hW, hq0, map_zero])


private theorem background_preserving (joint : ProcessLaw (A × E)) :
    MeasurePreserving (background : Path (A × E) → Path A)
      (joint : Measure (Path (A × E))) (firstProcessMarginal joint : Measure (Path A)) :=
  ⟨measurable_background, rfl⟩

private theorem background_event_ae_iff (joint : ProcessLaw (A × E))
    {s t : Set (Path A)} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (background : Path (A × E) → Path A) ⁻¹' s =ᵐ[(joint : Measure (Path (A × E)))]
      background ⁻¹' t ↔ s =ᵐ[(firstProcessMarginal joint : Measure (Path A))] t := by
  rw [← measure_symmDiff_eq_zero_iff, ← measure_symmDiff_eq_zero_iff,
    ← (background_preserving joint).map_eq, Measure.map_apply measurable_background (hs.symmDiff ht),
    preimage_symmDiff]

private theorem invariant_background_event (joint : ProcessLaw (A × E))
    (K : Path (A × E) → Path (ProbabilityMeasure E)) (h : ProductSampling joint K)
    {s : Set (Path (A × E))} (hs : MeasurableSet s)
    (hi : shift ⁻¹' s =ᵐ[(joint : Measure (Path (A × E)))] s) :
    ∃ t : Set (Path A), MeasurableSet t ∧
      shift ⁻¹' t =ᵐ[(firstProcessMarginal joint : Measure (Path A))] t ∧
      s =ᵐ[(joint : Measure (Path (A × E)))] background ⁻¹' t := by
  let μ : Measure (Path (A × E)) := joint
  let F := indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℂ)
  have hFi : F ∈ lpMeas ℂ ℂ (invariantFieldValue μ shift) 2 μ :=
    mem_lpMeas_indicatorConstLp ComplexShiftLimits.MeanProjection.invariantField_le ⟨hs, hi⟩
      (measure_ne_top μ s)
  have hFb := joint_invariants_le_background joint K h hFi
  have ha := mem_lpMeas_iff_aestronglyMeasurable.mp hFb
  let u := ha.mk (F : Path (A × E) → ℂ)
  let r := u ⁻¹' {(1 : ℂ)}
  have hr : MeasurableSet[backgroundField (A := A) (E := E)] r :=
    ha.stronglyMeasurable_mk.measurable (measurableSet_singleton _)
  obtain ⟨t, ht, htr⟩ := hr
  have herr : s =ᵐ[μ] r := by
    filter_upwards [ha.ae_eq_mk, (indicatorConstLp_coeFn (p := 2) (hs := hs)
      (μ := μ) (c := (1 : ℂ)))] with x hx hFx
    change (x ∈ s) = (u x ∈ ({1} : Set ℂ))
    have he : u x = s.indicator (fun _ => (1 : ℂ)) x := hx.symm.trans hFx
    by_cases hxs : x ∈ s <;> simp [he, hxs]
  have he : s =ᵐ[μ] background ⁻¹' t := htr ▸ herr
  refine ⟨t, ht, ?_, he⟩
  have hshift : Measurable (shift : Path A → Path A) :=
    Measurable.of_eval fun i => measurable_pi_apply (i + 1)
  apply (background_event_ae_iff joint (ht.preimage hshift) ht).mp
  have hmp := (shift_preserving joint h.1).quasiMeasurePreserving
  exact (hmp.ae_eq_comp he).symm.trans (hi.trans he)

theorem invariantInformation : InvariantInformation := by
  intro A E _ _ joint K h μ ν
  apply le_antisymm
  · rintro s ⟨r, hr, hsr⟩
    have hr' : MeasurableSet r ∧ shift ⁻¹' r =ᵐ[μ] r := hr
    obtain ⟨t, ht, hit, he⟩ := invariant_background_event joint K h hr'.1 hr'.2
    exact ⟨background ⁻¹' t, ⟨t, ⟨ht, hit⟩, rfl⟩, hsr.trans he⟩
  · rintro s ⟨r, ⟨t, ht, rfl⟩, hsr⟩
    have ht' : MeasurableSet t ∧ shift ⁻¹' t =ᵐ[ν] t := ht
    exact ⟨background ⁻¹' t, ⟨measurable_background ht'.1,
      (background_preserving joint).quasiMeasurePreserving.ae_eq_comp ht'.2⟩, hsr⟩

theorem ergodicProductSampling : ErgodicProductSampling := by
  intro A E _ _ joint K h hE
  have hS := shift_preserving joint h.1
  refine ⟨hS, ⟨?_⟩⟩
  intro s hs hi
  let μ : Measure (Path (A × E)) := joint
  obtain ⟨r, hr, hsr⟩ := hs
  have hir : shift ⁻¹' r =ᵐ[μ] r :=
    (hS.quasiMeasurePreserving.ae_eq_comp hsr).symm.trans (hi.trans hsr)
  obtain ⟨t, ht, hit, he⟩ := invariant_background_event joint K h hr hir
  have hconst := hE.toPreErgodic.ae_empty_or_univ ht.nullMeasurableSet hit
  rw [eventuallyEmptyOrUniv_iff']
  rcases hconst with ht₀ | ht₁
  · exact Or.inl (hsr.trans (he.trans ((background_preserving joint).quasiMeasurePreserving.ae_eq_comp ht₀)))
  · exact Or.inr (hsr.trans (he.trans ((background_preserving joint).quasiMeasurePreserving.ae_eq_comp ht₁)))


end
end ArithmeticShiftLaws.BlockProjection
