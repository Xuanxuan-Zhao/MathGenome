import MathGenome.Internal.ShiftLimits.ShiftLimits.Words.Coherence
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.OrbitConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Algebra.InfiniteSum.Real

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace ShiftLimits

noncomputable section

open OrbitConvergenceSpec (OrbitAlphabet)

abbrev ErrorVanishesInProbability := @OrbitConvergenceSpec.ErrorVanishesInProbability
abbrev orbitResidualLaw := @OrbitConvergenceSpec.orbitResidualLaw
abbrev orbitConditionalLaw := @OrbitConvergenceSpec.orbitConditionalLaw

open private arcProbabilityLp arcProbabilityLp_injective dist_arcProbabilityLp
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Entropy.ArcInjection
open private labelConditionalLaw_apply from MathGenome.Internal.ShiftLimits.ShiftLimits.Words.CodeBound

@[instance_reducible] private def arcMetric (α : ℝ) (hα : IsArcLength α) : MetricSpace (ProbabilityMeasure Circle) :=
  let e := arcProbabilityLp α hα
  let hi := arcProbabilityLp_injective α hα
  have hc : Continuous e := continuous_arc_probability_toLp α hα
  (MetricSpace.induced e hi inferInstance).replaceTopology (hc.isClosedEmbedding hi).isEmbedding.eq_induced

private theorem arcMetric_dist (α : ℝ) (hα : IsArcLength α) (μ ν : ProbabilityMeasure Circle) :
    @dist _ (arcMetric α hα).toDist μ ν = arcDistance α μ ν :=
  dist_arcProbabilityLp α hα μ ν

private theorem continuous_orbit (ν : ProbabilityMeasure Circle) :
    Continuous (fun v : Circle => rotateLaw v ν) := by
  rw [continuous_iff_continuousAt]
  intro v
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp_rw [show ∀ w : Circle, (rotateLaw w ν : Measure Circle) =
    Measure.map (fun z : Circle => w * z) (ν : Measure Circle) from fun _ => rfl]
  have hmap (w : Circle) : (∫ z, f z ∂Measure.map (fun z : Circle => w * z) (ν : Measure Circle)) =
      ∫ z, f (w * z) ∂(ν : Measure Circle) :=
    integral_map (measurable_const.mul measurable_id).aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [hmap]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖) ?_ ?_
    (integrable_const _) ?_
  · exact Eventually.of_forall fun w =>
      (f.continuous.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun w => Eventually.of_forall fun z => f.norm_coe_le_norm (w * z)
  · exact Eventually.of_forall fun z =>
      (f.continuous.comp (continuous_id.mul continuous_const)).continuousAt

private theorem vanishes_mono {Ω ι : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {l : Filter ι} {f g : ι → Ω → ℝ}
    (h : ∀ᶠ j in l, ∀ x, f j x ≤ g j x) (hg : ErrorVanishesInProbability P l g) :
    ErrorVanishesInProbability P l f := by
  intro ε hε
  exact squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (h.mono fun _ hj => measureReal_mono fun x hx => le_trans hx (hj x)) (hg ε hε)

private theorem vanishes_add {Ω ι : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {l : Filter ι} {f g : ι → Ω → ℝ}
    (hf : ErrorVanishesInProbability P l f) (hg : ErrorVanishesInProbability P l g) :
    ErrorVanishesInProbability P l (fun j x => f j x + g j x) := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_)
    (by simpa only [zero_add] using (hf (ε / 2) hhalf).add (hg (ε / 2) hhalf))
  refine (measureReal_mono (s₂ := {x | ε / 2 ≤ f j x} ∪ {x | ε / 2 ≤ g j x}) ?_).trans
    (measureReal_union_le _ _)
  intro x hx
  change ε ≤ f j x + g j x at hx
  by_contra! hn
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hn
  linarith [hn.1, hn.2]

private theorem vanishes_const_error {Ω ι : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) {l : Filter ι} {a : ι → ℝ}
    (h : Tendsto a l (𝓝 0)) : ErrorVanishesInProbability P l (fun j _ => a j) := by
  intro ε hε
  refine tendsto_const_nhds.congr' ((h.eventually_lt_const hε).mono fun j hj => ?_)
  have : {x : Ω | ε ≤ a j} = ∅ := by simp [not_le.mpr hj]
  change 0 = (P : Measure Ω).real {x | ε ≤ a j}
  rw [this, measureReal_empty]

private theorem vanishes_of_label_bound {Ω ι : Type*} [MeasurableSpace Ω]
    {L : ι → Type*} [∀ j, Fintype (L j)]
    (P : ProbabilityMeasure Ω) {l : Filter ι} {B : ∀ j, Ω → L j}
    {d : ∀ j, L j → ℝ} {b : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ j, c * (∑ a, (P : Measure Ω).real (B j ⁻¹' {a}) * d j a ^ 2) ≤ b j)
    (hb : Tendsto b l (𝓝 0)) :
    ErrorVanishesInProbability P l (fun j x => d j (B j x)) := by
  classical
  intro ε hε
  have hcε : 0 < c * ε ^ 2 := by positivity
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_)
    (by simpa using hb.div_const (c * ε ^ 2))
  let S : L j → Set Ω := fun a => if ε ≤ d j a then B j ⁻¹' {a} else ∅
  have hS : {x | ε ≤ d j (B j x)} = ⋃ a, S a := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, S]
    constructor
    · intro hx
      exact ⟨B j x, by simp [hx]⟩
    · rintro ⟨a, ha⟩
      split at ha
      · simp only [mem_preimage, mem_singleton_iff] at ha
        simpa only [ha] using ‹ε ≤ d j a›
      · exact (notMem_empty x ha).elim
  change (P : Measure Ω).real {x | ε ≤ d j (B j x)} ≤ b j / (c * ε ^ 2)
  rw [le_div_iff₀ hcε, hS]
  calc
    _ ≤ (∑ a, (P : Measure Ω).real (S a)) * (c * ε ^ 2) :=
      mul_le_mul_of_nonneg_right (measureReal_iUnion_fintype_le S) hcε.le
    _ ≤ c * (∑ a, (P : Measure Ω).real (B j ⁻¹' {a}) * d j a ^ 2) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : ε ≤ d j a
      · simp only [S, ite_eq_left ha]
        rw [mul_left_comm c]
        gcongr

      · simp only [S, ite_eq_right ha, measureReal_empty, zero_mul]
        positivity
    _ ≤ _ := h j

private theorem conditionalLaw_map {Ω Ω' L : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace L] [MeasurableSingletonClass L]
    (P : ProbabilityMeasure Ω) {f : Ω → Ω'} (hf : Measurable f)
    {Z : Ω' → Circle} (hZ : Measurable Z) {B : Ω' → L} (hB : Measurable B) (b : L) :
    labelConditionalLaw (P.map f) Z hZ B b =
      labelConditionalLaw P (Z ∘ f) (hZ.comp hf) (B ∘ f) b := by
  classical
  have hB' := hB (measurableSet_singleton b)
  have hw := P.map_apply' hf.aemeasurable hB'
  by_cases hn : (P.map f : Measure Ω') (B ⁻¹' {b}) = 0
  · have hn' : (P : Measure Ω) ((B ∘ f) ⁻¹' {b}) = 0 := hw.symm.trans hn
    change Measure.map f (P : Measure Ω) (B ⁻¹' {b}) = 0 at hn
    simp [labelConditionalLaw, CodeBoundSpec.labelConditionalLaw, hn, hn']
    rfl
  have hn' : (P : Measure Ω) ((B ∘ f) ⁻¹' {b}) ≠ 0 := hw ▸ hn
  apply Subtype.ext
  apply Measure.ext
  intro A hA
  change (labelConditionalLaw (P.map f) Z hZ B b : Measure Circle) A =
    (labelConditionalLaw P (Z ∘ f) (hZ.comp hf) (B ∘ f) b : Measure Circle) A
  rw [labelConditionalLaw_apply _ hZ B b hn hA,
    labelConditionalLaw_apply _ (hZ.comp hf) (B ∘ f) b hn' hA,
    cond_apply hB', cond_apply (hB.comp hf (measurableSet_singleton b))]
  rw [hw, P.map_apply' hf.aemeasurable (hB'.inter (hZ hA))]
  rfl


private theorem eventually_double_atTop {p : ℕ × ℕ → Prop}
    (h : ∀ᶠ jk in (atTop : Filter ℕ) ×ˢ atTop, p jk) :
    ∃ N, ∀ j k, N ≤ j → N ≤ k → p (j, k) := by
  obtain ⟨a, ha, b, hb, hp⟩ := eventually_prod_iff.mp h
  obtain ⟨N, hN⟩ := eventually_atTop.mp ha
  obtain ⟨M, hM⟩ := eventually_atTop.mp hb
  exact ⟨max N M, fun j k hj hk =>
    hp (hN j ((le_max_left _ _).trans hj)) (hM k ((le_max_right _ _).trans hk))⟩

/-- A subsequence with summable exceptional probabilities yields a measurable compact-valued
limit. The Cauchy bound then controls the full sequence. -/
private theorem cauchy_in_probability_limit {Ω E : Type*} [MeasurableSpace Ω]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (P : ProbabilityMeasure Ω)
    {S : Set E} (hS : IsCompact S) (a : E) (ha : a ∈ S)
    {R : ℕ → Ω → E} (hR : ∀ n, Measurable (R n)) (hmem : ∀ n x, R n x ∈ S)
    (h : ErrorVanishesInProbability P (atTop ×ˢ atTop)
      (fun jk : ℕ × ℕ => fun x => dist (R jk.1 x) (R jk.2 x))) :
    ∃ K : Ω → E, Measurable K ∧ (∀ x, K x ∈ S) ∧
      ErrorVanishesInProbability P atTop (fun j x => dist (R j x) (K x)) := by
  classical
  let q : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  have hq (n : ℕ) : 0 < q n := by dsimp [q]; positivity
  choose N hN using fun n : ℕ =>
    eventually_double_atTop ((h (q n) (hq n)).eventually_lt_const (hq n))
  let ns : ℕ → ℕ := Nat.rec (N 0) (fun n k => max (N (n + 1)) (k + 1))
  have hns (n : ℕ) : N n ≤ ns n := by
    cases n
    · exact le_rfl
    · exact le_max_left _ _
  have hns' (n : ℕ) : ns n < ns (n + 1) :=
    (Nat.lt_succ_self _).trans_le (le_max_right _ _)
  have hmono : StrictMono ns := strictMono_nat_of_lt_succ hns'
  let A : ℕ → Set Ω := fun n => {x | q n ≤ dist (R (ns n) x) (R (ns (n + 1)) x)}
  have hA (n : ℕ) : (P : Measure Ω) (A n) ≤ (2 : ℝ≥0∞)⁻¹ ^ n := by
    have hh := hN n (ns n) (ns (n + 1)) (hns n) ((hns n).trans (hns' n).le)
    have he := ENNReal.ofReal_le_ofReal hh.le
    change ENNReal.ofReal ((P : Measure Ω) (A n)).toReal ≤ ENNReal.ofReal (q n) at he
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
    rw [show q n = ((2 : ℝ)⁻¹) ^ n by simp [q, one_div],
      ENNReal.ofReal_pow (by norm_num : 0 ≤ (2 : ℝ)⁻¹),
      ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)), ENNReal.ofReal_ofNat] at he
    exact he
  have hBC : ∀ᵐ x ∂(P : Measure Ω), ∀ᶠ n in atTop, x ∉ A n := by
    apply ae_eventually_notMem
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hA)
    simpa only [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv] using
      ENNReal.ofNat_ne_top (n := 2)
  have hlim : ∀ᵐ x ∂(P : Measure Ω), ∃ z, Tendsto (fun n => R (ns n) x) atTop (𝓝 z) := by
    filter_upwards [hBC] with x hx
    obtain ⟨r, hr⟩ := eventually_atTop.mp hx
    have hc : CauchySeq (fun n => R (ns n) x) := by
      rw [← cauchySeq_shift r]
      apply cauchySeq_of_dist_le_of_summable (fun n => q (n + r))
      · intro n
        have hh := hr (n + r) (by omega)
        change ¬ q (n + r) ≤ dist (R (ns (n + r)) x) (R (ns (n + r + 1)) x) at hh
        simpa only [Nat.add_right_comm n 1 r] using (lt_of_not_ge hh).le
      · exact (summable_geometric_of_abs_lt_one (by norm_num : |(1 / 2 : ℝ)| < 1)).comp_injective
          (add_left_injective r)
    obtain ⟨z, -, hz⟩ := cauchySeq_tendsto_of_isComplete hS.isComplete
      (fun n => hmem (ns n) x) hc
    exact ⟨z, hz⟩
  obtain ⟨K', hK', hlim'⟩ := measurable_limit_of_tendsto_metrizable_ae
    (fun n => (hR (ns n)).aemeasurable) hlim
  let G : Ω → E := (K' ⁻¹' S).piecewise K' (fun _ => a)
  have hG : Measurable G := hK'.piecewise (hK' hS.isClosed.measurableSet) measurable_const
  have hGmem (x : Ω) : G x ∈ S := by
    by_cases hx : K' x ∈ S <;> simp [G, hx, ha]
  have hsub : ErrorVanishesInProbability P atTop (fun n x => dist (R (ns n) x) (G x)) := by
    apply tendstoInMeasure_iff_measureReal_dist.mp
    refine tendstoInMeasure_of_tendsto_ae (fun n => (hR (ns n)).aestronglyMeasurable) ?_
    filter_upwards [hlim'] with x hx
    have hsx : K' x ∈ S :=
      hS.isClosed.mem_of_tendsto hx (Eventually.of_forall fun n => hmem (ns n) x)
    simpa [G, hsx] using hx
  refine ⟨G, hG, hGmem, fun ε hε => ?_⟩
  have hε' : 0 < ε / 2 := by positivity
  apply tendsto_order.mpr
  constructor
  · exact fun δ hδ => Eventually.of_forall fun _ => hδ.trans_le measureReal_nonneg
  · intro δ hδ
    have hδ' : 0 < δ / 2 := by positivity
    obtain ⟨B, hB⟩ := eventually_double_atTop ((h (ε / 2) hε').eventually_lt_const hδ')
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((hsub (ε / 2) hε').eventually_lt_const hδ')
    refine eventually_atTop.mpr ⟨B, fun j hj => ?_⟩
    let n := max B M
    have hnn : n ≤ ns n := hmono.id_le n
    have h₁ := hB j (ns n) hj ((le_max_left B M).trans hnn)
    have h₂ := hM n (le_max_right B M)
    let U : Set Ω := {x | ε / 2 ≤ dist (R j x) (R (ns n) x)}
    let V : Set Ω := {x | ε / 2 ≤ dist (R (ns n) x) (G x)}
    have hUV : {x | ε ≤ dist (R j x) (G x)} ⊆ U ∪ V := by
      intro x hx
      change ε ≤ dist (R j x) (G x) at hx
      by_contra! hab
      simp only [U, V, mem_union, mem_ofPred_eq, not_or, not_le] at hab
      linarith [dist_triangle (R j x) (R (ns n) x) (G x), hab.1, hab.2]
    exact ((measureReal_mono hUV).trans (measureReal_union_le U V)).trans_lt
      (by change (P : Measure Ω).real U < δ / 2 at h₁
          change (P : Measure Ω).real V < δ / 2 at h₂
          linarith)

/-- A weakly Borel-measurable probability law is measurable for the evaluation σ-field. -/
private theorem measurable_from_weak_borel :
    @Measurable (ProbabilityMeasure Circle) (ProbabilityMeasure Circle)
      (borel (ProbabilityMeasure Circle)) inferInstance id := by
  letI : MeasurableSpace (ProbabilityMeasure Circle) := borel (ProbabilityMeasure Circle)
  letI : BorelSpace (ProbabilityMeasure Circle) := ⟨rfl⟩
  apply Measurable.subtype_mk
  refine @Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (ProbabilityMeasure Circle)
    Circle _ _ (fun μ => (μ : Measure Circle)) (fun μ => μ.property) _
    (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed ?_
  intro A hA
  apply UpperSemicontinuous.measurable
  rw [upperSemicontinuous_iff_limsup_le]
  exact fun μ => ProbabilityMeasure.limsup_measure_closed_le_of_tendsto tendsto_id hA

private theorem orbit_limit_at_origin {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (α : ℝ) (hα : IsArcLength α)
    (ν : ProbabilityMeasure Circle) {R : ℕ → Ω → ProbabilityMeasure Circle}
    (hR : ∀ n, @Measurable Ω (ProbabilityMeasure Circle) _
      (borel (ProbabilityMeasure Circle)) (R n))
    (hmem : ∀ n x, R n x ∈ range (fun v : Circle => rotateLaw v ν))
    (h : ErrorVanishesInProbability P (atTop ×ˢ atTop)
      (fun jk : ℕ × ℕ => fun x => arcDistance α (R jk.1 x) (R jk.2 x))) :
    ∃ K : Ω → ProbabilityMeasure Circle, Measurable K ∧
      @Measurable Ω (ProbabilityMeasure Circle) _ (borel (ProbabilityMeasure Circle)) K ∧
      (∀ x, K x ∈ range (fun v : Circle => rotateLaw v ν)) ∧
      ErrorVanishesInProbability P atTop (fun j x => arcDistance α (R j x) (K x)) := by
  letI : MetricSpace (ProbabilityMeasure Circle) := arcMetric α hα
  letI : MeasurableSpace (ProbabilityMeasure Circle) := borel (ProbabilityMeasure Circle)
  letI : BorelSpace (ProbabilityMeasure Circle) := ⟨rfl⟩
  have hS := isCompact_range (continuous_orbit ν)
  obtain ⟨K, hK, hKS, ht⟩ := cauchy_in_probability_limit P hS (rotateLaw 1 ν)
    ⟨1, rfl⟩ hR hmem (by simpa only [arcMetric_dist α hα] using h)
  exact ⟨K, measurable_from_weak_borel.comp hK, hK, hKS,
    by simpa only [arcMetric_dist α hα] using ht⟩

private theorem probability_map_comp {Ω E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : ProbabilityMeasure Ω) {f : Ω → E} {g : E → F} (hf : Measurable f) (hg : Measurable g) :
    (P.map f).map g = P.map (g ∘ f) :=
  Subtype.ext (Measure.map_map hg hf)

private theorem factor_rotation_error {E L : Type*} [MeasurableSpace E]
    [MeasurableSpace L] [MeasurableSingletonClass L] [Fintype L]
    (α : ℝ) (P : ProcessLaw E) {Q : E → Circle × L} (hQ : Measurable Q) (c : L → Circle) :
    conditionalRotationError α (P.map (symbolCoding Q)) c =
    ∑ b, (P : Measure (Path E)).real ((fun x => (Q (x 0)).2) ⁻¹' {b}) *
      arcDistance α
        (labelConditionalLaw P (fun x => (Q (x 0)).1)
          (measurable_fst.comp (hQ.comp (measurable_pi_apply 0))) (fun x => (Q (x 0)).2) b)
        (rotateLaw (c b) (P.map (fun x => (Q (x 0)).1 * (c (Q (x 0)).2)⁻¹))) ^ 2 := by
  let f := symbolCoding Q
  have hf := measurable_symbolCoding hQ
  have hZ : Measurable (fun x : Path (Circle × L) => (x 0).1) :=
    measurable_fst.comp (measurable_pi_apply 0)
  have hB : Measurable (fun x : Path (Circle × L) => (x 0).2) :=
    measurable_snd.comp (measurable_pi_apply 0)
  have hR : Measurable (fun x : Path (Circle × L) => (x 0).1 * (c (x 0).2)⁻¹) :=
    hZ.mul (((measurable_of_finite c).comp hB).inv)
  change CoherenceSpec.conditionalRotationError α (P.map f) c = _
  unfold CoherenceSpec.conditionalRotationError
  apply Finset.sum_congr rfl
  intro b _
  rw [ProbabilityMeasure.toMeasure_map, map_measureReal_apply hf (hB (measurableSet_singleton b))]
  change _ * arcDistance α (labelConditionalLaw (P.map f) _ hZ _ b)
    (rotateLaw (c b) ((P.map f).map _)) ^ 2 = _
  erw [conditionalLaw_map P hf hZ hB b]
  rw [probability_map_comp P hf hR]
  rfl

private def translatePath {E : Type*} (i : ℤ) (x : Path E) : Path E := fun j => x (j + i)

private theorem measurable_translatePath {E : Type*} [MeasurableSpace E] (i : ℤ) :
    Measurable (translatePath (E := E) i) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (j + i)

private theorem stationary_translate {E : Type*} [MeasurableSpace E] {P : ProcessLaw E}
    (hP : Stationary P) (i : ℤ) :
    MeasurePreserving (translatePath i) (P : Measure (Path E)) (P : Measure (Path E)) := by
  let e : Path E ≃ᵐ Path E :=
    { toFun := translatePath 1
      invFun := translatePath (-1)
      left_inv := fun x => by funext j; simp [translatePath]
      right_inv := fun x => by funext j; simp [translatePath]
      measurable_toFun := measurable_translatePath _
      measurable_invFun := measurable_translatePath _ }
  have hp : MeasurePreserving e (P : Measure (Path E)) (P : Measure (Path E)) :=
    (stationary_iff_measurePreserving P).mp hP
  have hm : MeasurePreserving (translatePath (-1)) (P : Measure (Path E)) (P : Measure (Path E)) :=
    hp.symm e
  induction i using Int.induction_on with
  | zero =>
    have : translatePath (E := E) 0 = id := by funext x j; simp [translatePath]
    rw [this]
    exact MeasurePreserving.id _
  | succ i hi =>
    convert hp.comp hi using 1
    funext x j
    simp [e, translatePath]
    congr 1
    omega
  | pred i hi =>
    convert hm.comp hi using 1
    funext x j
    simp [translatePath]
    congr 1
    omega

private theorem vanishes_precomp {Ω ι : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {l : Filter ι} {f : ι → Ω → ℝ} {T : Ω → Ω}
    (hT : MeasurePreserving T (P : Measure Ω) (P : Measure Ω))
    (hf : ∀ j, Measurable (f j)) (h : ErrorVanishesInProbability P l f) :
    ErrorVanishesInProbability P l (fun j x => f j (T x)) := by
  intro ε hε
  refine (h ε hε).congr' (Eventually.of_forall fun j => ?_)
  have hs : MeasurableSet {x | ε ≤ f j x} := (hf j) measurableSet_Ici
  change (P : Measure Ω).real {x | ε ≤ f j x} =
    (P : Measure Ω).real (T ⁻¹' {x | ε ≤ f j x})
  rw [← map_measureReal_apply hT.measurable hs, hT.map_eq]

private theorem vanishes_comp {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {l : Filter ι} {m : Filter κ} {f : ι → Ω → ℝ}
    {g : κ → ι} (hg : Tendsto g m l) (hf : ErrorVanishesInProbability P l f) :
    ErrorVanishesInProbability P m (fun k x => f (g k) x) :=
  fun ε hε => (hf ε hε).comp hg

private theorem factor_marginal {E L : Type*} [MeasurableSpace E] [MeasurableSpace L]
    (P : ProcessLaw E) {Q : E → Circle × L} (hQ : Measurable Q) :
    firstProcessMarginal (P.map (symbolCoding Q)) =
      P.map (symbolCoding (Prod.fst ∘ Q)) :=
  probability_map_comp P (measurable_symbolCoding hQ) (measurable_symbolCoding measurable_fst)

private theorem stationary_adjoin_pathCoding {E A : Type*} [MeasurableSpace E]
    [MeasurableSpace A] {Γ : ProcessLaw E} (hΓ : Stationary Γ)
    {K₀ : Path E → A} (hK₀ : Measurable K₀) :
    Stationary (Γ.map (fun x i => (x i, pathCoding K₀ x i))) := by
  let T : Path E → Path (E × A) := fun x i => (x i, pathCoding K₀ x i)
  have hT : Measurable T :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i).prodMk
      ((measurable_pi_apply i).comp (measurable_pathCoding hK₀))
  have hmp : MeasurePreserving T (Γ : Measure (Path E)) (Γ.map T : Measure _) := ⟨hT, rfl⟩
  apply (stationary_iff_measurePreserving (Γ.map T)).mpr
  apply hmp.of_semiconj ((stationary_iff_measurePreserving Γ).mp hΓ) _ measurable_shift
  intro x
  funext i
  change (x (i + 1), K₀ (fun j => x ((j + i) + 1))) =
    (x (i + 1), K₀ (fun j => x (j + (i + 1))))
  simp [add_assoc]

private theorem orbitConditionalLaw_translate {s : ℕ → Set Circle}
    {Γ : ProcessLaw (OrbitAlphabet s)} (hΓ : Stationary Γ)
    (j : ℕ) (i : ℤ) (x : Path (OrbitAlphabet s)) :
    orbitConditionalLaw Γ j i x = orbitConditionalLaw Γ j 0 (translatePath i x) := by
  have hT := stationary_translate hΓ i
  have hX : Measurable (fun x : Path (OrbitAlphabet s) => (x 0).1) :=
    measurable_fst.comp (measurable_pi_apply 0)
  have hY : Measurable (fun x : Path (OrbitAlphabet s) => (x 0).2 j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply 0))
  have hc := conditionalLaw_map Γ hT.measurable hX hY ((translatePath i x 0).2 j)
  have hm : Γ.map (translatePath i) = Γ := Subtype.ext hT.map_eq
  rw [hm] at hc
  simpa only [orbitConditionalLaw, OrbitConvergenceSpec.orbitConditionalLaw,
    translatePath, Function.comp_def, zero_add] using hc.symm

private theorem vanishes_of_translated_error {Ω ι : Type*} [MeasurableSpace Ω]
    {P : ProbabilityMeasure Ω} {l : Filter ι} {f : ι → Ω → ℝ} {T : Ω → Ω}
    (hT : MeasurePreserving T (P : Measure Ω) (P : Measure Ω))
    (hf : ∀ j, Measurable (f j)) (h : ErrorVanishesInProbability P l f)
    {g : ι → Ω → ℝ} (hg : ∀ j x, g j x = f j (T x)) :
    ErrorVanishesInProbability P l g := by
  have he : g = fun j x => f j (T x) := funext fun j => funext (hg j)
  rw [he]
  exact vanishes_precomp hT hf h

private theorem arcDistance_measurable {Ω : Type*} [MeasurableSpace Ω]
    (α : ℝ) (hα : IsArcLength α) {f g : Ω → ProbabilityMeasure Circle}
    (hf : @Measurable Ω (ProbabilityMeasure Circle) _ (borel (ProbabilityMeasure Circle)) f)
    (hg : @Measurable Ω (ProbabilityMeasure Circle) _ (borel (ProbabilityMeasure Circle)) g) :
    Measurable (fun x => arcDistance α (f x) (g x)) := by
  letI : MetricSpace (ProbabilityMeasure Circle) := arcMetric α hα
  letI : MeasurableSpace (ProbabilityMeasure Circle) := borel (ProbabilityMeasure Circle)
  letI : BorelSpace (ProbabilityMeasure Circle) := ⟨rfl⟩
  have he : (fun x => dist (f x) (g x)) = fun x => arcDistance α (f x) (g x) :=
    funext fun x => arcMetric_dist α hα (f x) (g x)
  rw [← he]
  exact hf.dist hg

private def orbitRotation {s : ℕ → Set Circle} (ν : ProbabilityMeasure Circle)
    (j : ℕ) (i : ℤ) (x : Path (OrbitAlphabet s)) : ProbabilityMeasure Circle :=
  rotateLaw (↑((x i).2 j) : Circle) ν

private theorem orbitRotation_translate {s : ℕ → Set Circle} (ν : ProbabilityMeasure Circle)
    (j : ℕ) (i : ℤ) (x : Path (OrbitAlphabet s)) :
    orbitRotation ν j i x = orbitRotation ν j 0 (translatePath i x) := by
  simp only [orbitRotation, translatePath, zero_add]

private theorem orbitRotation_measurable {s : ℕ → Set Circle} [∀ j, Fintype (s j)]
    (ν : ProbabilityMeasure Circle) (j : ℕ) :
    @Measurable (Path (OrbitAlphabet s)) (ProbabilityMeasure Circle) _
      (borel (ProbabilityMeasure Circle)) (orbitRotation ν j 0) := by
  letI : MeasurableSpace (ProbabilityMeasure Circle) := borel (ProbabilityMeasure Circle)
  have hY : Measurable (fun x : Path (OrbitAlphabet s) => (x 0).2 j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply 0))
  exact (measurable_of_finite (fun a : s j => rotateLaw (↑a : Circle) ν)).comp hY

private theorem orbitConditionalLaw_measurable {s : ℕ → Set Circle} [∀ j, Fintype (s j)]
    (Γ : ProcessLaw (OrbitAlphabet s)) (j : ℕ) :
    @Measurable (Path (OrbitAlphabet s)) (ProbabilityMeasure Circle) _
      (borel (ProbabilityMeasure Circle)) (orbitConditionalLaw Γ j 0) := by
  letI : MeasurableSpace (ProbabilityMeasure Circle) := borel (ProbabilityMeasure Circle)
  let X : Path (OrbitAlphabet s) → Circle := fun x => (x 0).1
  have hX : Measurable X := measurable_fst.comp (measurable_pi_apply 0)
  let Y : Path (OrbitAlphabet s) → s j := fun x => (x 0).2 j
  have hY : Measurable Y :=
    (measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply 0))
  exact (measurable_of_finite (labelConditionalLaw Γ X hX Y)).comp hY

set_option maxHeartbeats 300000 in
private theorem translate_orbit_limit {s : ℕ → Set Circle} [∀ j, Fintype (s j)]
    (α : ℝ) (hα : IsArcLength α) (Γ : ProcessLaw (OrbitAlphabet s))
    (hΓ : Stationary Γ) (ν : ProbabilityMeasure Circle)
    (K₀ : Path (OrbitAlphabet s) → ProbabilityMeasure Circle) (hK₀ : Measurable K₀)
    (hK₀' : @Measurable _ (ProbabilityMeasure Circle) _
      (borel (ProbabilityMeasure Circle)) K₀)
    (hK₀mem : ∀ x, K₀ x ∈ range (fun v : Circle => rotateLaw v ν))
    (hpair : ErrorVanishesInProbability Γ (atTop ×ˢ atTop)
      (fun jk : ℕ × ℕ => fun x => arcDistance α
        (orbitRotation ν jk.1 0 x) (orbitRotation ν jk.2 0 x)))
    (hK₀lim : ErrorVanishesInProbability Γ atTop
      (fun j x => arcDistance α (orbitRotation ν j 0 x) (K₀ x)))
    (hCtoK : ErrorVanishesInProbability Γ atTop
      (fun j x => arcDistance α (orbitConditionalLaw Γ j 0 x) (K₀ x))) :
    (∀ i : ℤ, ErrorVanishesInProbability Γ (atTop ×ˢ atTop)
      (fun jk : ℕ × ℕ => fun x => arcDistance α
        (orbitRotation ν jk.1 i x) (orbitRotation ν jk.2 i x))) ∧
    ∃ K : Path (OrbitAlphabet s) → Path (ProbabilityMeasure Circle),
      Measurable K ∧
      (∀ x i, K x i ∈ range (fun v : Circle => rotateLaw v ν)) ∧
      Stationary (Γ.map (fun x i => (x i, K x i))) ∧
      (∀ i : ℤ, ErrorVanishesInProbability Γ atTop
        (fun j x => arcDistance α (orbitRotation ν j i x) (K x i))) ∧
      (∀ i : ℤ, ErrorVanishesInProbability Γ atTop
        (fun j x => arcDistance α (orbitConditionalLaw Γ j i x) (K x i))) := by
  constructor
  · intro i
    refine vanishes_of_translated_error (stationary_translate hΓ i) (fun jk => ?_) hpair
      (fun jk x => ?_)
    · exact arcDistance_measurable α hα (orbitRotation_measurable ν jk.1)
        (orbitRotation_measurable ν jk.2)
    · exact congrArg₂ (arcDistance α) (orbitRotation_translate ν jk.1 i x)
        (orbitRotation_translate ν jk.2 i x)
  refine ⟨pathCoding K₀, measurable_pathCoding hK₀, fun x i => hK₀mem (translatePath i x),
    stationary_adjoin_pathCoding hΓ hK₀, ?_, ?_⟩
  · intro i
    refine vanishes_of_translated_error (stationary_translate hΓ i) (fun j => ?_) hK₀lim
      (fun j x => ?_)
    · exact arcDistance_measurable α hα (orbitRotation_measurable ν j) hK₀'
    · exact congrArg (fun μ => arcDistance α μ (K₀ (translatePath i x)))
        (orbitRotation_translate ν j i x)
  · intro i
    refine vanishes_of_translated_error (stationary_translate hΓ i) (fun j => ?_) hCtoK
      (fun j x => ?_)
    · exact arcDistance_measurable α hα (orbitConditionalLaw_measurable Γ j) hK₀'
    · exact congrArg (fun μ => arcDistance α μ (K₀ (translatePath i x)))
        (orbitConditionalLaw_translate hΓ j i x)


set_option maxHeartbeats 800000 in
theorem orbitConvergence : OrbitConvergenceSpec.orbitConvergenceStatement := by
  classical
  intro s _ α hα Γ hΓ ν hEntropy hWeak hArc
  let Ω := Path (OrbitAlphabet s)
  let X : Ω → Circle := fun x => (x 0).1
  have hX : Measurable X := measurable_fst.comp (measurable_pi_apply 0)
  let Y : ∀ j, Ω → s j := fun j x => (x 0).2 j
  let u : ∀ j, s j → Circle := fun _ => Subtype.val
  have hY (j : ℕ) : Measurable (Y j) :=
    (measurable_pi_apply j).comp (measurable_snd.comp (measurable_pi_apply 0))
  let νs := orbitResidualLaw Γ
  let R : ℕ → Ω → ProbabilityMeasure Circle := fun j x => rotateLaw (u j (Y j x)) ν
  let R' : ℕ → Ω → ProbabilityMeasure Circle := fun j x => rotateLaw (u j (Y j x)) (νs j)
  let C : ℕ → Ω → ProbabilityMeasure Circle := fun j => orbitConditionalLaw Γ j 0
  let H : ℕ → ℝ := fun j => entropyRate (Γ.map (fun x i => (x i).2 j))
  let J : ℝ := arcEntropyRate α (firstProcessMarginal Γ)
  let gap : ℕ → ℝ := fun j => arcEntropy α (νs j) - J
  change Tendsto (fun j => arcEntropy α (νs j)) atTop (𝓝 J) at hArc
  have hgap : Tendsto gap atTop (𝓝 0) := by
    simpa only [sub_self] using hArc.sub (tendsto_const_nhds (x := J))
  change Tendsto H atTop (𝓝 0) at hEntropy
  let k : ℝ := 2 / Real.log 2
  have hk : 0 < k := div_pos (by norm_num) (Real.log_pos (by norm_num))
  let B : ∀ jk : ℕ × ℕ, Ω → s jk.1 × s jk.2 := fun jk x => (Y jk.1 x, Y jk.2 x)
  let CB : ∀ jk : ℕ × ℕ, s jk.1 × s jk.2 → ProbabilityMeasure Circle :=
    fun jk => labelConditionalLaw Γ X hX (B jk)
  let Cpair : (ℕ × ℕ) → Ω → ProbabilityMeasure Circle := fun jk x => CB jk (B jk x)
  -- Pull both comparisons with the common two-phase conditional law back to Γ.
  have hpairBound (jk : ℕ × ℕ) :
      let L := fun a : s jk.1 × s jk.2 => u jk.1 a.1
      let M := fun a : s jk.1 × s jk.2 => u jk.2 a.2
      (k * (∑ b, (Γ : Measure Ω).real (B jk ⁻¹' {b}) *
        arcDistance α (CB jk b) (rotateLaw (L b) (νs jk.1)) ^ 2)
          ≤ gap jk.1 + H jk.1 + H jk.2) ∧
      (k * (∑ b, (Γ : Measure Ω).real (B jk ⁻¹' {b}) *
        arcDistance α (CB jk b) (rotateLaw (M b) (νs jk.2)) ^ 2)
          ≤ gap jk.2 + H jk.1 + H jk.2) := by
    let Q : OrbitAlphabet s → Circle × (s jk.1 × s jk.2) :=
      fun a => (a.1, (a.2 jk.1, a.2 jk.2))
    have hQ : Measurable Q := measurable_fst.prodMk
      (((measurable_pi_apply jk.1).comp measurable_snd).prodMk
        ((measurable_pi_apply jk.2).comp measurable_snd))
    let Γ' := Γ.map (symbolCoding Q)
    have hΓ' : Stationary Γ' := stationary_symbolCoding hΓ hQ
    have hfst : firstProcessMarginal Γ' = firstProcessMarginal Γ := factor_marginal Γ hQ
    have hB' : secondProcessMarginal Γ' =
        Γ.map (symbolCoding (Prod.snd ∘ Q)) :=
      probability_map_comp Γ (measurable_symbolCoding hQ) (measurable_symbolCoding measurable_snd)
    have hL : firstProcessMarginal (secondProcessMarginal Γ') = Γ.map (fun x i => (x i).2 jk.1) := by
      rw [hB']
      exact probability_map_comp Γ (measurable_symbolCoding (measurable_snd.comp hQ))
        (measurable_symbolCoding measurable_fst)
    have hM : secondProcessMarginal (secondProcessMarginal Γ') = Γ.map (fun x i => (x i).2 jk.2) := by
      rw [hB']
      exact probability_map_comp Γ (measurable_symbolCoding (measurable_snd.comp hQ))
        (measurable_symbolCoding measurable_snd)
    let c := u jk.1 ∘ Prod.fst (β := s jk.2)
    let d := u jk.2 ∘ Prod.snd (α := s jk.1)
    have hres (e : s jk.1 × s jk.2 → Circle) :
        phaseResidualLaw Γ' e = Γ.map (fun x => X x * (e (B jk x))⁻¹) :=
      probability_map_comp Γ (measurable_symbolCoding hQ)
        ((measurable_fst.comp (measurable_pi_apply 0)).mul
          (((measurable_of_finite e).comp (measurable_snd.comp (measurable_pi_apply 0))).inv))
    have hres₁ : phaseResidualLaw Γ' c = νs jk.1 := hres c
    have hres₂ : phaseResidualLaw Γ' d = νs jk.2 := hres d
    have hh := conditionalLawCoherence α hα Γ' hΓ' (u jk.1) (u jk.2)
    change (k * conditionalRotationError α Γ' c ≤
      arcEntropy α (phaseResidualLaw Γ' c) - arcEntropyRate α (firstProcessMarginal Γ') +
        entropyRate (firstProcessMarginal (secondProcessMarginal Γ')) +
        entropyRate (secondProcessMarginal (secondProcessMarginal Γ'))) ∧
      (k * conditionalRotationError α Γ' d ≤
      arcEntropy α (phaseResidualLaw Γ' d) - arcEntropyRate α (firstProcessMarginal Γ') +
        entropyRate (firstProcessMarginal (secondProcessMarginal Γ')) +
        entropyRate (secondProcessMarginal (secondProcessMarginal Γ'))) at hh
    rw [hres₁, hres₂, hfst, hL, hM, factor_rotation_error α Γ hQ c,
      factor_rotation_error α Γ hQ d] at hh
    exact hh
  have hP₁ : ErrorVanishesInProbability Γ (atTop ×ˢ atTop)
      (fun jk : ℕ × ℕ => fun x => arcDistance α (Cpair jk x) (R' jk.1 x)) :=
    vanishes_of_label_bound Γ (B := B)
      (d := fun jk b => arcDistance α (CB jk b) (rotateLaw (u jk.1 b.1) (νs jk.1)))
      (b := fun jk => gap jk.1 + H jk.1 + H jk.2) hk (fun jk => (hpairBound jk).1)
      (by simpa using (((hgap.comp tendsto_fst).add (hEntropy.comp tendsto_fst)).add
        (hEntropy.comp tendsto_snd)))
  have hP₂ : ErrorVanishesInProbability Γ (atTop ×ˢ atTop)
      (fun jk : ℕ × ℕ => fun x => arcDistance α (Cpair jk x) (R' jk.2 x)) :=
    vanishes_of_label_bound Γ (B := B)
      (d := fun jk b => arcDistance α (CB jk b) (rotateLaw (u jk.2 b.2) (νs jk.2)))
      (b := fun jk => gap jk.2 + H jk.1 + H jk.2) hk (fun jk => (hpairBound jk).2)
      (by simpa using (((hgap.comp tendsto_snd).add (hEntropy.comp tendsto_fst)).add
        (hEntropy.comp tendsto_snd)))
  have hdiagBound (j : ℕ) :
      k * (∑ b, (Γ : Measure Ω).real (Y j ⁻¹' {b}) *
        arcDistance α (labelConditionalLaw Γ X hX (Y j) b) (rotateLaw (u j b) (νs j)) ^ 2)
        ≤ gap j + H j := by
    let Q : OrbitAlphabet s → Circle × s j := fun a => (a.1, a.2 j)
    have hQ : Measurable Q :=
      measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)
    let Γ' := Γ.map (symbolCoding Q)
    have hfst : firstProcessMarginal Γ' = firstProcessMarginal Γ := factor_marginal Γ hQ
    have hsnd : secondProcessMarginal Γ' = Γ.map (fun x i => (x i).2 j) :=
      probability_map_comp Γ (measurable_symbolCoding hQ) (measurable_symbolCoding measurable_snd)
    have hres : phaseResidualLaw Γ' (u j) = νs j :=
      probability_map_comp Γ (measurable_symbolCoding hQ)
        ((measurable_fst.comp (measurable_pi_apply 0)).mul
          (((measurable_of_finite (u j)).comp (measurable_snd.comp (measurable_pi_apply 0))).inv))
    have hh := conditionalLawCoherenceDiagonal α hα Γ' (stationary_symbolCoding hΓ hQ) (u j)
    change k * conditionalRotationError α Γ' (u j) ≤
      arcEntropy α (phaseResidualLaw Γ' (u j)) - arcEntropyRate α (firstProcessMarginal Γ') +
        entropyRate (secondProcessMarginal Γ') at hh
    rw [hfst, hsnd, hres, factor_rotation_error α Γ hQ (u j)] at hh
    exact hh
  have hD : ErrorVanishesInProbability Γ atTop
      (fun j x => arcDistance α (C j x) (R' j x)) :=
    vanishes_of_label_bound Γ (B := Y)
      (d := fun j b => arcDistance α (labelConditionalLaw Γ X hX (Y j) b)
        (rotateLaw (u j b) (νs j))) (b := fun j => gap j + H j)
      hk hdiagBound (by simpa using hgap.add hEntropy)
  have hdist := arcDistance_metric α hα
  have hsymm (a b : ProbabilityMeasure Circle) : arcDistance α a b = arcDistance α b a :=
    hdist.2.2.1 a b
  have htri (a b c : ProbabilityMeasure Circle) :
      arcDistance α a c ≤ arcDistance α a b + arcDistance α b c :=
    hdist.2.2.2 a b c
  have hsmall : Tendsto (fun j => arcDistance α (νs j) ν) atTop (𝓝 0) :=
    (arcDistance_weakConverges α hα _ _ _).mp hWeak
  have hR' : ErrorVanishesInProbability Γ atTop (fun j x => arcDistance α (R' j x) (R j x)) := by
    refine vanishes_mono (Eventually.of_forall fun j x => ?_) (vanishes_const_error Γ hsmall)
    exact (arcDistance_rotate α hα (u j (Y j x)) (νs j) ν).le
  have hpair' : ErrorVanishesInProbability Γ (atTop ×ˢ atTop)
      (fun jk : ℕ × ℕ => fun x => arcDistance α (R' jk.1 x) (R' jk.2 x)) := by
    refine vanishes_mono (Eventually.of_forall fun jk x => ?_) (vanishes_add hP₁ hP₂)
    rw [hsymm (Cpair jk x) (R' jk.1 x)]
    exact htri _ (Cpair jk x) _
  have hpair : ErrorVanishesInProbability Γ (atTop ×ˢ atTop)
      (fun jk : ℕ × ℕ => fun x => arcDistance α (R jk.1 x) (R jk.2 x)) := by
    refine vanishes_mono (Eventually.of_forall fun jk x => ?_)
      (vanishes_add (vanishes_comp tendsto_fst hR') (vanishes_add hpair' (vanishes_comp tendsto_snd hR')))
    rw [hsymm (R' jk.1 x) (R jk.1 x)]
    exact (htri (R jk.1 x) (R' jk.1 x) (R jk.2 x)).trans
      (add_le_add_right (htri (R' jk.1 x) (R' jk.2 x) (R jk.2 x)) _)
  have hRBorel (j : ℕ) : @Measurable Ω (ProbabilityMeasure Circle) _
      (borel (ProbabilityMeasure Circle)) (R j) := orbitRotation_measurable ν j
  obtain ⟨K₀, hK₀, hK₀', hK₀mem, hK₀lim⟩ := orbit_limit_at_origin Γ α hα ν hRBorel
    (fun j x => ⟨u j (Y j x), rfl⟩) hpair
  have hCtoK : ErrorVanishesInProbability Γ atTop (fun j x => arcDistance α (C j x) (K₀ x)) :=
    vanishes_mono (hg := vanishes_add hD (vanishes_add hR' hK₀lim))
      (Eventually.of_forall fun j x =>
        (htri (C j x) (R' j x) (K₀ x)).trans
          (add_le_add_right (htri (R' j x) (R j x) (K₀ x)) _))
  exact translate_orbit_limit α hα Γ hΓ ν K₀ hK₀ hK₀' hK₀mem hpair hK₀lim hCtoK

end

end ShiftLimits
