import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C03_FLAT_BLOWUP
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_RECTIFIABLE_STRUCTURE
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.FlatConsequences
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ChartBlowup
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_RELATIVE_DIFFERENTIATION
import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section
open MeasureTheory Metric Set Filter Function
open scoped ENNReal NNReal Topology MeasureTheory InnerProductSpace
namespace A056
namespace FlatProof
variable {n m : ℕ}

lemma test_eq (μ : Measure (E n)) (x : E n) (m : ℕ) {φ : E n → ℝ} (hp : Continuous φ)
    {r : ℝ} (hr : 0 < r) :
    (∫ y, φ y ∂blowUp m μ x r) = (r ^ m)⁻¹ * ∫ y, φ (η x r y) ∂μ := by
  unfold blowUp
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le, smul_eq_mul, integral_map _ hp.aestronglyMeasurable]
  exact (show Continuous (η x r) by unfold η; fun_prop).aemeasurable

def Mass (m : ℕ) (μ : Measure (E n)) (x : E n) :=
  Tendsto (fun r : ℝ => (r ^ m)⁻¹ * μ.real (ball x r)) (𝓝[>] 0) (𝓝 (ω m).toReal)

lemma mass {μ : Measure (E n)} {x : E n} (hd : hasDensity m μ x 1) : Mass m μ x := by
  have t := ((ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hd).mul_const (ω m).toReal
  rw [ENNReal.toReal_one, one_mul] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  simp only [comp_apply, densityRatio, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le, measureReal_def]
  have ho := ENNReal.toReal_pos (ω_pos m).ne' (ω_lt_top m).ne
  field_simp

/-- Recover full ball mass by dividing the chart mass by the fraction inside the chart. -/
lemma total {μ : Measure (E n)} [IsLocallyFiniteMeasure μ] {x : E n} {s : Set (E n)}
    (hs : MeasurableSet s) (hd : Mass m (μ.restrict s) x)
    (he : Tendsto (fun r => μ (ball x r \ s) / μ (ball x r)) (𝓝[>] 0) (𝓝 0)) :
    Mass m μ x := by
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
  rw [ENNReal.toReal_zero] at ht
  have ht' := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  rw [sub_zero] at ht'
  unfold Mass at *
  have t := hd.div ht' one_ne_zero
  rw [div_one] at t
  apply t.congr'
  filter_upwards [hd.eventually (lt_mem_nhds (ENNReal.toReal_pos (ω_pos m).ne' (ω_lt_top m).ne))]
    with r hr
  simp only [Pi.div_apply, measureReal_def, Measure.restrict_apply measurableSet_ball] at hr ⊢
  have h : μ.real (ball x r ∩ s) ≠ 0 := right_ne_zero_of_mul hr.ne'
  have hb : 0 < μ.real (ball x r) :=
    lt_of_lt_of_le (lt_of_le_of_ne measureReal_nonneg h.symm)
      (measureReal_mono inter_subset_left measure_ball_lt_top.ne)
  have eq := measureReal_inter_add_sdiff (μ := μ) (s := ball x r) hs measure_ball_lt_top.ne
  simp only [comp_apply, ENNReal.toReal_div]
  change _ * μ.real (ball x r ∩ s) / (1 - μ.real (ball x r \ s) / μ.real (ball x r)) = _
  have e : 1 - μ.real (ball x r \ s) / μ.real (ball x r) = μ.real (ball x r ∩ s) / μ.real (ball x r) := by
    field_simp
    linarith
  rw [e]
  field_simp
  rfl

/-- At a Lebesgue point the error is bounded by a constant times the scaled
ball mass and the mean oscillation over a ball containing the rescaled support. -/
lemma freeze {μ : Measure (E n)} [IsLocallyFiniteMeasure μ] {x : E n}
    (hd : Mass m μ x) {w : E n → ℝ} (hw : LocallyIntegrable w μ)
    (hl : Tendsto (fun s => ⨍ y in ball x s, ‖w y - w x‖ ∂μ) (𝓝[>] 0) (𝓝 0))
    {φ : E n → ℝ} (hp : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun r : ℝ => (r ^ m)⁻¹ * (∫ y, φ (η x r y) * w y ∂μ) -
      (∫ y, φ y ∂blowUp m μ x r) * w x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hp
  obtain ⟨R,hR,hsub⟩ := (isBounded_iff_forall_norm_le.mp hs.isCompact.isBounded).elim
    (fun R h => show ∃ S : ℝ, 0 < S ∧ ∀ y ∈ tsupport φ, ‖y‖ < S from
      ⟨max R 0 + 1, by positivity, fun y hy => lt_add_of_le_of_pos
        ((h y hy).trans (le_max_left _ _)) zero_lt_one⟩)
  have ht : Tendsto (fun r : ℝ => r * R) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))).mul_const R
    filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hr hR
  unfold Mass at hd
  have t := (((hd.comp ht).mul (hl.comp ht)).const_mul (R^m)).const_mul C
  simp only [mul_zero] at t
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  let g := fun y => φ (η x r y)
  let U := ball x (r * R)
  have hg : Continuous g := by unfold g η; fun_prop
  have hz : ∀ y ∉ U, g y = 0 := by
    intro y hy
    by_contra h
    have h' := hsub _ (subset_closure (show η x r y ∈ support φ from h))
    rw [η, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hr] at h'
    exact hy (mem_ball.mpr (by rwa [dist_eq_norm]))
  have hi : Integrable g (μ.restrict U) :=
    (hg.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall x (r*R))).mono_set ball_subset_closedBall
  have hj : Integrable w (μ.restrict U) :=
    (hw.integrableOn_isCompact (isCompact_closedBall x (r*R))).mono_set ball_subset_closedBall
  have hk := hj.bdd_mul hg.aestronglyMeasurable (Eventually.of_forall fun y => hC (η x r y))
  have hb : Integrable (fun y => w y - w x) (μ.restrict U) :=
    hj.sub (integrableOn_const measure_ball_lt_top.ne)
  have bound : ‖∫ y in U, g y * w y - g y * w x ∂μ‖ ≤ C * ∫ y in U, ‖w y - w x‖ ∂μ := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hb.norm.const_mul C)
    filter_upwards with y
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  rw [integral_sub hk (hi.mul_const _), integral_mul_const,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (show ∀ y ∉ U, g y * w y = 0 by intro y hy; rw [hz y hy,zero_mul])] at bound
  simp only [comp_apply]
  rw [test_eq μ x m hp hr, mul_assoc _ _ (w x), ← mul_sub, norm_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (r ^ m)⁻¹), mul_assoc ((r * R)^m)⁻¹,
    ← smul_eq_mul (μ.real _), measure_smul_setAverage _ measure_ball_lt_top.ne, mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_left bound (by positivity : 0 ≤ (r ^ m)⁻¹))
  unfold U
  exact le_of_eq (by field_simp)

lemma planeDefault (hn : m ≤ n) : Nonempty (G n m) := by
  have h : Module.finrank ℝ (E m) ≤ Module.finrank ℝ (E n) := by simpa
  obtain ⟨D,hi⟩ := finrank_le_iff_exists_linearMap.mp h
  obtain ⟨P,_⟩ := plane_exists (m := m) D.range (by rw [LinearMap.finrank_range_of_inj hi]; simp)
  exact ⟨P⟩

private abbrev Pair (m n : ℕ) := (E m →L[ℝ] E n) × (E n →L[ℝ] E m)

private def normals (m n : ℕ) : Set (Pair m n) :=
  {p | Injective p.1 ∧ ∀ y z, ⟪y - p.1 (p.2 y), p.1 z⟫_ℝ = 0}

private lemma normal_proj (p : normals m n) :
    p.val.1.comp p.val.2 = p.val.1.range.starProjection := by
  apply ContinuousLinearMap.ext
  intro y
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨p.val.2 y,rfl⟩
  · rintro _ ⟨z,rfl⟩
    exact p.property.2 y z

/-- The normal equations have a unique solution B for injective D. The Borel
graph of these pairs projects injectively to D, so D ↦ DB is measurable. -/
lemma planes (hn : m ≤ n) :
    ∃ F : (E m →L[ℝ] E n) → G n m, Measurable F ∧
      ∀ D : E m →L[ℝ] E n, Injective D → planeSubspace (F D) = D.range := by
  have hclosed : IsClosed {p : Pair m n | ∀ y z, ⟪y - p.1 (p.2 y), p.1 z⟫_ℝ = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun y => isClosed_iInter fun z =>
      isClosed_eq (by fun_prop) continuous_const
  have hm : MeasurableSet (normals m n) :=
    (ContinuousLinearMap.isOpen_injective.measurableSet.preimage measurable_fst).inter
      hclosed.measurableSet
  have := hm.standardBorel
  let π : normals m n → (E m →L[ℝ] E n) := fun p => p.val.1
  have hi : Injective π := by
    rintro ⟨⟨D,B⟩,h⟩ ⟨⟨D',B'⟩,h'⟩ (he : D = D')
    subst D'
    have eq : D.comp B = D.comp B' :=
      (normal_proj ⟨(D,B),h⟩).trans (normal_proj ⟨(D,B'),h'⟩).symm
    have : B = B' := ContinuousLinearMap.ext fun y =>
      h.1 (DFunLike.congr_fun eq y)
    subst B'
    rfl
  have emb := (show Measurable π from measurable_fst.comp measurable_subtype_coe).measurableEmbedding hi
  let G' : normals m n → G n m := fun p => ⟨p.val.1.comp p.val.2, by
    rw [normal_proj p]
    refine ⟨isStarProjection_starProjection, ?_⟩
    rw [Submodule.range_starProjection]
    rw [LinearMap.finrank_range_of_inj (show Injective p.val.1.toLinearMap from p.property.1)]
    simp⟩
  have hg : Measurable G' := by
    apply Measurable.subtype_mk
    exact (show Continuous (fun p : Pair m n => p.1.comp p.2) by fun_prop).measurable.comp
      measurable_subtype_coe
  obtain ⟨F,hF,he⟩ := emb.exists_measurable_extend hg (fun _ => planeDefault hn)
  refine ⟨F,hF,fun D hD => ?_⟩
  let e := LinearEquiv.ofInjective D.toLinearMap hD
  let B := e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp D.range.orthogonalProjectionOnto
  have hb : ∀ y, D (B y) = D.range.starProjection y := fun y =>
    congrArg Subtype.val (e.apply_symm_apply (D.range.orthogonalProjectionOnto y))
  have hp : (D,B) ∈ normals m n := by
    refine ⟨hD, fun y z => ?_⟩
    change ⟪y - D (B y), D z⟫_ℝ = 0
    rw [hb]
    exact Submodule.starProjection_inner_eq_zero _ _ ⟨z,rfl⟩
  let p : normals m n := ⟨(D,B),hp⟩
  rw [show F D = G' p from congrFun he p]
  change (p.val.1.comp p.val.2).range = _
  rw [normal_proj, Submodule.range_starProjection]

def Good (μ : Measure (E n)) (x : E n) (P : G n m) : Prop :=
  tendstoOnCompactTests (blowUp m μ x) (𝓝[>] 0)
    ((H m).restrict (planeSubspace P : Set (E n)))

lemma consequences (hm : 1 ≤ m) (hn : m ≤ n)
    {μ : Measure (E n)} [IsLocallyFiniteMeasure μ] {x : E n} {P : G n m}
    (h : Good μ x P) : hasDensity m μ x 1 ∧
    (∀ a : ℝ, 0 < a → Tendsto (fun r => (ENNReal.ofReal r ^ m)⁻¹ * μ (ball x r \ X x P a))
      (𝓝[>] 0) (𝓝 0)) ∧
    ∀ Q : G n m, (∀ a : ℝ, 0 < a → a < 1 →
      Tendsto (fun r => (ENNReal.ofReal r ^ m)⁻¹ * μ (ball x r \ X x Q a))
        (𝓝[>] 0) (𝓝 0)) → Q = P :=
  flatConsequences hm hn μ x P 1 one_pos ENNReal.one_lt_top (by rw [one_smul]; exact h)

/-- Apply the weight estimate to the chart indicator at its density points. -/
lemma transfer (hm : 1 ≤ m) (hn : m ≤ n)
    {μ : Measure (E n)} [IsLocallyFiniteMeasure μ] {s : Set (E n)}
    (hs : MeasurableSet s) (T : E n → G n m)
    (hg : ∀ᵐ x ∂μ.restrict s, Good (μ.restrict s) x (T x)) :
    ∀ᵐ x ∂μ, x ∈ s → Good μ x (T x) := by
  have hw := (show Continuous (fun _ : E n => (1 : ℝ)) from continuous_const).locallyIntegrable
    (μ := μ) |>.indicator hs
  filter_upwards [(ae_restrict_iff' hs).mp hg, ae_relative_density (μ := μ) hs.nullMeasurableSet,
    ae_tendsto_ball_average_norm_sub hw] with x hx hd hl
  intro hxs φ hp hc
  have ht := total hs (mass (consequences hm hn (hx hxs)).1) (hd hxs)
  have err := freeze ht hw hl hp hc
  rw [indicator_of_mem hxs] at err
  have t := (hx hxs φ hp hc).sub err
  rw [sub_zero] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have he : (fun y => φ (η x r y) * s.indicator (fun _ => (1 : ℝ)) y) =
      s.indicator (fun y => φ (η x r y)) := by
    ext y
    by_cases hy : y ∈ s <;> simp [hy]
  simp only [he, integral_indicator hs, mul_one, test_eq (μ.restrict s) x m hp
    (show 0 < r from hr), sub_sub_cancel]

lemma chart (hm : 1 ≤ m) (hn : m ≤ n) {S : Set (E n)} (hs : NullMeasurableSet S (H m))
    [IsLocallyFiniteMeasure ((H m).restrict S)]
    {K : Set (E m)} {f : E m → E n} {L B : ℝ≥0}
    (hk : IsCompact K) (hf : LipschitzWith L f)
    (hd : ∀ x ∈ K, DifferentiableAt ℝ f x ∧ Injective (fderiv ℝ f x))
    (hb : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ B * dist (f x) (f y)) :
    MeasurableSet (f '' K) ∧ ∃ T : E n → G n m, Measurable T ∧
      ∀ᵐ x ∂(H m).restrict S, x ∈ f '' K → Good ((H m).restrict S) x (T x) := by
  have ht := (hk.image hf.continuous).measurableSet
  have := hk.measurableSet.standardBorel
  have emb : MeasurableEmbedding (fun a : K => f a) := by
    apply (hf.continuous.measurable.comp measurable_subtype_coe).measurableEmbedding
    intro a b h
    apply Subtype.ext
    apply dist_eq_zero.mp
    apply le_antisymm _ dist_nonneg
    simpa only [show f a = f b from h,dist_self,mul_zero] using hb a a.property b b.property
  obtain ⟨F,hF,hp⟩ := planes hn
  obtain ⟨T,hT,he⟩ := emb.exists_measurable_extend
    (hF.comp ((measurable_fderiv ℝ f).comp measurable_subtype_coe)) (fun _ => planeDefault hn)
  refine ⟨ht,T,hT,transfer hm hn ht T ?_⟩
  let A := K ∩ f ⁻¹' S
  have ha : A ⊆ K := inter_subset_left
  have eq : f '' A = f '' K ∩ S := image_inter_preimage _ _ _
  rw [Measure.restrict_restrict ht, ← eq]
  have : IsLocallyFiniteMeasure ((H m).restrict (f '' A)) := by
    rw [eq, ← Measure.restrict_restrict ht]
    infer_instance
  have hnul : NullMeasurableSet (f '' A) (H m) := by
    rw [eq]
    exact ht.nullMeasurableSet.inter hs
  filter_upwards [(chartBlowup hm hn hk hf hd hb ha hnul
    (show Continuous (fun _ : E n => (1 : ℝ)) from continuous_const).locallyIntegrable).2] with x hx
  obtain ⟨a,ha',rfl,ht'⟩ := hx
  intro φ hφ hc
  have e : T (f a) = F (fderiv ℝ f a) := congrFun he ⟨a,ha ha'⟩
  rw [e,hp _ (hd a (ha ha')).2]
  have t := ht' φ hφ hc
  simp only [mul_one,one_mul] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (test_eq _ _ m hφ hr).symm

/-- Remove a common null set before gluing the chart fields by uniqueness. -/
lemma field (hm : 1 ≤ m) (hn : m ≤ n) {S : Set (E n)} (hs : NullMeasurableSet S (H m))
    (hr : CountablyRectifiable m S) [IsLocallyFiniteMeasure ((H m).restrict S)] :
    ∃ T : E n → G n m, Measurable T ∧ ∀ᵐ x ∂(H m).restrict S, Good ((H m).restrict S) x (T x) := by
  classical
  let μ := (H m).restrict S
  obtain ⟨C,hC,hcov,hh⟩ := RectifiableStructure.parametrizations hm hn hr 1 one_pos
  have cov : ∀ᵐ x ∂μ, x ∈ ⋃₀ C := by
    rw [ae_iff, show μ = (H m).restrict S from rfl, Measure.restrict_apply₀' hs]
    refine measure_mono_null ?_ hcov
    exact fun _ hx => ⟨hx.2,hx.1⟩
  by_cases hne : Nonempty C
  · have : Countable C := hC.to_subtype
    have localField : ∀ i : C, MeasurableSet i.val ∧ ∃ T : E n → G n m, Measurable T ∧
        ∀ᵐ x ∂μ, x ∈ i.val → Good μ x (T x) := by
      intro i
      obtain ⟨K,f,L,B,hk,hf,he,hd,hb,_⟩ := hh _ i.property
      rw [he]
      exact chart hm hn hs hk hf hd hb
    choose g hg hg' using fun i => (localField i).2
    have hall := ae_all_iff.mpr hg'
    obtain ⟨N,hN,hNm,hNz⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
    let t : C → Set (E n) := fun i => i.val \ N
    have good (i : C) (x : E n) (h : x ∈ t i) : Good μ x (g i x) := by
      by_contra h'
      exact h.2 (hN (fun H => h' (H i h.1)))
    have pair : Pairwise fun i j => EqOn (g i) (g j) (t i ∩ t j) := by
      intro i j _ x hx
      exact (consequences hm hn (good j x hx.2)).2.2 _
        (fun a ha _ => (consequences hm hn (good i x hx.1)).2.1 a ha)
    obtain ⟨T,hT,he⟩ := exists_measurable_piecewise t
      (fun i => (localField i).1.diff hNm) g hg pair
    refine ⟨T,hT,?_⟩
    filter_upwards [cov, show ∀ᵐ x ∂μ, x ∉ N by simpa [ae_iff] using hNz] with x hx hx'
    obtain ⟨U,hU,hxU⟩ := hx
    let i : C := ⟨U,hU⟩
    have hi : x ∈ t i := ⟨hxU,hx'⟩
    rw [he i hi]
    exact good i x hi
  · obtain ⟨P⟩ := planeDefault hn
    refine ⟨fun _ => P,measurable_const,?_⟩
    filter_upwards [cov] with x hx
    obtain ⟨U,hU,_⟩ := hx
    exact (hne ⟨⟨U,hU⟩⟩).elim

lemma weighted {μ : Measure (E n)} [IsLocallyFiniteMeasure μ] {T : E n → G n m}
    (hm : 1 ≤ m) (hn : m ≤ n) (hg : ∀ᵐ x ∂μ, Good μ x (T x))
    (w : E n → ℝ) (hw : ∀ᵐ x ∂μ, 0 ≤ w x) (hi : LocallyIntegrable w μ) :
    ∀ᵐ x ∂μ, tendstoOnCompactTests
      (blowUp m (μ.withDensity (fun y => ENNReal.ofReal (w y))) x)
      (𝓝[>] 0) (ENNReal.ofReal (w x) • (H m).restrict (planeSubspace (T x) : Set (E n))) := by
  filter_upwards [hg,hw,ae_tendsto_ball_average_norm_sub hi] with x hx hwx hl
  intro φ hp hc
  have t := (freeze (mass (consequences hm hn hx).1) hi hl hp hc).add
    ((hx φ hp hc).mul_const (w x))
  rw [integral_smul_measure, ENNReal.toReal_ofReal hwx, smul_eq_mul, mul_comm (w x)]
  rw [zero_add] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [sub_add_cancel]
  rw [test_eq _ x m hp hr, integral_withDensity_eq_integral_toReal_smul₀
    hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  apply integral_congr_ae
  filter_upwards [hw] with y hy
  rw [ENNReal.toReal_ofReal hy, smul_eq_mul,mul_comm]

end FlatProof
open FlatProof

theorem flatBlowup : FlatBlowupSpec.flatBlowup := by
  intro m n hm hn S hs hr hfin
  obtain ⟨T,hT,hg⟩ := FlatProof.field hm hn hs hr
  refine ⟨T,hT,?_,weighted hm hn hg⟩
  filter_upwards [hg] with x hx
  obtain ⟨hd,hc,hu⟩ := consequences hm hn hx
  have hd' : hasSetDensity m S x 1 := by
    apply hd.congr'
    filter_upwards with r
    rw [densityRatio,setDensityRatio,Measure.restrict_apply measurableSet_ball,inter_comm]
  have hz : H m ({x} : Set (E n)) = 0 := by
    have := Measure.nullSingletonClass_hausdorff (E n) (show 0 < (m : ℝ) by exact_mod_cast hm)
    rw [H,Measure.smul_apply,measure_singleton,smul_zero]
  have eq (P : G n m) (a r : ℝ) :
      (H m).restrict S (ball x r \ X x P a) = H m ((S ∩ ball x r) \ X x P a) := by
    rw [Measure.restrict_apply₀' hs]
    congr 1
    ext y
    simp only [Set.mem_sdiff, mem_inter_iff]
    tauto
  have ev (P : G n m) (a r : ℝ) :
      H m ((S ∩ ball x r) \ (X x P a ∪ {x})) = H m ((S ∩ ball x r) \ X x P a) := by
    rw [show (S ∩ ball x r) \ (X x P a ∪ {x}) =
        ((S ∩ ball x r) \ X x P a) \ {x} by
          ext y
          simp only [Set.mem_sdiff,Set.mem_union]
          tauto,measure_sdiff_null hz]
  refine ⟨hx,hd',?_,⟨?_,?_⟩,?_⟩
  · intro a ha
    simpa only [eq] using hc a ha
  · unfold hasSetDensity at hd'
    rw [setUpperDensity,hd'.limsup_eq]
    exact one_pos
  · intro a ha
    simpa only [eq,ev] using hc a ha
  · intro Q hQ
    apply hu Q
    intro a ha _
    simpa only [eq,ev] using hQ.2 a ha

end A056
