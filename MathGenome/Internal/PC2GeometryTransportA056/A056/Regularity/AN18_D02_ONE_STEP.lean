import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_ONE_STEP
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AffineHeightDecay
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D02_TILT
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AffineHeightDecay
noncomputable section
open MeasureTheory Filter Metric Set Topology
open scoped ENNReal InnerProductSpace
namespace A056
open private cutoff absorption integrated integrableDiv variationBound young from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D02_TILT
namespace Varifold
private abbrev disk (N : ℕ) := ball (0 : E N) 1
variable {N m : ℕ} {P : G N m} {V : Varifold (disk N) m}
  {F : ↥(disk N) → E N} {a : ℝ}

private lemma enlarge (h : V.UnitScale P F a) {b : ℝ} (hab : a ≤ b) :
    V.UnitScale P F b := by
  obtain ⟨hm,hn,ha,hi,hs,hf,hw,hc,ht⟩ := h
  have he := ENNReal.ofReal_le_ofReal hab
  exact ⟨hm,hn,ha.trans hab,hi,hs,hf,hw.trans (add_le_add le_rfl he),hc.trans he,ht.trans he⟩

private lemma heightIntegral (h : V.UnitScale P F a) (ha : a ≤ 1)
    (Q : G N m) (q : E N) (η d : ℝ) :
    let g := fun x : E N => ‖perpProj Q (x-q)‖ ^ 2
    let s := ball q (4*η)
    let B := fun x : ↥(disk N) => η⁻¹ ^ 2 * s.indicator g x.val + d^2
    (∫⁻ x, ENNReal.ofReal (B x) ∂V.weight) ≤
      ENNReal.ofReal (η⁻¹ ^ 2 * (∫ x in s, g x ∂V.ambientWeight) + d^2 * ((ω m).toReal + 1)) := by
  intro g s B
  have hw : V.weight univ ≤ ω m + ENNReal.ofReal 1 := by
    have hh := (enlarge h ha).2.2.2.2.2.2.1
    rw [ballMass, ambientWeight, Measure.map_apply measurable_subtype_coe measurableSet_ball,
      show (Subtype.val : ↥(disk N) → E N) ⁻¹' ball 0 1 = univ from eq_univ_of_forall fun x => x.property] at hh
    exact hh
  have ho : ω m ≠ ∞ := measure_ball_lt_top.ne
  have : IsFiniteMeasure V.weight :=
    ⟨hw.trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr ho, ENNReal.ofReal_lt_top⟩)⟩
  have : IsFiniteMeasure V.ambientWeight := by unfold ambientWeight; infer_instance
  have hg : Continuous g := by unfold g; fun_prop
  have hi : IntegrableOn g s V.ambientWeight :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall q (4*η))).mono_set ball_subset_closedBall
  have hn : ∀ x, 0 ≤ s.indicator g x := indicator_nonneg (fun x _ => sq_nonneg _)
  have hm := hg.measurable.indicator (show MeasurableSet s from measurableSet_ball)
  have he : (∫⁻ x, ENNReal.ofReal (s.indicator g x.val) ∂V.weight) =
      ENNReal.ofReal (∫ x in s, g x ∂V.ambientWeight) := by
    rw [← integral_indicator (show MeasurableSet s from measurableSet_ball),
      ofReal_integral_eq_lintegral_ofReal ((integrable_indicator_iff measurableSet_ball).mpr hi)
        (Eventually.of_forall hn), ambientWeight, lintegral_map hm.ennreal_ofReal measurable_subtype_coe]
  have hp : 0 ≤ ∫ x in s, g x ∂V.ambientWeight := integral_nonneg fun _ => sq_nonneg _
  unfold B
  simp_rw [ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (hn _)) (sq_nonneg _),
    ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    he, lintegral_const, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal ho]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hw bot_le)


set_option maxHeartbeats 1200000 in
private lemma localTilt (N : ℕ) : ∃ A : ℝ, 0 < A ∧
    ∀ {m : ℕ} {P : G N m} {V : Varifold (disk N) m} {F : ↥(disk N) → E N}
    {a : ℝ}, V.UnitScale P F a → a ≤ 1 →
    ∀ (Q : G N m) (q : E N) (η d : ℝ), 0 < η → η < 1/4 → ‖q‖ ≤ η →
    (∀ᵐ x ∂V.weight, ‖F x‖ ≤ d) →
    V.tilt Q 0 η ≤ ENNReal.ofReal (A * (η⁻¹ ^ 2 *
      (∫ x in ball q (4*η), ‖perpProj Q (x-q)‖ ^ 2 ∂V.ambientWeight) +
      d^2 * ((ω m).toReal + 1))) / ENNReal.ofReal η ^ m := by
  obtain ⟨K,hK,cut⟩ := cutoff N
  refine ⟨4 + 16*K^2, by positivity, ?_⟩
  intro m P V F a h ha Q q η d hη hsmall hq hd
  obtain ⟨u,hu,hc,hs,h01,hone,hdu⟩ := cut 0 (2*η) (by positivity)
  rw [show 2*η/2 = η by ring] at hone
  let Z := fun y => perpProj Q (y-q)
  have hz : ContDiff ℝ 1 Z := (perpProj Q).contDiff.comp (contDiff_id.sub contDiff_const)
  let X : VariationTest (disk N) := ⟨(u*u) • Z, (hu.mul hu).smul hz,
    hc.mul_right.smul_right, (tsupport_smul_subset_left _ _).trans
      ((tsupport_mul_subset_left (f := u) (g := u)).trans
        (hs.trans (ball_subset_ball (by linarith))))⟩
  have : IsLocallyFiniteMeasure V.weight := by
    obtain ⟨M,θ,T,ht,_⟩ := h.2.2.2.1
    rw [ht.weight_eq]
    exact ht.1.2.2.2.2.2.2.2
  let s := ball q (4*η)
  let g := fun x => ‖Z x‖ ^ 2
  let B := fun x : ↥(disk N) => η⁻¹ ^ 2 * s.indicator g x.val + d^2
  have hn : ∀ x, 0 ≤ s.indicator g x := indicator_nonneg (fun x _ => sq_nonneg _)
  have hb0 (x) : 0 ≤ B x := add_nonneg (mul_nonneg (sq_nonneg _) (hn _)) (sq_nonneg _)
  have hg : Continuous g := hz.continuous.norm.pow 2
  have hb : Measurable B := (measurable_const.mul
    ((hg.measurable.indicator measurableSet_ball).comp measurable_subtype_coe)).add measurable_const
  have outside (x : E N) (hx : x ∉ s) : x ∉ tsupport u := by
    intro ht
    apply hx
    apply mem_ball.mpr
    have h0 := mem_ball.mp (hs ht)
    have h1 : dist 0 q ≤ η := by simpa using hq
    linarith [dist_triangle x 0 q]
  have hv : ENNReal.ofReal (V.firstVariation X) ≤ ∫⁻ x, ENNReal.ofReal (B x) ∂V.weight := by
    apply (variationBound V F h.2.2.2.2.2.1.1 X).trans
    apply lintegral_mono_ae
    filter_upwards [hd] with x hx
    apply ENNReal.ofReal_le_ofReal
    change ‖F x‖ * ‖(u x.val * u x.val) • Z x.val‖ ≤ _
    by_cases hy : x.val ∈ s
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg _)]
      obtain ⟨h0,h1⟩ := h01 x.val
      have h2 : u x.val * u x.val * ‖Z x.val‖ ≤ ‖Z x.val‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (by nlinarith)
      apply (mul_le_mul hx h2 (by positivity) ((norm_nonneg _).trans hx)).trans
      apply (young η _ _ hη).trans
      unfold B
      rw [indicator_of_mem hy]
      exact add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith))
    · rw [image_eq_zero_of_notMem_tsupport (outside _ hy), zero_mul, zero_smul, norm_zero, mul_zero]
      exact hb0 _
  let L := fun z : GrassmannBundle (disk N) m => u z.1.val ^ 2 * projectionGapSq z.2 Q
  have hl (z) : 0 ≤ L z := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have he : (∫⁻ z, ENNReal.ofReal ((B ∘ Prod.fst) z) ∂V.val) =
      ∫⁻ x, ENNReal.ofReal (B x) ∂V.weight :=
    (lintegral_map hb.ennreal_ofReal measurable_fst).symm
  rw [tilt, ENNReal.ofReal_mul (by positivity : 0 ≤ 4 + 16*K^2)]
  apply ENNReal.div_le_div_right
  apply le_trans _ (mul_le_mul_of_nonneg_left (heightIntegral h ha Q q η d) bot_le)
  rw [← he]
  apply le_trans (b := ∫⁻ z, ENNReal.ofReal (L z) ∂V.val)
  · have hm : MeasurableSet {z : GrassmannBundle (disk N) m | z.1.val ∈ ball 0 η} :=
      (measurable_subtype_coe.comp measurable_fst) measurableSet_ball
    rw [← lintegral_indicator hm]
    apply lintegral_mono
    intro z
    by_cases h' : z ∈ {w : GrassmannBundle (disk N) m | w.1.val ∈ ball 0 η}
    · rw [indicator_of_mem h']; simp [L, hone _ h']
    · rw [indicator_of_notMem h']; exact bot_le
  apply integrated (by positivity) (integrableDiv V X)
    (hb.comp measurable_fst).aestronglyMeasurable (fun z => hb0 _) hl
  · intro z
    by_cases hy : z.1.val ∈ s
    · have hu' : ‖fderiv ℝ u z.1.val‖ ≤ K * η⁻¹ :=
        (hdu _).trans (mul_le_mul_of_nonneg_left (inv_anti₀ hη
          (by linarith : η ≤ 2*η)) hK)
      apply (absorption z.2 Q q z.1.val u hu (h01 _).1 hη hK hu').trans
      unfold Function.comp B
      rw [indicator_of_mem hy]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (sq_nonneg d)) (by positivity))
    · have ht : z.1.val ∉ tsupport X.val := fun hz' =>
        outside _ hy ((tsupport_smul_subset_left (u*u) Z).trans
          (tsupport_mul_subset_left (f := u) (g := u)) hz')
      have he' := fderiv_of_notMem_tsupport ℝ ht
      simp only [L, image_eq_zero_of_notMem_tsupport (outside _ hy), ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, tangentialDiv, he']
      simpa using mul_nonneg (show 0 ≤ 16 * K^2 by positivity) (hb0 z.1)
  · rw [he]
    exact hv

private lemma chooseSmall {f : ℝ → ℝ} (hf : Continuous f) {b R : ℝ}
    (hb : f 0 < b) (hR : 0 < R) : ∃ x : ℝ, 0 < x ∧ x < R ∧ f x < b := by
  have he : ∀ᶠ x in 𝓝[>] (0:ℝ), f x < b :=
    (hf.continuousWithinAt.tendsto).eventually (gt_mem_nhds hb)
  exact (eventually_mem_nhdsWithin.and ((eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hR)).and he)).exists

private lemma parameters (m : ℕ) (A C W : ℝ) (hA : 0 < A) (hC : 0 < C) (hW : 0 ≤ W) :
    ∃ η x : ℝ, 0 < η ∧ η < ((1/128)/4)/32 ∧ 0 < x ∧ x < (1/128)/8 ∧
      ∀ d : ℝ, 0 ≤ d → d ≤ x →
      C * (x + Real.sqrt (x*d)) ≤ η ∧
      A * (η⁻¹ ^ 2 * (C * d * (x + η^(m+4) + x^2 + x*d + η^2*d)) + d^2 * W)
        ≤ d/2 * η^m := by
  obtain ⟨η,hη,hsmall,hη'⟩ := chooseSmall (f := fun r => A*C*r^2)
    (by fun_prop) (b := 1/2) (by norm_num) (R := ((1/128)/4)/32) (by norm_num)
  let f := fun x : ℝ => A * (η⁻¹ ^ 2 * (C * (x + η^(m+4) + x^2 + x*x + η^2*x)) + x * W)
  have h0 : f 0 < 1/2 * η^m := by
    calc
      f 0 = A*C*η^2 * η^m := by unfold f; rw [pow_add]; field_simp; ring
      _ < _ := mul_lt_mul_of_pos_right hη' (by positivity)
  obtain ⟨x,hx,hx',hx''⟩ := chooseSmall (f := f) (by unfold f; fun_prop) h0
    (R := min ((1/128)/8) (η/(2*C))) (by positivity)
  obtain ⟨hx1,hx2⟩ := lt_min_iff.mp hx'
  refine ⟨η,x,hη,hsmall,hx,hx1,?_⟩
  intro d hd hdx
  constructor
  · have hs : Real.sqrt (x*d) ≤ x := by
      simpa [Real.sqrt_mul_self hx.le] using Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdx hx.le)
    linarith [mul_le_mul_of_nonneg_left hs hC.le, (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hx2]
  calc
    _ ≤ A * (η⁻¹ ^ 2 * (C * d * (x + η^(m+4) + x^2 + x*x + η^2*x)) + d*x * W) := by
      rw [sq d]
      gcongr
    _ = f x * d := by unfold f; ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hx''.le hd]

private lemma zeroTilt (ht : V.tilt P 0 1 = 0) (η : ℝ) (hη : η < 1/4) :
    V.tilt P 0 η ≤ V.tilt P 0 1 / 2 := by
  rw [ht, ENNReal.zero_div]
  simp only [tilt, ENNReal.ofReal_one, one_pow, div_one] at ht
  unfold tilt
  apply (ENNReal.div_le_div_right (lintegral_mono_set (μ := V.val)
    (show {z : GrassmannBundle (disk N) m | z.1.val ∈ ball 0 η} ⊆
      {z | z.1.val ∈ ball 0 1} from fun _ hz => ball_subset_ball (by linarith : η ≤ 1) hz)
      (f := fun z => ENNReal.ofReal (projectionGapSq z.2 P))) _).trans
  rw [ht, ENNReal.zero_div]

set_option maxHeartbeats 1200000 in
theorem oneStep_conditional (decay : AffineHeightDecaySpec.affineHeightDecay) :
    OneStepSpec.oneStep := by
  intro N m hm hn
  obtain ⟨A,hA,tiltBound⟩ := localTilt N
  obtain ⟨t,C,_,hC,approx⟩ := decay (N := N) hm (1/2) (by norm_num) (by norm_num)
  obtain ⟨η,x,hη,hs,hx,hx',estimate⟩ :=
    parameters m A C ((ω m).toReal + 1) hA hC (by positivity)
  have hsmall : η < 1/4 := by linarith
  obtain ⟨e,he,applyApprox⟩ := approx x x hx hx' hx
  refine ⟨η,min e x,hη,hsmall,lt_min he hx,?_⟩
  intro P V F h hc
  rcases eq_or_lt_of_le (bot_le : (0:ℝ≥0∞) ≤ V.tilt P 0 1) with hz | ht
  · exact ⟨P,zeroTilt hz.symm η hsmall⟩
  have htx := (enlarge h (min_le_right e x)).2.2.2.2.2.2.2.2
  have hfin := (htx.trans_lt ENNReal.ofReal_lt_top).ne
  let d := (V.tilt P 0 1).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  have heq : ENNReal.ofReal d = V.tilt P 0 1 := ENNReal.ofReal_toReal hfin
  have hdx : d ≤ x := (ENNReal.ofReal_le_ofReal_iff hx.le).mp (heq.le.trans htx)
  have hf : ∀ᵐ z ∂V.weight, ‖F z‖ ≤ d := by
    rw [curvatureBound,eLpNorm_exponent_top h.2.2.2.2.2.1.1.1.aestronglyMeasurable] at hc
    filter_upwards [ae_le_eLpNormEssSup (f := F) (μ := V.weight)] with z hz
    exact (ENNReal.ofReal_le_ofReal_iff hd).mp (by rw [ofReal_norm,heq]; exact hz.trans hc)
  obtain ⟨f,_,_,_,_,harm⟩ := applyApprox P V F (enlarge h (min_le_left e x)) hc ht
  have hp : Module.finrank ℝ (planeSubspace P) = m := P.property.2
  have hp' : Module.finrank ℝ ↥(planeSubspace P)ᗮ = N-m := by
    have hsum := (planeSubspace P).finrank_add_finrank_orthogonal
    rw [hp, finrank_euclideanSpace_fin] at hsum
    omega
  let I : E m ≃ₗᵢ[ℝ] planeSubspace P :=
    ((stdOrthonormalBasis ℝ (planeSubspace P)).reindex (finCongr hp)).repr.symm
  let J : ↥(planeSubspace P)ᗮ ≃ₗᵢ[ℝ] E (N-m) :=
    ((stdOrthonormalBasis ℝ ↥(planeSubspace P)ᗮ).reindex (finCongr hp')).repr
  obtain ⟨u,_,_,_,_,_,hq,_,Q,_,height⟩ := harm I J
  let q : E N := (J.symm (u 0)).val
  have hq' : ‖q‖ ≤ η := hq.trans (estimate d hd hdx).1
  have hi := height η hη hs hq'
  refine ⟨Q, (tiltBound h (by linarith [min_le_right e x]) Q q η d hη hsmall hq' hf).trans ?_⟩
  rw [← ENNReal.ofReal_pow hη.le]
  apply (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top).mpr
  apply le_trans _ (ENNReal.ofReal_le_ofReal (estimate d hd hdx).2 |>.trans_eq ?_)
  · apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hi (sq_nonneg _)) le_rfl) hA.le
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by norm_num), heq]
    norm_num

end Varifold
end A056

theorem _root_.«A056».«Varifold».«oneStep» : _root_.«A056».«Varifold».«OneStepSpec».«oneStep» :=
  @_root_.«A056».«Varifold».«oneStep_conditional» (@_root_.«A056».«Varifold».«affineHeightDecay»)
