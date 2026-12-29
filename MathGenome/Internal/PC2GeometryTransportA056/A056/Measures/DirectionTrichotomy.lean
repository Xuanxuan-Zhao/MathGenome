import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C03_OUTER_DENSITY_DICHOTOMY
import Mathlib.Analysis.Normed.Module.Normalize
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.DirectionTrichotomy
import Mathlib.Tactic.Linarith
open MeasureTheory Metric Filter Set
open scoped ENNReal Topology RealInnerProductSpace InnerProductSpace
noncomputable section
namespace A056
namespace Direction

open NormedSpace

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

private lemma compareChord {u e : U} (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    {s : ℝ} (hs : 0 < s) :
    ((dist u e < s ∨ dist (-u) e < s) → ‖u - ⟪e,u⟫_ℝ • e‖ < s) ∧
    (‖u - ⟪e,u⟫_ℝ • e‖ < s →
      dist u e < 2*s ∨ dist (-u) e < 2*s) := by
  have hp : dist u e ^ 2 = 2 - 2 * ⟪e,u⟫_ℝ := by
    rw [dist_eq_norm, norm_sub_sq_real, hu, he, real_inner_comm u e]; ring
  have hn : dist (-u) e ^ 2 = 2 + 2 * ⟪e,u⟫_ℝ := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_neg, hu, he, inner_neg_left,
      real_inner_comm u e]; ring
  have hr : ‖u - ⟪e,u⟫_ℝ • e‖ ^ 2 = 1 - ⟪e,u⟫_ℝ ^ 2 := by
    rw [norm_sub_sq_real, hu, real_inner_smul_right, real_inner_comm u e,
      norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]; ring
  constructor
  · rintro (h|h)
    · nlinarith [sq_nonneg (1 - ⟪e,u⟫_ℝ), dist_nonneg (x := u) (y := e)]
    · nlinarith [sq_nonneg (1 + ⟪e,u⟫_ℝ), dist_nonneg (x := -u) (y := e)]
  · intro h
    have h' := pow_lt_pow_left₀ h (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
    have ha : 0 ≤ 1 - ⟪e,u⟫_ℝ := by nlinarith [sq_nonneg (dist u e)]
    have hb : 0 ≤ 1 + ⟪e,u⟫_ℝ := by nlinarith [sq_nonneg (dist (-u) e)]
    rcases le_total 0 ⟪e,u⟫_ℝ with ht|ht
    · left; nlinarith [mul_nonneg ht ha]
    · right; nlinarith [mul_nonneg (neg_nonneg.mpr ht) hb]

private lemma scale {y e : U} (hy : y ≠ 0) (s : ℝ) :
    ‖normalize y - ⟪e, normalize y⟫_ℝ • e‖ < s ↔ ‖y - ⟪e,y⟫_ℝ • e‖ < s * ‖y‖ := by
  rw [← mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hy), ← Real.norm_of_nonneg (norm_nonneg y),
    ← norm_smul, Real.norm_of_nonneg (norm_nonneg y), smul_sub, norm_smul_normalize,
    smul_smul, ← real_inner_smul_right, norm_smul_normalize, mul_comm ‖y‖]

variable {n m : ℕ}

private def signed (B : Set (E n)) (b : E n → E (m+1))
    (D : Set (sphere (0 : E (m+1)) 1)) : Set (E n) :=
  {z ∈ B | b z ∈ Subtype.val '' D ∨ -b z ∈ Subtype.val '' D}

private def mass (B : Set (E n)) (b : E n → E (m+1)) :
    OuterMeasure (sphere (0 : E (m+1)) 1) where
  measureOf D := H m (signed B b D)
  empty := by simp [signed]
  mono := by
    intro D D' h
    exact measure_mono fun z hz => ⟨hz.1, hz.2.imp (fun a => image_mono h a) (fun a => image_mono h a)⟩
  iUnion_nat := by
    intro D _
    refine le_trans (measure_mono ?_) (measure_iUnion_le (fun i => signed B b (D i)))
    intro z hz
    simp only [signed, mem_ofPred_eq, image_iUnion, mem_iUnion] at hz ⊢
    rcases hz with ⟨hz, ⟨i,hi⟩|⟨i,hi⟩⟩
    · exact ⟨i,hz,.inl hi⟩
    · exact ⟨i,hz,.inr hi⟩

private def tau (B : ℝ → Set (E n)) (δ : ℝ) (b : E n → E (m+1)) :=
  ⨆ r ∈ Ioo 0 δ, (ENNReal.ofReal r ^ m)⁻¹ • mass (B r) b

private lemma tau_ratio (B : ℝ → Set (E n)) (δ : ℝ) (b : E n → E (m+1))
    (D : Set (sphere (0 : E (m+1)) 1)) (s : ℝ) :
    tau B δ b D / ENNReal.ofReal s ^ m =
      ⨆ r ∈ Ioo 0 δ, H m (signed (B r) b D) /
        (ENNReal.ofReal r * ENNReal.ofReal s) ^ m := by
  simp only [tau, OuterMeasure.iSup_apply, ENNReal.iSup_mul, smul_apply,
    smul_eq_mul, mul_pow, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))]
  refine iSup_congr fun r => iSup_congr fun _ => ?_
  change _ * H m _ * _ = _
  rw [mul_comm _ (H m _), mul_assoc]

private lemma transfer (m : ℕ) (f g : ℝ → ℝ≥0∞)
    (h : limsup (fun t => f t / ENNReal.ofReal t ^ m) (𝓝[>] 0) ∈ ({0,∞} : Set ℝ≥0∞))
    (hl : ∀ s : ℝ, 0 < s → f s / ENNReal.ofReal s ^ m ≤ g s)
    (hu : ∀ s : ℝ, 0 < s → g s ≤ f (2*s) / ENNReal.ofReal s ^ m) :
    limsup g (𝓝[>] 0) ∈ ({0,∞} : Set ℝ≥0∞) := by
  rcases h with h|h
  · left
    have ht : Tendsto (fun t => f t / ENNReal.ofReal t ^ m) (𝓝[>] 0) (𝓝 0) :=
      tendsto_of_le_liminf_of_limsup_le bot_le (le_of_eq h)
    have hd : Tendsto (fun s : ℝ => 2*s) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
          (continuous_const.mul continuous_id |>.tendsto (0 : ℝ)) : Tendsto
          (fun s : ℝ => 2*s) (𝓝[>] 0) (𝓝 (2*0)))
      · exact eventually_mem_nhdsWithin.mono fun s hs => mul_pos (by norm_num : (0:ℝ) < 2) hs
    let c := ENNReal.ofReal 2 ^ m
    have hc : c ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hc0 : c ≠ 0 := by unfold c; positivity
    have ht' := ENNReal.Tendsto.const_mul (a := c) (ht.comp hd) (.inr hc)
    rw [mul_zero] at ht'
    refine le_antisymm ((limsup_le_limsup ?_).trans ht'.limsup_eq.le) bot_le
    filter_upwards [self_mem_nhdsWithin] with s hs
    change g s ≤ c * (f (2*s) / ENNReal.ofReal (2*s) ^ m)
    rw [ENNReal.ofReal_mul (by norm_num), mul_pow, div_eq_mul_inv,
      ENNReal.mul_inv (.inl hc0) (.inl hc), mul_left_comm, ← mul_assoc c,
      ENNReal.mul_inv_cancel hc0 hc, one_mul]
    exact hu s hs
  · right
    exact top_unique ((show ∞ ≤ _ from le_of_eq (Eq.symm h)).trans
      (limsup_le_limsup (eventually_mem_nhdsWithin.mono fun s hs => hl s hs)))

private lemma measurableImage {B : Set (E n)} (hB : IsLocallyClosed B)
    {b : E n → E (m+1)} (hb : ContinuousOn b B) : MeasurableSet (b '' B) := by
  let := hB.locallyCompactSpace
  have h : IsSigmaCompact B := isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  obtain ⟨K,hK,he⟩ := h.image_of_continuousOn hb
  rw [← he]
  exact MeasurableSet.iUnion fun i => (hK i).isClosed.measurableSet

private lemma applySphere [MeasurableSpace U] [BorelSpace U]
    (T : U ≃ₗᵢ[ℝ] E (m+1)) (τ : OuterMeasure (sphere (0 : E (m+1)) 1))
    (C : Set (E (m+1))) (hC : MeasurableSet C)
    (hn : τ (Subtype.val ⁻¹' (sphere 0 1 \ C)) = 0) :
    let σ : Measure (sphere (0 : U) 1) := H m
    ∀ᵐ e ∂((σ univ)⁻¹ • σ), T e.val ∉ C →
      limsup (fun t : ℝ => τ (Subtype.val ⁻¹' ball (T e.val) t) / ENNReal.ofReal t ^ m)
        (𝓝[>] 0) ∈ ({0,∞} : Set ℝ≥0∞) := by
  intro σ
  have h := outerDensityDichotomy m τ _ sdiff_subset
    (MeasurableSet.diff isClosed_sphere.measurableSet hC).nullMeasurableSet hn
  rw [ae_iff, Measure.restrict_apply' isClosed_sphere.measurableSet] at h
  rw [ae_iff, Measure.smul_apply, smul_eq_mul]
  apply mul_eq_zero_of_right
  let f := fun e : sphere (0 : U) 1 => T e.val
  have hi : Isometry f := fun a b => T.isometry a.val b.val
  unfold σ H
  rw [Measure.smul_apply, ← hi.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m)),
    ← Measure.smul_apply]
  refine measure_mono_null ?_ h
  rintro _ ⟨e,he,rfl⟩
  have hs : f e ∈ sphere 0 1 := by simp [f]
  exact ⟨fun hp => he fun hc => hp ⟨hs,hc⟩, hs⟩

private lemma cap (T : U ≃ₗᵢ[ℝ] E (m+1)) {v : U} (hv : ‖v‖ = 1)
    (e : U) (s : ℝ) :
    T v ∈ Subtype.val '' ((Subtype.val : sphere (0 : E (m+1)) 1 → E (m+1)) ⁻¹'
      ball (T e) s) ↔ dist v e < s := by
  rw [image_preimage_eq_inter_range, Subtype.range_coe, mem_inter_iff, mem_ball,
    T.isometry.dist_eq, and_iff_left (by simp [hv])]

private lemma offSupport (B : ℝ → Set (E n)) (δ : ℝ) (b : E n → E (m+1))
    (hB : ∀ r ∈ Ioo 0 δ, B r ⊆ B δ) :
    tau B δ b (Subtype.val ⁻¹' (sphere 0 1 \
      (b '' B δ ∪ (fun z => -b z) '' B δ))) = 0 := by
  simp only [tau, OuterMeasure.iSup_apply, ENNReal.iSup_eq_zero, smul_apply, smul_eq_mul]
  intro r hr
  apply mul_eq_zero_of_right
  change H m (signed (B r) b _) = 0
  apply measure_mono_null _ (measure_empty (μ := H m))
  rintro z ⟨hz, ⟨v,hv,he⟩|⟨v,hv,he⟩⟩
  · exact (hv.2 (.inl ⟨z,hB r hr hz,he.symm⟩)).elim
  · exact (hv.2 (.inr ⟨z,hB r hr hz,he.symm⟩)).elim

end Direction
open Direction NormedSpace

theorem directionTrichotomy : DirectionTrichotomySpec.directionTrichotomy := by
  intro n m _hm _hmn A hA _hfin x δ _hδ W hd σ y
  let T : ↥Wᗮ ≃ₗᵢ[ℝ] E (m+1) :=
    ((stdOrthonormalBasis ℝ ↥Wᗮ).reindex (finCongr hd)).repr
  let B := fun r => (A ∩ ball x r) ∩ {z | y z ≠ 0}
  let b := fun z => T (normalize (y z))
  have hy : Continuous y := Wᗮ.orthogonalProjectionOnto.continuous.comp
    (continuous_id.sub continuous_const)
  have hB : IsLocallyClosed (B δ) :=
    (hA.isClosed.isLocallyClosed.inter isOpen_ball.isLocallyClosed).inter
      (isOpen_ne_fun hy continuous_const).isLocallyClosed
  have hb : ContinuousOn b (B δ) :=
    T.continuous.comp_continuousOn ((hy.norm.continuousOn.inv₀
      fun z hz => norm_ne_zero_iff.mpr hz.2).smul hy.continuousOn)
  have hm : ∀ r ∈ Ioo 0 δ, B r ⊆ B δ := fun r hr z hz =>
    ⟨⟨hz.1.1, ball_subset_ball hr.2.le hz.1.2⟩,hz.2⟩
  filter_upwards [applySphere T (tau B δ b) _
    ((measurableImage hB hb).union (measurableImage hB hb.neg))
    (offSupport B δ b hm)] with e he
  refine or_iff_not_imp_right.mpr fun hno => ?_
  have hne (z) (hz : z ∈ B δ) : z ≠ x := by
    rintro rfl
    exact hz.2 (by simp [y])
  have hdens := he (by
    rintro (⟨z,hz,h⟩ | ⟨z,hz,h⟩)
    · have hh := T.injective h
      exact hno ⟨z,hz.1,hne z hz,‖y z‖, by rw [← hh, norm_smul_normalize]⟩
    · change -T (normalize (y z)) = T e.val at h
      rw [← map_neg] at h
      have hh := T.injective h
      exact hno ⟨z,hz.1,hne z hz,-‖y z‖, by rw [← hh, neg_smul, smul_neg,
        neg_neg, norm_smul_normalize]⟩)
  have he1 : ‖e.val‖ = 1 := mem_sphere_zero_iff_norm.mp e.property
  refine transfer m _ _ hdens ?_ ?_
  · intro s hs
    rw [tau_ratio]
    refine iSup₂_mono fun r hr => ENNReal.div_le_div_right (measure_mono ?_) _
    rintro z ⟨hz,h⟩
    refine ⟨hz.1, (scale hz.2 s).mp ((compareChord (norm_normalize hz.2) he1 hs).1 ?_)⟩
    unfold b at h
    rw [← map_neg, cap T (norm_normalize hz.2), cap T (by rw [norm_neg, norm_normalize hz.2])] at h
    exact h
  · intro s hs
    rw [tau_ratio]
    refine iSup₂_mono fun r hr => ENNReal.div_le_div_right (measure_mono ?_) _
    rintro z ⟨hz,h⟩
    have hn : y z ≠ 0 := by
      intro h0
      simp [h0] at h
    refine ⟨⟨hz,hn⟩,?_⟩
    unfold b
    rw [← map_neg, cap T (norm_normalize hn), cap T (by rw [norm_neg, norm_normalize hn])]
    exact (compareChord (norm_normalize hn) he1 hs).2 ((scale hn s).mpr h)

end A056
