import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_HAUSDORFF
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_ISODIAMETRIC
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.FiberData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C02_SLICING_BOUND

open MeasureTheory Filter Metric Set
open scoped ENNReal NNReal Topology
namespace A056
noncomputable section
variable {n k : ℕ} {U : Set (E n)} {f : E n → E k} {L : ℝ≥0}

private abbrev Target (k : ℕ) := NullMeasurableSpace (E k) (euclideanVolume k)

private def closedImage (U A : Set (E n)) (f : E n → E k) : Set (E k) := closure (f '' (U ∩ A))

private theorem imageBound (hf : LipschitzOnWith L f U) (A : Set (E n))
    (hfin : (L : ℝ≥0∞) * ediam A ≠ ∞) :
    lebesgueVolume k (closedImage U A f) ≤
      c k * (L : ℝ≥0∞) ^ k * ediam A ^ k := by
  let S := closedImage U A f
  have hd : ediam S ≤ (L : ℝ≥0∞) * ediam A := by
    unfold S closedImage
    rw [ediam_closure]
    apply ediam_le
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hf hx.1 hy.1).trans (mul_le_mul_right (edist_le_ediam_of_mem hx.2 hy.2) _)
  have hb := isBounded_iff_ediam_ne_top.mpr (hd.trans_lt (lt_top_iff_ne_top.mpr hfin)).ne
  refine (isodiametric S hb).trans ?_
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
    c_natCast, div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]
  have h : ENNReal.ofReal (diam S) ≤ (L : ℝ≥0∞) * ediam A :=
    ENNReal.ofReal_toReal_le.trans hd
  refine (mul_le_mul_right (mul_le_mul_left (pow_le_pow_left' h k) _) _).trans_eq ?_
  rw [mul_pow]
  ac_rfl

private def piece (U A : Set (E n)) (f : E n → E k) (l : ℕ) : Target k → ℝ≥0∞ :=
  (show Set (Target k) from closedImage U A f).indicator
    (fun _ => c l * ediam A ^ l)

private theorem pieceMeas (U A : Set (E n)) (f : E n → E k) (l : ℕ) :
    Measurable (piece U A f l) :=
  measurable_const.indicator ((show IsClosed (closedImage U A f) from isClosed_closure).measurableSet.nullMeasurableSet
    (μ := euclideanVolume k))

private theorem pieceInt (hf : LipschitzOnWith L f U) (A : Set (E n))
    (ha : ediam A ≠ ∞) (l : ℕ) :
    ∫⁻ y, piece U A f l y ∂lebesgueVolume k ≤
      c k * c l * (L : ℝ≥0∞) ^ k * diameterCost (↑(k+l) : ℝ) A := by
  have hm : MeasurableSet (show Set (Target k) from closedImage U A f) :=
    (show IsClosed (closedImage U A f) from isClosed_closure).measurableSet.nullMeasurableSet (μ := euclideanVolume k)
  unfold piece
  rw [lintegral_indicator hm, setLIntegral_const]
  rcases A.eq_empty_or_nonempty with rfl | h
  · simp [closedImage, lebesgueVolume_apply]
  refine (mul_le_mul_right (imageBound hf A (ENNReal.mul_ne_top ENNReal.coe_ne_top ha)) _).trans_eq ?_
  simp only [diameterCost, iSup_pos h, ENNReal.rpow_natCast, pow_add]
  ac_rfl

private theorem coverBound (V : ℕ → Set (E n)) (hV : U ⊆ ⋃ i, V i)
    {δ : ℝ≥0∞} (hd : ∀ i, ediam (V i) ≤ δ) (l : ℕ) (y : Target k) :
    HContent l δ (fiber U f y) ≤ ∑' i, piece U (V i) f l y := by
  let W := fun i => fiber U f y ∩ V i
  have hw : fiber U f y ⊆ ⋃ i, W i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hV hx.1)
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  have he (i) : ediam (W i) ≤ ediam (V i) := ediam_mono inter_subset_right
  have hd' (i) := (he i).trans (hd i)
  unfold HContent
  refine le_trans (b := c l * ∑' i, diameterCost l (W i)) ?_ ?_
  · apply mul_le_mul_right
    exact iInf_le_of_le W (iInf_le_of_le hw (iInf_le_of_le hd' le_rfl))
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  by_cases h : (W i).Nonempty
  · obtain ⟨x, hx⟩ := h
    have hy : y ∈ (show Set (Target k) from closedImage U (V i) f) :=
      subset_closure (s := f '' (U ∩ V i)) ⟨x, ⟨hx.1.1, hx.2⟩, hx.1.2⟩
    rw [piece, indicator_of_mem hy]
    apply mul_le_mul_right
    unfold diameterCost
    apply iSup_le
    intro _
    rw [ENNReal.rpow_natCast]
    exact pow_le_pow_left' (he i) l
  · simp [diameterCost, h]

private theorem normalization (k l : ℕ) (L : ℝ≥0) :
    ω k * ω l / ω (k+l) * (L : ℝ≥0∞)^k * c (↑(k+l) : ℝ) =
    c k * c l * (L : ℝ≥0∞)^k := by
  rw [c_natCast, c_natCast, c_natCast, pow_add, mul_right_comm,
    ← mul_div_assoc, ENNReal.div_mul_cancel (ω_pos _).ne' (ω_lt_top _).ne,
    ENNReal.mul_div_mul_comm (Or.inl (pow_ne_zero _ (by simp)))
      (Or.inr (pow_ne_zero _ (by simp)))]

private theorem scaleBound (hf : LipschitzOnWith L f U) (hL : L ≠ 0)
    (l : ℕ) {b δ : ℝ≥0∞} (hδ : 0 < δ) (hfin : δ ≠ ∞)
    (hb : ω k * ω l / ω (k+l) * (L : ℝ≥0∞)^k * H (↑(k+l) : ℝ) U < b) :
    ∃ g : Target k → ℝ≥0∞, Measurable g ∧
      (∀ y, HContent l δ (fiber U f y) ≤ g y) ∧ (∫⁻ y, g y ∂lebesgueVolume k) ≤ b := by
  have h : HContent (↑(k+l) : ℝ) δ U ≤ H (↑(k+l) : ℝ) U := by
    rw [H_eq_iSup_HContent]
    exact le_iSup₂_of_le δ hδ le_rfl
  have ht := (mul_le_mul_right h _).trans_lt hb
  rw [HContent, ← mul_assoc, normalization] at ht
  have hn : c k * c l * (L : ℝ≥0∞)^k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (c_pos _).ne' (c_pos _).ne')
      (pow_ne_zero _ (ENNReal.coe_ne_zero.mpr hL))
  have ht' : c k * c l * (L : ℝ≥0∞)^k ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (c_lt_top _).ne (c_lt_top _).ne)
      (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  simp only [ENNReal.mul_iInf_of_ne hn ht', iInf_lt_iff] at ht
  obtain ⟨V, hV, hd, hcost⟩ := ht
  have hm (i) := pieceMeas U (V i) f l
  refine ⟨_, Measurable.ennreal_tsum hm, coverBound V hV hd l, ?_⟩
  rw [lintegral_tsum (fun i => (hm i).aemeasurable)]
  refine le_trans ?_ hcost.le
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun i =>
    pieceInt hf _ ((hd i).trans_lt (lt_top_iff_ne_top.mpr hfin)).ne l

theorem slicing_zero {n k : ℕ} (hk : 1 ≤ k) (l : ℕ) {U : Set (E n)} {f : E n → E k}
    (hf : LipschitzOnWith 0 f U) :
    upperIntegral (lebesgueVolume k) (fun y => H l (fiber U f y)) = 0 := by
  let S : Set (Target k) := closedImage U U f
  have hm : MeasurableSet S :=
    (show IsClosed (closedImage U U f) from isClosed_closure).measurableSet.nullMeasurableSet
      (μ := euclideanVolume k)
  have hs : lebesgueVolume k S = 0 := by
    have h := imageBound hf U (by simp)
    simpa [S, zero_pow (Nat.ne_of_gt hk)] using h
  apply le_zero_iff.mp
  unfold upperIntegral
  refine iInf_le_of_le (S.indicator (fun _ => ∞))
    (iInf_le_of_le (measurable_const.indicator hm) (iInf_le_of_le ?_ ?_))
  · intro y
    by_cases hy : y ∈ S
    · simp [hy]
    have he : fiber U f y = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      exact hy (subset_closure (s := f '' (U ∩ U)) ⟨x, ⟨hx.1, hx.1⟩, hx.2⟩)
    simp [he]
  · rw [lintegral_indicator hm, setLIntegral_const, hs, mul_zero]

theorem slicing_bound {n k : ℕ} (hk : 1 ≤ k) (l : ℕ) {U : Set (E n)} {f : E n → E k}
    {L : ℝ≥0} (hf : LipschitzOnWith L f U) :
    upperIntegral (lebesgueVolume k) (fun y => H l (fiber U f y)) ≤
      ω k * ω l / ω (k + l) * (L : ℝ≥0∞) ^ k * H (↑(k + l) : ℝ) U := by
  by_cases hL : L = 0
  · subst L
    rw [slicing_zero hk l hf]
    exact zero_le
  -- A common strict budget for all scales suffices for Fatou's lemma.
  by_contra! h
  obtain ⟨b, hb, hb'⟩ := exists_between h
  let δ := fun j : ℕ => (↑(j+1) : ℝ≥0∞)⁻¹
  have hδ (j) : 0 < δ j := ENNReal.inv_pos.mpr (by simp)
  have hfin (j) : δ j ≠ ∞ := ENNReal.inv_ne_top.mpr (by simp)
  have ht : Tendsto δ atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  choose g hm hg hi using fun j => scaleBound hf hL l (hδ j) (hfin j) hb
  apply hb'.not_ge
  unfold upperIntegral
  refine iInf_le_of_le (fun y => liminf (fun j => g j y) atTop)
    (iInf_le_of_le (Measurable.liminf hm) (iInf_le_of_le ?_ ?_))
  · intro y
    refine le_trans (H_eq_iSup_HContent l (fiber U f y)).le ?_
    refine iSup₂_le fun r hr => le_liminf_of_le (h := ?_)
    filter_upwards [ht.eventually (gt_mem_nhds hr)] with j hj
    exact (HContent_antitone _ _ (le_of_lt hj)).trans (hg j y)
  · refine (lintegral_liminf_le hm).trans ?_
    refine liminf_le_of_le (h := ?_)
    intro a ha
    obtain ⟨j, hj⟩ := ha.exists
    exact hj.trans (hi j)

end
end A056
