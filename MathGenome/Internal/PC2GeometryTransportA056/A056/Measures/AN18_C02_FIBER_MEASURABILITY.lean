import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_LEBESGUE_NORMALIZATION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_SLICING_BOUND
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CompactFiberMass
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace A056

private lemma ae_zero_upper {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ≥0∞} (h : upperIntegral μ g ≤ 0) : ∀ᵐ x ∂μ, g x = 0 := by
  have aux (i : ℕ) : ∀ᵐ x ∂μ, ¬ (i : ℝ≥0∞)⁻¹ ≤ g x := by
    rw [ae_iff]
    simp only [not_not]
    have hi : 0 < (i : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by simp)
    have hb : (i : ℝ≥0∞)⁻¹ * μ {x | (i : ℝ≥0∞)⁻¹ ≤ g x} ≤ upperIntegral μ g := by
      unfold upperIntegral
      refine le_iInf fun u => le_iInf fun hu => le_iInf fun hgu => ?_
      exact (mul_le_mul_right (measure_mono (fun x hx => le_trans hx (hgu x))) _).trans
        (mul_meas_ge_le_lintegral hu _)
    exact (mul_eq_zero.mp (le_zero_iff.mp (hb.trans h))).resolve_left hi.ne'
  filter_upwards [ae_all_iff.mpr aux] with x hx
  by_contra hn
  obtain ⟨i, hi⟩ := ENNReal.exists_inv_nat_lt hn
  exact hx i hi.le

variable {n k : ℕ} {U S : Set (E n)} {f : E n → E k}

theorem ae_null_fiber (hk : 1 ≤ k) (hkn : k ≤ n) (hf : LocallyLipschitzOn U f)
    (hs : S ⊆ U) (hz : euclideanVolume n S = 0) :
    ∀ᵐ y ∂euclideanVolume k, H (↑(n-k) : ℝ) (fiber S f y) = 0 := by
  let p := fun T : Set (E n) =>
    ∀ᵐ y ∂euclideanVolume k, H (↑(n-k) : ℝ) (fiber T f y) = 0
  apply (HereditarilyLindelofSpace.isLindelof S).induction_on (p := p)
  · intro A B hab hb
    filter_upwards [hb] with y hy
    exact measure_mono_null (t := fiber B f y) (fun x hx => ⟨hab hx.1, hx.2⟩) hy
  · intro C hc hC
    filter_upwards [(ae_ball_iff hc).mpr hC] with y hy
    have := hc.to_subtype
    have he : fiber (⋃₀ C) f y = ⋃ T : C, fiber T.val f y := by
      ext x
      simp [fiber]
      grind
    rw [he]
    exact measure_iUnion_null fun T => hy T T.property
  · intro x hx
    obtain ⟨L, T, ht, hl⟩ := hf (hs hx)
    refine ⟨S ∩ T, inter_mem self_mem_nhdsWithin (nhdsWithin_mono _ hs ht), ?_⟩
    have hb := slicing_bound hk (n-k) (hl.mono (inter_subset_right (s := S)))
    rw [Nat.add_sub_of_le hkn, H_eq_euclideanVolume,
      measure_mono_null inter_subset_left hz, mul_zero] at hb
    exact ae_zero_upper (μ := lebesgueVolume k) hb

private lemma compact_exhaustion (hS : NullMeasurableSet S (euclideanVolume n)) :
    ∃ K : ℕ → Set (E n), Monotone K ∧ (∀ i, IsCompact (K i)) ∧
      (∀ i, K i ⊆ S) ∧ euclideanVolume n (S \ ⋃ i, K i) = 0 := by
  let μ := euclideanVolume n
  obtain ⟨B, hB, hm, he⟩ := hS.exists_measurable_subset_ae_eq
  choose K hK hc heps using fun i : ℕ =>
    (hm.inter (measurableSet_spanningSets μ i)).exists_isCompact_sdiff_lt
      ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ i)).ne
      (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top i)).ne'
  refine ⟨accumulate K, monotone_accumulate, isCompact_accumulate hc, ?_, ?_⟩
  · intro i x hx
    obtain ⟨j, _, hj⟩ := mem_accumulate.mp hx
    exact hB (hK j hj).1
  rw [iUnion_accumulate, ← ae_le_set]
  apply he.symm.le.trans
  apply (ae_le_set (s := B) (t := ⋃ i, K i)).mpr
  have hcov : B \ ⋃ i, K i = ⋃ j, (B ∩ spanningSets μ j) \ ⋃ i, K i := by
    rw [← iUnion_sdiff, ← inter_iUnion, iUnion_spanningSets, inter_univ]
  rw [hcov]
  refine measure_iUnion_null fun j => ?_
  by_contra hn
  obtain ⟨i, hi⟩ := ENNReal.exists_inv_nat_lt hn
  apply hi.not_ge
  refine le_trans (measure_mono ?_) ((heps (max j i)).le.trans
    (ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (le_max_right j i))))
  exact fun x hx => ⟨⟨hx.1.1, monotone_spanningSets μ (le_max_left j i) hx.1.2⟩,
    fun h => hx.2 (mem_iUnion.mpr ⟨_, h⟩)⟩

theorem fiber_measurability (hk : 1 ≤ k) (hkn : k ≤ n) {U S : Set (E n)} {f : E n → E k}
    (hf : LocallyLipschitzOn U f) (hs : S ⊆ U) (hm : NullMeasurableSet S (euclideanVolume n)) :
    (∀ᵐ y ∂euclideanVolume k, NullMeasurableSet (fiber S f y) (H (↑(n-k) : ℝ))) ∧
    AEMeasurable (fun y => H (↑(n-k) : ℝ) (fiber S f y)) (euclideanVolume k) := by
  obtain ⟨K, hmono, hc, hsub, hz⟩ := compact_exhaustion hm
  have hcont (i) := hf.continuousOn.mono ((hsub i).trans hs)
  let M : Measure (E n) := H (↑(n-k) : ℝ)
  have he : ∀ᵐ y ∂euclideanVolume k, fiber S f y =ᵐ[M] ⋃ i, fiber (K i) f y := by
    filter_upwards [ae_null_fiber hk hkn hf (sdiff_subset.trans hs) hz] with y hy
    apply EventuallyLE.antisymm
    · apply (ae_le_set (s := fiber S f y) (t := ⋃ i, fiber (K i) f y)).mpr
      apply measure_mono_null _ hy
      intro x hx
      refine ⟨⟨hx.1.1, ?_⟩, hx.1.2⟩
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      exact hx.2 (mem_iUnion.mpr ⟨i, hi, hx.1.2⟩)
    · apply ae_of_all
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact ⟨hsub i hi.1, hi.2⟩
  constructor
  · filter_upwards [he] with y hy
    have hmeas (i) : MeasurableSet (fiber (K i) f y) :=
      ((hcont i).preimage_isClosed_of_isClosed (hc i).isClosed
        (isClosed_singleton (x := y))).measurableSet
    exact (MeasurableSet.iUnion hmeas).nullMeasurableSet.congr hy.symm
  · refine ⟨fun y => ⨆ i, M (fiber (K i) f y),
      Measurable.iSup (fun i => measurable_compact_fiber_mass (n-k) (hc i) (hcont i)), ?_⟩
    filter_upwards [he] with y hy
    have hinc : Monotone (fun i => fiber (K i) f y) :=
      fun _ _ hij _ hx => ⟨hmono hij hx.1, hx.2⟩
    exact (measure_congr hy).trans hinc.measure_iUnion

end A056
