import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.GraphAtlas
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RectifiableData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.LipschitzExtension
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.CriticalImage
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_AFFINE_PIECES

open Set Function MeasureTheory Filter
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace A056
namespace Atlas
variable {m n : ℕ} {ε : ℝ≥0} {S : Set (E n)} {f : E m → E n}

private def Chart (m : ℕ) (ε : ℝ≥0) (T : Set (E n)) : Prop :=
  ∃ (K : Set (E m)) (f : E m → E n) (L B : ℝ≥0),
        IsCompact K ∧ LipschitzWith L f ∧ T = f '' K ∧
        (∀ x ∈ K, DifferentiableAt ℝ f x ∧ Function.Injective (fderiv ℝ f x)) ∧
        (∀ x ∈ K, ∀ y ∈ K, dist x y ≤ B * dist (f x) (f y)) ∧
        ∃ (P : G n m) (g : E n → E n), LipschitzOnWith ε g (P.val '' T) ∧
          ∀ z ∈ T, g (P.val z) ∈ (planeSubspace P)ᗮ ∧ z = P.val z + g (P.val z)

private def Covered (m : ℕ) (ε : ℝ≥0) (S : Set (E n)) : Prop :=
  ∃ C : Set (Set (E n)), C.Countable ∧ H m (S \ ⋃₀ C) = 0 ∧ ∀ T ∈ C, Chart m ε T

private theorem combine {ι : Type} [Countable ι] (U : ι → Set (E n))
    (h : H m (S \ ⋃ i, U i) = 0) (c : ∀ i, Covered m ε (U i)) : Covered m ε S := by
  unfold Covered at c
  choose C hc hn ht using c
  refine ⟨⋃ i, C i, countable_iUnion hc, ?_, ?_⟩
  · apply measure_mono_null _ (measure_union_null h (measure_iUnion_null hn))
    rintro x ⟨hx,hx'⟩
    by_cases hu : x ∈ ⋃ i, U i
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hu
      exact Or.inr (mem_iUnion.mpr ⟨i,hi,fun ⟨T,hT,hxT⟩ =>
        hx' ⟨T,mem_iUnion.mpr ⟨i,hT⟩,hxT⟩⟩)
    exact Or.inl ⟨hx,hu⟩
  · intro T hT
    obtain ⟨i,hi⟩ := mem_iUnion.mp hT
    exact ht i T hi

private theorem graph (V : Submodule ℝ (E n)) (hd : Module.finrank ℝ V = m)
    (h : ∀ z ∈ S, ∀ w ∈ S, ‖Vᗮ.starProjection (z-w)‖ ≤ ε * ‖V.starProjection (z-w)‖) :
    ∃ (P : G n m) (g : E n → E n), LipschitzOnWith ε g (P.val '' S) ∧
      ∀ z ∈ S, g (P.val z) ∈ (planeSubspace P)ᗮ ∧ z = P.val z + g (P.val z) := by
  classical
  let P : G n m := ⟨V.starProjection, isStarProjection_starProjection,
    by rw [V.range_starProjection, hd]⟩
  have hp : planeSubspace P = V := V.range_starProjection
  choose! a ha he using (fun x (hx : x ∈ V.starProjection '' S) =>
    show ∃ z ∈ S, V.starProjection z = x from hx)
  let g := fun x => Vᗮ.starProjection (a x)
  have est : ∀ z ∈ S, ∀ w ∈ S, dist (Vᗮ.starProjection z) (Vᗮ.starProjection w) ≤
      ε * dist (V.starProjection z) (V.starProjection w) := by
    intro z hz w hw
    simpa only [dist_eq_norm, map_sub] using h z hz w hw
  refine ⟨P,g,lipschitzOnWith_iff_dist_le_mul.mpr ?_,?_⟩
  · intro x hx y hy
    simpa only [he x hx, he y hy] using est _ (ha x hx) _ (ha y hy)
  intro z hz
  have eq : g (P.val z) = Vᗮ.starProjection z := by
    have hx := mem_image_of_mem V.starProjection hz
    apply dist_le_zero.mp
    simpa only [he _ hx, dist_self, mul_zero] using est _ (ha _ hx) z hz
  rw [eq, hp]
  exact ⟨by rw [Submodule.starProjection_orthogonal_val]
            exact Submodule.sub_starProjection_mem_orthogonal z,
    (V.starProjection_add_starProjection_orthogonal z).symm⟩

private theorem tolerance (hε : 0 < ε) (A : E m →L[ℝ] E n) (hi : Injective A) :
    ∃ (δ : ℝ) (B : ℝ≥0), 0 < δ ∧ ∀ (v : E m) (w : E n), ‖w - A v‖ ≤ δ * ‖v‖ →
      ‖v‖ ≤ B * ‖w‖ ∧ ‖A.rangeᗮ.starProjection w‖ ≤ ε * ‖A.range.starProjection w‖ := by
  obtain ⟨K,hk,hK⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hi
  have hk' := NNReal.coe_pos.mpr hk
  let r := min 1 (ε : ℝ) / 2
  have hr : 0 < r := half_pos (lt_min zero_lt_one (NNReal.coe_pos.mpr hε))
  refine ⟨r / K, 2*K, div_pos hr hk', ?_⟩
  intro v w hw
  have hv : ‖v‖ ≤ (K : ℝ) * ‖A v‖ := by
    simpa only [dist_zero_right, map_zero, ContinuousLinearMap.coe_coe] using hK.le_mul_dist v 0
  have err : ‖w - A v‖ ≤ r * ‖A v‖ := by
    refine hw.trans ((mul_le_mul_of_nonneg_left hv (div_pos hr hk').le).trans ?_)
    rw [← mul_assoc, div_mul_cancel₀ _ hk'.ne']
  have half : ‖w - A v‖ ≤ 1 / 2 * ‖A v‖ :=
    err.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (min_le_left _ _)
      (by norm_num)) (norm_nonneg _))
  have mem : A v ∈ A.range := ⟨v,rfl⟩
  have hp := A.range.norm_starProjection_apply_le (w - A v)
  rw [map_sub, Submodule.starProjection_eq_self_iff.mpr mem] at hp
  have low : ‖A v‖ ≤ 2 * ‖A.range.starProjection w‖ := by
    linarith [abs_le.mp (abs_norm_sub_norm_le (A.range.starProjection w) (A v))]
  constructor
  · push_cast
    rw [mul_comm (2 : ℝ) (K : ℝ), mul_assoc]
    exact hv.trans (mul_le_mul_of_nonneg_left
      (low.trans (mul_le_mul_of_nonneg_left (A.range.norm_starProjection_apply_le w)
        (by norm_num))) hk'.le)
  · have hq := A.rangeᗮ.norm_starProjection_apply_le (w - A v)
    rw [map_sub, Submodule.starProjection_orthogonal_apply_eq_zero mem, sub_zero] at hq
    refine (hq.trans err).trans ((mul_le_mul_of_nonneg_left low hr.le).trans ?_)
    rw [← mul_assoc, show r * 2 = min 1 (ε : ℝ) from div_mul_cancel₀ _ (by norm_num)]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)

private theorem exhaust {L : ℝ≥0} (hf : LipschitzWith L f) {D : Set (E m)}
    (hd : MeasurableSet D)
    (good : ∀ K ⊆ D, IsCompact K → Chart m ε (f '' K)) :
    Covered m ε (f '' D) := by
  let μ := euclideanVolume m
  let U := fun i => D ∩ spanningSets μ i
  apply combine (fun i => f '' U i)
  · rw [← image_iUnion]
    simp [U, ← inter_iUnion, iUnion_spanningSets]
  intro i
  have hm := hd.inter (measurableSet_spanningSets μ i)
  have fin : μ (U i) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top μ i)).ne
  obtain ⟨u, _, hu, hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ≥0∞) < 1)
  choose K hK hc herr using fun j => hm.exists_isCompact_sdiff_lt fin (hu j).1.ne'
  have hz : μ (U i \ ⋃ j, K j) = 0 := by
    apply le_zero_iff.mp
    exact ge_of_tendsto' hlim fun j =>
      (measure_mono (sdiff_subset_sdiff_right (subset_iUnion K j))).trans (herr j).le
  refine ⟨range (fun j => f '' K j), countable_range _, ?_, ?_⟩
  · apply measure_mono_null _ (H_image_eq_zero_of_lipschitzOnWith
      (hf.lipschitzOnWith (s := univ)) (subset_univ _) hz)
    rintro _ ⟨⟨x,hx,rfl⟩,hn⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    intro h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact hn ⟨_,⟨j,rfl⟩,mem_image_of_mem f hj⟩
  · rintro _ ⟨j,rfl⟩
    exact good _ ((hK j).trans inter_subset_left) (hc j)

private theorem extended (hm : 1 ≤ m) (hn : m ≤ n) (hε : 0 < ε)
    {L : ℝ≥0} (hf : LipschitzWith L f) : Covered m ε (f '' univ) := by
  classical
  have hl : LocallyLipschitzOn univ f :=
    fun _ _ => ⟨L, univ, Filter.univ_mem, hf.lipschitzOnWith⟩
  let I := {A : E m →L[ℝ] E n // Injective A}
  choose δ B hδ bound using fun a : I => tolerance hε a.val a.property
  let D := (univ ∩ {x | DifferentiableAt ℝ f x}) ∩ {x | Injective (fderiv ℝ f x)}
  obtain ⟨hd, hd'⟩ := borel_derivative isOpen_univ hl
  have meas : MeasurableSet D :=
    hd.inter (ContinuousLinearMap.isOpen_injective.measurableSet.preimage hd')
  have cov : ∀ x ∈ D, ∃ i : I, ‖fderiv ℝ f x - i.val‖ < δ i / 2 := by
    intro x hx
    let i : I := ⟨fderiv ℝ f x, hx.2⟩
    refine ⟨i, ?_⟩
    change ‖i.val - i.val‖ < δ i / 2
    rw [sub_self, norm_zero]
    exact half_pos (hδ i)
  obtain ⟨U,mu,_,hu,est⟩ := affine_pieces isOpen_univ hl meas inter_subset_left
    (fun i : I => i.val) δ hδ cov
  apply combine (fun j => f '' U j)
  · rw [← image_iUnion, hu]
    apply measure_mono_null _ (criticalImage hm hn isOpen_univ hl)
    rintro _ ⟨⟨x,hx,rfl⟩,h⟩
    exact ⟨x,⟨hx,fun he => h ⟨x,⟨⟨hx,he.1⟩,he.2⟩,rfl⟩⟩,rfl⟩
  intro j
  rcases (U j).eq_empty_or_nonempty with he | he
  · exact ⟨∅,countable_empty,by simp [he],by simp⟩
  obtain ⟨a,_,sec⟩ := est j he
  have sub : U j ⊆ D := hu ▸ subset_iUnion U j
  apply exhaust hf (mu j)
  intro K hk hc
  have pair := fun x (hx : x ∈ K) y (hy : y ∈ K) =>
    bound a (x-y) (f x - f y) (sec x (hk hx) y (hk hy))
  refine ⟨K,f,L,B a,hc,hf,rfl,fun x hx => ⟨(sub (hk hx)).1.2,(sub (hk hx)).2⟩,?_,?_⟩
  · intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    exact (pair x hx y hy).1
  · apply graph a.val.range
    · change Module.finrank ℝ a.val.toLinearMap.range = m
      rw [LinearMap.finrank_range_of_inj (show Injective a.val.toLinearMap from a.property)]
      simp [E]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (pair x hx y hy).2

end Atlas

theorem graphAtlas : GraphAtlasSpec.graphAtlas := by
  classical
  intro m n hm hn S hS ε hε
  obtain ⟨D,f,hl,hnull⟩ := hS
  choose L hL using hl
  choose g hg using fun i => LipschitzExtension.extendVector (hL i)
  change Atlas.Covered m ε S
  apply Atlas.combine (fun i => g i '' univ)
  · apply measure_mono_null (sdiff_subset_sdiff_right _) hnull
    apply iUnion_mono
    intro i
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,mem_univ _,(hg i).2.1 hx⟩
  exact fun i => Atlas.extended hm hn hε (hg i).1

end A056
