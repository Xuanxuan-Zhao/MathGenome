import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Area
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Base
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch10.ConformalArea
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Function.Jacobian

open MeasureTheory Set Function Filter
open scoped ENNReal Topology

namespace YeChenExp

theorem image_null : Specs.YeChenExp.Area.image_null_type := by
  intro U f hf s hs hnull
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero planeArea
    (fun x hx => ((hf.2 x (hs hx)).restrictScalars ℝ).differentiableWithinAt) hnull

private theorem exists_countable_injective_cover {U : Set ℂ} {f : ℂ → ℂ}
    (h : ∀ x ∈ U, ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ InjOn f V) :
    ∃ V : ℕ → Set ℂ, (∀ i, IsOpen (V i)) ∧ (∀ i, InjOn f (V i)) ∧ U = ⋃ i, V i := by
  classical
  let I := {V : Set ℂ // IsOpen V ∧ V ⊆ U ∧ InjOn f V}
  let : Nonempty I := ⟨⟨∅, isOpen_empty, empty_subset _, injOn_empty _⟩⟩
  have hcov : U ⊆ ⋃ V : I, (V : Set ℂ) := by
    intro x hx
    obtain ⟨V, ho, hm, hs, hi⟩ := h x hx
    exact mem_iUnion.mpr ⟨⟨V, ho, hs, hi⟩, hm⟩
  obtain ⟨V, hV⟩ := (HereditarilyLindelofSpace.isLindelof U).indexed_countable_subcover
    (fun V : I => (V : Set ℂ)) (fun V => V.2.1) hcov
  exact ⟨fun i => (V i).1, fun i => (V i).2.1, fun i => (V i).2.2.2,
    hV.antisymm (iUnion_subset fun i => (V i).2.2.1)⟩

private theorem countable_critical_points {U : Set ℂ} {f : ℂ → ℂ}
    (ho : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hnc : ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, f y ≠ f x) :
    ({x ∈ U | deriv f x = 0} : Set ℂ).Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  rw [isDiscrete_iff_nhdsNE]
  intro x hx
  apply disjoint_iff.mp
  rw [disjoint_principal_right]
  -- An accumulation of critical points would force constancy on this component.
  have hn : ∀ᶠ z in 𝓝[≠] x, deriv f z ≠ 0 := by
    rw [← not_frequently]
    intro hfreq
    let C := connectedComponentIn U x
    have hsub : C ⊆ U := connectedComponentIn_subset U x
    have hxo : x ∈ C := mem_connectedComponentIn hx.1
    have hz : EqOn (deriv f) 0 C :=
      ((hf.analyticOnNhd ho).deriv.mono hsub).eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_connectedComponentIn hxo hfreq
    obtain ⟨y, hy, hyx⟩ := hnc x hx.1
    exact hyx (ho.connectedComponentIn.is_const_of_deriv_eq_zero
      isPreconnected_connectedComponentIn (hf.mono hsub) hz hy hxo)
  exact hn.mono fun z hz hzcrit => hz hzcrit.2

theorem preimage_null : Specs.YeChenExp.Area.preimage_null_type := by
  intro U f hf hnc s hs
  let R : Set ℂ := {x ∈ U | deriv f x ≠ 0}
  let C : Set ℂ := {x ∈ U | deriv f x = 0}
  have hdiff : DifferentiableOn ℂ f U := fun x hx => (hf.2 x hx).differentiableWithinAt
  have hC : planeArea C = 0 := (countable_critical_points hf.1 hdiff hnc).measure_zero _
  let e (x : R) : OpenPartialHomeomorph ℂ ℂ :=
    (((hdiff.analyticOnNhd hf.1) x x.2.1).hasStrictDerivAt.hasStrictFDerivAt_equiv
      x.2.2).toOpenPartialHomeomorph f
  have he (x : R) : (e x : ℂ → ℂ) = f := rfl
  have hcov : R ⊆ ⋃ i : R, (e i).source := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, HasStrictFDerivAt.mem_toOpenPartialHomeomorph_source _⟩
  obtain ⟨I, hI, hsub⟩ := (HereditarilyLindelofSpace.isLindelof R).elim_countable_subcover
    (fun i => (e i).source) (fun i => (e i).open_source) hcov
  have hchart (i : R) : planeArea ((R ∩ (e i).source) ∩ f ⁻¹' s) = 0 := by
    let t := s ∩ {y ∈ (e i).target | (e i).symm y ∈ R}
    have ht : planeArea t = 0 := measure_mono_null inter_subset_left hs
    have hinv : DifferentiableOn ℝ (e i).symm t := by
      intro y hy
      have hyr : (e i).symm y ∈ R := hy.2.2
      have hd := (hf.2 _ hyr.1).hasDerivAt
      rw [← he i] at hd
      have hdInv := (e i).hasDerivAt_symm hy.2.1 hyr.2 hd
      exact (hdInv.differentiableAt.restrictScalars ℝ).differentiableWithinAt
    apply measure_mono_null _ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      planeArea hinv ht)
    rintro x ⟨⟨hxR, hxe⟩, hxs⟩
    have hleft := (e i).left_inv hxe
    refine ⟨e i x, ⟨?_, (e i).map_source hxe, hleft.symm ▸ hxR⟩, hleft⟩
    simpa only [he i, mem_preimage] using hxs
  apply measure_mono_null (t := C ∪ ⋃ i ∈ I, (R ∩ (e i).source) ∩ f ⁻¹' s) _
    (measure_union_null hC ((measure_biUnion_null_iff hI).mpr fun i _ => hchart i))
  rintro x ⟨hx, hxs⟩
  by_cases hz : deriv f x = 0
  · exact Or.inl ⟨hx, hz⟩
  · have hxR : x ∈ R := ⟨hx, hz⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hsub hxR)
    exact Or.inr (mem_iUnion₂.mpr ⟨i, hi, ⟨⟨hxR, hxi⟩, hxs⟩⟩)

theorem measurable_image : Specs.YeChenExp.Area.measurable_image_type := by
  intro U f _ hf h s hs hsm
  obtain ⟨V, ho, hi, hU⟩ := exists_countable_injective_cover h
  have hVU : ∀ i, V i ⊆ U := fun i => hU ▸ subset_iUnion V i
  have hsplit : s = ⋃ i, s ∩ V i := by
    rw [← inter_iUnion, ← hU, inter_eq_left.mpr hs]
  rw [show f '' s = ⋃ i, f '' (s ∩ V i) from
    (congrArg (fun t => f '' t) hsplit).trans image_iUnion]
  exact MeasurableSet.iUnion fun i =>
    (hsm.inter (ho i).measurableSet).image_of_continuousOn_injOn
      (hf.mono (inter_subset_right.trans (hVU i))) ((hi i).mono inter_subset_right)

theorem area_substitution : Specs.YeChenExp.Area.area_substitution_type := by
  intro s f f' hs hd hi
  -- Replace the completed set by a Borel subset. Its discarded part has null image.
  obtain ⟨t, hts, ht, ht_eq⟩ := hs.exists_measurable_subset_ae_eq
  have hdt : ∀ x ∈ t, HasFDerivWithinAt f (f' x) t x :=
    fun x hx => (hd x (hts hx)).mono hts
  have hrem : planeArea (f '' (s \ t)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero planeArea
      (fun x hx => ((hd x hx.1).mono sdiff_subset).differentiableWithinAt)
      (ae_eq_set.mp ht_eq).2
  have himage : f '' s =ᵐ[planeArea] f '' t := by
    have heq : s = t ∪ (s \ t) := by simp [union_eq_self_of_subset_left hts]
    conv_lhs => rw [heq, image_union]
    exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hrem)
  refine ⟨(measurable_image_of_fderivWithin ht hdt (hi.mono hts)).nullMeasurableSet.congr
    himage.symm, fun w => ?_⟩
  rw [setLIntegral_congr himage, setLIntegral_congr ht_eq.symm]
  exact lintegral_image_eq_lintegral_abs_det_fderiv_mul planeArea ht hdt (hi.mono hts) w

theorem plane_change : Specs.YeChenExp.Area.plane_change_type := by
  intro U s f hf ho hsu hs hi w
  exact (area_substitution s f (fderiv ℝ f) hs
    (fun x hx => ((hf.differentiableAt (ho.mem_nhds (hsu hx))).hasFDerivAt).hasFDerivWithinAt)
    hi).2 w

theorem conformal_change : Specs.YeChenExp.Area.conformal_change_type := by
  intro U s f hf hsu hs hi w
  rw [plane_change U s f (fun x hx => ((hf.2 x hx).restrictScalars ℝ).differentiableWithinAt)
    hf.1 hsu hs hi]
  apply setLIntegral_congr_fun₀ hs
  intro x hx
  change ENNReal.ofReal |Jac f x| * w (f x) = _
  rw [show Jac f x = ‖deriv f x‖ ^ 2 from
    D12Complex.ConformalArea.real_jacobian U f hf x (hsu hx), abs_of_nonneg (sq_nonneg _)]

theorem weighted_partition_bound : Specs.YeChenExp.Area.weighted_partition_bound_type := by
  intro s f B K w hd hm hB hsub hw hK
  classical
  let A (i : ℕ) := f '' s i
  have hAB (i : ℕ) : A i ⊆ B := (image_mono (subset_iUnion s i)).trans hsub
  have hpoint (y : ℂ) : (∑' i, (A i).indicator w y) ≤ (K : ℝ≥0∞) * B.indicator w y := by
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy, ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun F => ?_
      let J := F.filter fun i => y ∈ A i
      let g (i : ℕ) := if h : y ∈ A i then Classical.choose h else 0
      have hg (i : ℕ) (hi : i ∈ J) : g i ∈ s i ∧ f (g i) = y := by
        have h : y ∈ A i := (Finset.mem_filter.mp hi).2
        simpa only [g, dite_eq_left h] using (Classical.choose_spec h)
      -- Disjoint source pieces give distinct representatives in the fiber.
      have hcard : J.card ≤ K := by
        have hle := encard_le_encard_of_injOn
          (f := g) (s := (J : Set ℕ)) (t := {x ∈ ⋃ i, s i | f x = y})
          (fun i hi => ⟨mem_iUnion.mpr ⟨i, (hg i hi).1⟩, (hg i hi).2⟩)
          (fun i hi j hj hij => by
            by_contra hne
            exact Set.disjoint_left.mp (hd hne) (hg i hi).1 (hij ▸ (hg j hj).1))
        simpa using hle.trans (hK y)
      calc
        (∑ i ∈ F, (A i).indicator w y) = ∑ _i ∈ J, w y := by
          simp only [J, Finset.sum_filter, indicator_apply]
        _ = (J.card : ℝ≥0∞) * w y := by simp [nsmul_eq_mul]
        _ ≤ (K : ℝ≥0∞) * w y := by
          gcongr
    · have hzero (i : ℕ) : (A i).indicator w y = 0 :=
        indicator_of_notMem (fun h => hy (hAB i h)) _
      simp [hzero]
  calc
    (∑' i, ∫⁻ y in A i, w y ∂planeArea) =
        ∫⁻ y, ∑' i, (A i).indicator w y ∂planeArea := by
      rw [lintegral_tsum (fun i => hw.aemeasurable.indicator₀ (hm i))]
      congr 1
      funext i
      exact (lintegral_indicator₀ (hm i) w).symm
    _ ≤ ∫⁻ y, (K : ℝ≥0∞) * B.indicator w y ∂planeArea := lintegral_mono hpoint
    _ = (K : ℝ≥0∞) * ∫⁻ y in B, w y ∂planeArea := by
      rw [lintegral_const_mul'' _ (hw.aemeasurable.indicator₀ hB), lintegral_indicator₀ hB]

theorem weighted_partition_eq : Specs.YeChenExp.Area.weighted_partition_eq_type := by
  intro s f w hd hm hi
  rw [image_iUnion, lintegral_iUnion₀ hm]
  intro i j hij
  apply Disjoint.aedisjoint
  rw [Set.disjoint_left]
  rintro y ⟨x, hx, rfl⟩ ⟨z, hz, he⟩
  have hzx := hi (mem_iUnion.mpr ⟨j, hz⟩) (mem_iUnion.mpr ⟨i, hx⟩) he
  exact Set.disjoint_left.mp (hd hij) hx (hzx ▸ hz)

end YeChenExp
