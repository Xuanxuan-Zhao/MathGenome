import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CriticalImage
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.FullColumnArea
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RademacherPart
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Function Filter Module
open scoped ENNReal NNReal Topology
noncomputable section
namespace A056
variable {m n : ℕ} {U S : Set (E m)} {f : E m → E n}

namespace Critical
open ContinuousLinearMap

private theorem jac_cont : Continuous (columnJacobian (V := E m) (W := E n)) := by
  change Continuous (fun A : E m →L[ℝ] E n => columnJacobian A)
  simp only [columnJacobian, ContinuousLinearMap.adjoint_toLinearMap]
  exact Real.continuous_sqrt.comp (ContinuousLinearMap.continuous_det.comp
    (ContinuousLinearMap.adjoint.continuous.clm_comp continuous_id))

variable (e : (E n × E m) ≃L[ℝ] E (n+m))

private def D (t : ℝ) (A : E m →L[ℝ] E n) :=
  e.toContinuousLinearMap.comp (A.prod (t • ContinuousLinearMap.id ℝ (E m)))

private def J (p : ℝ × (E m →L[ℝ] E n)) := columnJacobian (D e p.1 p.2)

private theorem jc : Continuous (J e) := by
  have hp : Continuous (fun p : ℝ × (E m →L[ℝ] E n) =>
      p.2.prod (p.1 • ContinuousLinearMap.id ℝ (E m))) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
      (continuous_snd.prodMk (continuous_fst.smul continuous_const))
  exact jac_cont.comp (continuous_const.clm_comp hp)

private theorem jzero (A : E m →L[ℝ] E n) (h : ¬ Injective A) : J e (0,A) = 0 := by
  unfold J
  rw [GramVolumes.column_eq]
  apply ((D e 0 A).toLinearMap.normDet_eq_zero_tfae.out 1 6).mpr
  intro hi
  apply h
  intro x y hxy
  apply hi
  change e (A x, (0 : ℝ) • x) = e (A y, (0 : ℝ) • y)
  rw [hxy, zero_smul, zero_smul]

private def G (f : E m → E n) (t : ℝ) (x : E m) := e (f x, t • x)

private theorem glip (hf : LocallyLipschitzOn U f) (t : ℝ) :
    LocallyLipschitzOn U (G e f t) := by
  intro x hx
  obtain ⟨K,V,hv,hl⟩ := hf hx
  let b := t • ContinuousLinearMap.id ℝ (E m)
  exact ⟨_, V, hv, e.toContinuousLinearMap.lipschitzWith.comp_lipschitzOnWith
    (hl.prodMk b.lipschitzWith.lipschitzOnWith)⟩

private theorem gd {x : E m} (hx : DifferentiableAt ℝ f x) (t : ℝ) :
    HasFDerivAt (G e f t) (D e t (fderiv ℝ f x)) x :=
  e.toContinuousLinearMap.hasFDerivAt.comp x
    (hx.hasFDerivAt.prodMk ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul t))

private theorem graph_mass (hm : 1 ≤ m) (hU : IsOpen U) (hf : LocallyLipschitzOn U f)
    (hs : MeasurableSet S) (sub : S ⊆ U ∩ {x | DifferentiableAt ℝ f x})
    {t : ℝ} (ht : 0 < t) :
    H m (G e f t '' S) =
      ∫⁻ x in S, ENNReal.ofReal (J e (t, fderiv ℝ f x)) ∂euclideanVolume m := by
  have hi (A : E m →L[ℝ] E n) : Injective (D e t A) := by
    intro x y he
    exact smul_right_injective (E m) ht.ne' (congrArg Prod.snd (e.injective he))
  have ig : Injective (G e f t) := by
    intro x y he
    exact smul_right_injective (E m) ht.ne' (congrArg Prod.snd (e.injective he))
  have hg := glip e hf t
  have area := (fullColumnArea hm (Nat.le_add_left m n) hU hg hs.nullMeasurableSet (by
    intro x hx
    have hd := gd e (sub hx).2 t
    refine ⟨⟨(sub hx).1,hd.differentiableAt⟩, ?_⟩
    change Injective (fderiv ℝ (G e f t) x)
    rw [hd.fderiv]
    exact hi _)).2
  have eq : (fun y => ((fiber S (G e f t) y).encard : ℝ≥0∞)) =
      (G e f t '' S).indicator (fun _ => (1 : ℝ≥0∞)) := by
    ext1 y
    by_cases hy : y ∈ G e f t '' S
    · rw [indicator_of_mem hy]
      obtain ⟨x,hx,rfl⟩ := hy
      have h : fiber S (G e f t) (G e f t x) = {x} := by
        ext z
        simp [fiber, ig.eq_iff]
        rintro rfl
        exact hx
      simp [h]
    · have h : fiber S (G e f t) y = ∅ :=
        eq_empty_of_forall_notMem fun x hx => hy ⟨x,hx.1,hx.2⟩
      simp [h, indicator_of_notMem hy]
  have meas := nullMeasurableSet_image_of_locallyLipschitzOn hg
    (sub.trans inter_subset_left) (hs.nullMeasurableSet (μ := euclideanVolume m))
  rw [eq, lintegral_indicator₀ meas, setLIntegral_const, one_mul] at area
  rw [← area]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  have hd := gd e (sub hx).2 t
  rw [columnJacobianAtENNReal, columnJacobianAt, ite_eq_left hd.differentiableAt, hd.fderiv]
  rfl

private theorem patch (hm : 1 ≤ m) (hU : IsOpen U) (hf : LocallyLipschitzOn U f)
    (hs : MeasurableSet S) (sub : S ⊆ U ∩ {x | DifferentiableAt ℝ f x})
    (sing : ∀ x ∈ S, ¬ Injective (fderiv ℝ f x))
    (fin : euclideanVolume m S ≠ ∞) (R : ℝ) (bd : ∀ x ∈ S, ‖fderiv ℝ f x‖ ≤ R) :
    H m (f '' S) = 0 := by
  let e : (E n × E m) ≃L[ℝ] E (n+m) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_prod]; simp)
  obtain ⟨u, _, hu, hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ) < 1)
  let F := fun (i : ℕ) (x : E m) => ENNReal.ofReal (J e (u i, fderiv ℝ f x))
  have meas (i : ℕ) : Measurable (F i) :=
    ((jc e).measurable.comp (measurable_const.prodMk (measurable_fderiv ℝ f))).ennreal_ofReal
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_closedBall (0 : E m →L[ℝ] E n) R)
    ).exists_bound_of_continuousOn (jc e).continuousOn
  have bound (i : ℕ) : F i ≤ᵐ[(euclideanVolume m).restrict S] fun _ => ENNReal.ofReal C := by
    filter_upwards [ae_restrict_mem hs] with x hx
    apply ENNReal.ofReal_le_ofReal
    exact (le_abs_self _).trans (hC (u i, fderiv ℝ f x)
      ⟨Ioo_subset_Icc_self (hu i), Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]; exact bd x hx)⟩)
  have lim : ∀ᵐ x ∂(euclideanVolume m).restrict S, Tendsto (fun i => F i x) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem hs] with x hx
    have h := ENNReal.tendsto_ofReal (((jc e).tendsto (0, fderiv ℝ f x)).comp
      (hlim.prodMk_nhds tendsto_const_nhds))
    rw [jzero e _ (sing x hx), ENNReal.ofReal_zero] at h
    exact h
  have ht := tendsto_lintegral_of_dominated_convergence (μ := (euclideanVolume m).restrict S)
    (f := fun _ => 0) (fun _ => ENNReal.ofReal C) meas bound
    (by rw [setLIntegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) lim
  rw [lintegral_zero] at ht
  let P := (ContinuousLinearMap.fst ℝ (E n) (E m)).comp e.symm.toContinuousLinearMap
  have hmul := ENNReal.Tendsto.const_mul (a := (↑‖P‖₊ : ℝ≥0∞) ^ (m : ℝ)) ht
    (Or.inr (by rw [ENNReal.rpow_natCast]; exact ENNReal.pow_ne_top ENNReal.coe_ne_top))
  rw [mul_zero] at hmul
  apply le_zero_iff.mp
  apply ge_of_tendsto' hmul
  intro i
  have pr : P '' (G e f (u i) '' S) = f '' S := by
    rw [image_image]
    apply image_congr
    intro x _
    change (e.symm (e (f x, u i • x))).1 = f x
    rw [e.symm_apply_apply]
  rw [← pr, ← graph_mass e hm hU hf hs sub (hu i).1]
  exact H_image_le_lipschitz P.lipschitzWith.lipschitzOnWith (Nat.cast_nonneg m)

end Critical

theorem criticalImage : CriticalImageSpec.criticalImage := by
  intro m n hm _ U f hU hf
  let B := U ∩ {x | DifferentiableAt ℝ f x}
  let T := B \ {x | Injective (fderiv ℝ f x)}
  obtain ⟨hb, hd⟩ := borel_derivative hU hf
  have mt : MeasurableSet T :=
    hb.diff (ContinuousLinearMap.isOpen_injective.measurableSet.preimage hd)
  let S := fun i : ℕ => (T ∩ {x | ‖fderiv ℝ f x‖ ≤ (i : ℝ)}) ∩
    spanningSets (euclideanVolume m) i
  have cover : T ⊆ ⋃ i, S i := by
    intro x hx
    obtain ⟨i, hi⟩ := exists_nat_ge ‖fderiv ℝ f x‖
    have h : x ∈ ⋃ j, spanningSets (euclideanVolume m) j := by
      rw [iUnion_spanningSets]; trivial
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨max i j, ⟨hx, hi.trans (Nat.cast_le.mpr (le_max_left _ _))⟩,
      spanningSets_mono (le_max_right i j) hj⟩
  have hz : H m (f '' T) = 0 := by
    apply measure_mono_null (image_mono (f := f) cover)
    rw [image_iUnion]
    apply measure_iUnion_null
    intro i
    exact Critical.patch hm hU hf
      ((mt.inter (measurableSet_le hd.norm measurable_const)).inter
        (measurableSet_spanningSets _ i))
      (fun _ hx => hx.1.1.1) (fun _ hx => hx.1.1.2)
      ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top _ i)).ne
      i (fun _ hx => hx.1.2)
  have hn : euclideanVolume m (U \ B) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [(ae_restrict_iff' hU.measurableSet).mp (rademacherPart hU hf).1] with x hx
    exact fun h => h.2 ⟨h.1,hx h.1⟩
  have h0 := H_image_eq_zero_of_locallyLipschitzOn hf sdiff_subset hn
  apply measure_mono_null _ (measure_union_null h0 hz)
  rw [← image_union]
  apply image_mono
  intro x hx
  by_cases h : DifferentiableAt ℝ f x
  · exact Or.inr ⟨⟨hx.1,h⟩, fun hi => hx.2 ⟨h,hi⟩⟩
  · exact Or.inl ⟨hx.1, fun hb => h hb.2⟩

end A056
