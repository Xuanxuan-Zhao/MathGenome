import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BundleOverlapTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LocalizedSobolevPullback
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
open MeasureTheory TopologicalSpace Set Filter ExpandedFA.Sobolev
open Specs.ExpandedFA.Sobolev.WeakDerivativeSpaces
open IndexGeometry.GEO12.Sobolev
open scoped ENNReal Topology Manifold ContDiff
namespace IndexGeometry.GEO12.Support.BundleOverlapTransport
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}

private def region (a : M) (V : Set M) := chart a '' (V ∩ M.model.interior M)

private theorem region_open {a : M} {V : Set M} (ho : IsOpen V)
    (hs : V ⊆ (chart a).source) : IsOpen (region a V) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  have ht : chart a x ∈ interior (chart a).target :=
    (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := M.model) (n := ∞)
      (by simp) (chart_mem_atlas _ a) (by rw [← extChartAt_source M.model]; exact hs hx.1)).mp hx.2
  apply extChartAt_image_nhds_mem_nhds_of_mem_interior_range (hs hx.1)
    (interior_mono (extChartAt_target_subset_range a) ht)
  exact (ho.inter (ModelWithCorners.isOpen_interior (n := ∞) (by simp))).mem_nhds hx

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem inChart {a : M} {O : Set M} (hs : O ⊆ (chart a).source)
    {g : M → F} (hg : ContMDiffOn M.model 𝓘(ℝ,F) ∞ g O) :
    ContDiffOn ℝ ∞ (g ∘ (chart a).symm) (chart a '' O) := by
  apply contMDiffOn_iff_contDiffOn.mp
  refine hg.comp ((contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).mono ?_) ?_
  · rintro _ ⟨x,hx,rfl⟩
    exact (chart a).map_source (hs hx)
  · rintro _ ⟨x,hx,rfl⟩
    rw [mem_preimage, (chart a).left_inv (hs hx)]
    exact hx

private theorem bounds {a : M} {O V : Set M} (ho : IsOpen O) (hs : O ⊆ (chart a).source)
    (hv : IsOpen V) (hc : IsCompact (closure V)) (hvo : closure V ⊆ O)
    {g : X M → F} (hg : ContDiffOn ℝ ∞ g (chart a '' O))
    (q : (X M →L[ℝ] F) → ℝ) (hq : Continuous q) :
    ∃ A B : ℝ, (∀ y ∈ region a V, ‖g y‖ ≤ A) ∧
      (∀ y ∈ region a V, q (fderiv ℝ g y) ≤ B) := by
  have hu : UniqueDiffOn ℝ (chart a '' O) := by
    rintro _ ⟨x,hx,rfl⟩
    apply (uniqueDiffOn_extChartAt_target a _ ((chart a).map_source (hs hx))).mono_nhds
    apply nhdsWithin_le_iff.mpr
    have hm := continuousAt_extChartAt_symm' (hs hx)
    have hx' : (chart a).symm (chart a x) ∈ O := by rw [(chart a).left_inv (hs hx)]; exact hx
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hm.preimage_mem_nhds (ho.mem_nhds hx'))] with y hy hy'
    exact ⟨_,hy',(chart a).right_inv hy⟩
  have hcomp := hc.image_of_continuousOn ((continuousOn_extChartAt a).mono (hvo.trans hs))
  have sub : region a V ⊆ chart a '' closure V := image_mono (inter_subset_left.trans subset_closure)
  have hsub := sub.trans (image_mono hvo)
  have hopen := region_open hv ((subset_closure.trans hvo).trans hs)
  obtain ⟨A,hA⟩ := hcomp.exists_bound_of_continuousOn (hg.continuousOn.mono (image_mono hvo))
  obtain ⟨B,hB⟩ := hcomp.bddAbove_image
    ((hq.comp_continuousOn (hg.continuousOn_fderivWithin hu (by simp))).mono (image_mono hvo))
  refine ⟨A,B,fun y hy => hA y (sub hy), fun y hy => ?_⟩
  rw [← fderivWithin_of_mem_nhds (mem_of_superset (hopen.mem_nhds hy) hsub)]
  exact hB (mem_image_of_mem _ (sub hy))

private theorem map_bound {U W : Set (X M)} (hu : MeasurableSet U) (hw : IsOpen W)
    {Φ Ψ : X M → X M} (hm : AEMeasurable Φ (volume.restrict U))
    (hΨ : ContDiffOn ℝ ∞ Ψ W) (hmap : MapsTo Φ U W) (hinv : LeftInvOn Ψ Φ U)
    {J : ℝ} (hj : ∀ y ∈ W, |(fderiv ℝ Ψ y).det| ≤ J) :
    Measure.map Φ (volume.restrict U) ≤ ENNReal.ofReal J • volume := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.map_apply_of_aemeasurable hm hs, Measure.restrict_apply' hu,
    Measure.smul_apply, smul_eq_mul]
  have ht := hs.inter hw.measurableSet
  calc
    _ ≤ volume (Ψ '' (s ∩ W)) := by
      apply measure_mono
      intro x hx
      exact ⟨Φ x, ⟨hx.1,hmap hx.2⟩,hinv hx.2⟩
    _ ≤ ∫⁻ y in s ∩ W, ENNReal.ofReal |(fderiv ℝ Ψ y).det| :=
      addHaar_image_le_lintegral_abs_det_fderiv volume ht (fun y hy =>
        ((hΨ.contDiffAt (hw.mem_nhds hy.2)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    _ ≤ ∫⁻ _y in s ∩ W, ENNReal.ofReal J :=
      setLIntegral_mono' ht (fun y hy => ENNReal.ofReal_le_ofReal (hj y hy.2))
    _ ≤ _ := by
      rw [setLIntegral_const]
      exact mul_le_mul_of_nonneg_left (measure_mono inter_subset_left) (by simp)

private theorem transition {a b : M} {O : Set M}
    (ha : O ⊆ (chart a).source) (hb : O ⊆ (chart b).source) :
    ContDiffOn ℝ ∞ (chart b ∘ (chart a).symm) (chart a '' O) := by
  apply inChart ha
  rw [chart, extChartAt_source] at hb
  exact contMDiffOn_extChartAt.mono hb

private theorem coeffSmooth {a b : M} {O : Set M}
    (ha : O ⊆ patch E a) (hb : O ⊆ patch E b)
    {ρ χ : M → ℝ} (hr : ScalarOn M univ ρ) (hc : ScalarOn M univ χ)
    (i k : Fin E.rank) :
    ContDiffOn ℝ ∞ ((fun x => (ρ x : K) * (χ x : K) *
      E.coord a x ((E.coord b x).symm (Pi.single k 1)) i) ∘ (chart a).symm) (chart a '' O) := by
  apply inChart (fun _ h => (ha h).1)
  have cast {f : M → ℝ} (hf : ScalarOn M univ f) :
      ContMDiffOn M.model 𝓘(ℝ,K) ∞ (fun x => (f x : K)) O :=
    ((RCLike.ofRealCLM (K := K)).contDiff.contMDiff.comp
      (contMDiffOn_univ.mp hf)).contMDiffOn
  have ht := (E.transition a b (Pi.single k 1) i).mono
    (show O ⊆ E.patch a ∩ E.patch b from fun _ h => ⟨(ha h).2,(hb h).2⟩)
  have mul : ContDiff ℝ ∞ (fun z : K × K => z.1 * z.2) := contDiff_fst.mul contDiff_snd
  have hprod := mul.contMDiff.comp_contMDiffOn ((cast hr).prodMk_space (cast hc))
  exact mul.contMDiff.comp_contMDiffOn (hprod.prodMk_space ht)

private theorem outside {a : M} {V : Set M} {ρ χ : M → ℝ}
    (hs : tsupport ρ ∩ tsupport χ ⊆ V) (t : M → K)
    (y : X M) (hy : y ∈ chart a '' ((chart a).source ∩ M.model.interior M))
    (h : y ∉ region a V) :
    ∀ᶠ z in 𝓝 y, ((fun x => (ρ x : K) * (χ x : K) * t x) ∘ (chart a).symm) z = 0 := by
  obtain ⟨x,hx,rfl⟩ := hy
  have hn : x ∈ (tsupport ρ ∩ tsupport χ)ᶜ := fun hx' => h ⟨x,⟨hs hx',hx.2⟩,rfl⟩
  have hm := (continuousAt_extChartAt_symm' hx.1).preimage_mem_nhds
    (((isClosed_tsupport ρ).inter (isClosed_tsupport χ)).isOpen_compl.mem_nhds
      (show (chart a).symm (chart a x) ∈ (tsupport ρ ∩ tsupport χ)ᶜ by
        rw [(chart a).left_inv hx.1]; exact hn))
  filter_upwards [hm] with z hz
  have hn' : ¬ ((chart a).symm z ∈ tsupport ρ ∧ (chart a).symm z ∈ tsupport χ) := hz
  rcases not_and_or.mp hn' with h1|h2
  · simp only [Function.comp_apply, image_eq_zero_of_notMem_tsupport h1, RCLike.ofReal_zero, zero_mul]
  · simp only [Function.comp_apply, image_eq_zero_of_notMem_tsupport h2, RCLike.ofReal_zero, zero_mul, mul_zero]

theorem bundleOverlapTransport :
    Specs.IndexGeometry.GEO12.Support.BundleOverlapTransport.bundleOverlapTransport := by
  intro M compact K inst E P b k χ hχ hs j i D hD p fact hp
  let a := P.center j
  let O := patch E a ∩ patch E b
  have ho : IsOpen O :=
    ((isOpen_extChartAt_source a).inter (E.opened a)).inter
      ((isOpen_extChartAt_source b).inter (E.opened b))
  have hsupport : tsupport (P.cut j) ∩ tsupport χ ⊆ O :=
    fun _ h => ⟨P.subordinate j h.1,hs h.2⟩
  obtain ⟨V,hv,hsv,hvo,hc⟩ := exists_open_between_and_isCompact_closure
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact ho hsupport
  have sub := subset_closure.trans hvo
  have ha : O ⊆ (chart a).source := fun _ h => h.1.1
  have hb : O ⊆ (chart b).source := fun _ h => h.2.1
  let U : Opens (X M) := ⟨region a V,region_open hv (sub.trans ha)⟩
  have hud : U ≤ D := by
    change region a V ⊆ (D : Set (X M))
    rw [hD]
    exact image_mono fun _ h => ⟨(sub h.1).1,mem_univ _,h.2⟩
  have hua : (U : Set (X M)) ⊆ chart a '' O := image_mono (inter_subset_left.trans sub)
  have hwb : region b V ⊆ chart b '' O := image_mono (inter_subset_left.trans sub)
  let t := fun x => E.coord a x ((E.coord b x).symm (Pi.single k 1)) i
  let g := (fun x => (P.cut j x : K) * (χ x : K) * t x) ∘ (chart a).symm
  have hg : ContDiffOn ℝ ∞ g (chart a '' O) :=
    coeffSmooth inter_subset_left inter_subset_right (P.smooth j) hχ i k
  have hz (y : X M) (hy : y ∈ D) (hy' : y ∉ U) : ∀ᶠ z in 𝓝 y, g z = 0 := by
    apply outside hsv t y _ hy'
    change y ∈ (D : Set (X M)) at hy
    rw [hD] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨x,⟨hx.1.1,hx.2.2⟩,rfl⟩
  have hgd : ContDiffOn ℝ ∞ g D := by
    intro y hy
    apply ContDiffAt.contDiffWithinAt
    by_cases h : y ∈ U
    · exact hg.contDiffAt (mem_of_superset (U.isOpen.mem_nhds h) hua)
    · exact (contDiffAt_const (c := (0 : K))).congr_of_eventuallyEq (hz y hy h)
  let Φ := chart b ∘ (chart a).symm
  let Ψ := chart a ∘ (chart b).symm
  have hΦ := transition ha hb
  have hΨ := transition hb ha
  obtain ⟨A,B,hA,hB⟩ := bounds ho ha hv hc hvo hg (fun L => ‖L‖) continuous_norm
  obtain ⟨_,C,_,hC⟩ := bounds ho ha hv hc hvo hΦ (fun L => ‖L‖) continuous_norm
  obtain ⟨_,J,_,hJ⟩ := bounds ho hb hv hc hvo hΨ
    (fun L => max ‖L‖ |L.det|) (continuous_norm.max ContinuousLinearMap.continuous_det.abs)
  have hm : AEMeasurable Φ (volume.restrict (U : Set (X M))) :=
    (hΦ.mono hua).continuousOn.aemeasurable U.isOpen.measurableSet
  have hm' : Measure.map Φ (volume.restrict (U : Set (X M))) ≤ ENNReal.ofReal J • volume := by
    refine map_bound U.isOpen.measurableSet (region_open hv (sub.trans hb)) hm (hΨ.mono hwb)
      ?_ ?_ (fun y hy => (le_max_right _ _).trans (hJ y hy))
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx,by simp only [Φ,Function.comp_apply,(chart a).left_inv (ha (sub hx.1))]⟩
    · rintro _ ⟨x,hx,rfl⟩
      simp only [Φ,Function.comp_apply,(chart a).left_inv (ha (sub hx.1)),
        (chart b).left_inv (hb (sub hx.1))]
  obtain ⟨T,hT⟩ := LocalizedSobolevPullback.localizedPullback (K := K) hp D U hud g Φ
    hgd (hΦ.mono hua) (fun y hy hy' => (hz y hy hy').filter_mono nhdsWithin_le_nhds)
    A B C hA hB hC _ ENNReal.ofReal_ne_top hm hm'
  refine ⟨T,fun u f hf hu => (hT u f hf hu).trans (Eventually.of_forall fun y => ?_)⟩
  simp only [component,g,t,a,Φ,Function.comp_apply,map_smul,Pi.smul_apply,smul_eq_mul]
  ring

end IndexGeometry.GEO12.Support.BundleOverlapTransport
