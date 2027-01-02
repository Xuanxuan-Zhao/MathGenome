import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EnergyDensity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CornerDensity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftBundleGeometry

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter
namespace IndexGeometry.GEO12.EnergyDensity
open CompactProduct LiftBundleGeometry Sobolev.Scale
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

local instance meas (M : Manifold) : MeasurableSpace M := borel M
local instance bor (M : Manifold) : BorelSpace M := ⟨rfl⟩

variable {d : BundleData} (c : Corners d)
def localMeasure (i : Fin d.P.n) : Measure d.M :=
  Measure.map (d.Z.enter i) ((c.a.μ.μ.restrict (d.P.U i)).prod c.b.μ.μ)

open D01_02.Density (preimageOn measurableImage weight)

def sliceSet (i : Fin d.P.n) (s : Set d.M) :=
  d.Z.enter i ⁻¹' s ∩ (d.P.U i ×ˢ (univ : Set d.F))

lemma slice_meas (i : Fin d.P.n) {s : Set d.M} (hs : MeasurableSet s) :
    MeasurableSet (sliceSet i s) :=
  preimageOn (Results.enter_smooth d.Z i).continuousOn
    ((d.P.opened i).measurableSet.prod MeasurableSet.univ) hs

lemma local_apply (i : Fin d.P.n) {s : Set d.M} (hs : MeasurableSet s) :
    localMeasure c i s = (c.a.μ.μ.prod c.b.μ.μ) (sliceSet i s) := by
  let _ := LiftAveraging.finite_density d.hX c.a.μ
  let _ := LiftAveraging.finite_density d.hF c.b.μ
  have hm := (d.P.opened i).measurableSet.prod (MeasurableSet.univ : MeasurableSet (univ : Set d.F))
  unfold localMeasure
  rw [Measure.restrict_prod_eq_prod_univ, Measure.map_apply_of_aemeasurable
    ((Results.enter_smooth d.Z i).continuousOn.aemeasurable hm) hs, Measure.restrict_apply' hm]
  rfl

lemma overlap (hc : ProductCorners.Compatible c) (i j : Fin d.P.n) {s : Set d.M}
    (hs : MeasurableSet s) (hi : s ⊆ d.Z.region i) (hj : s ⊆ d.Z.region j) :
    localMeasure c i s = localMeasure c j s := by
  let _ := LiftAveraging.finite_density d.hF c.b.μ
  rw [local_apply c i hs, local_apply c j hs, Measure.prod_apply (slice_meas i hs),
    Measure.prod_apply (slice_meas j hs)]
  apply lintegral_congr
  intro x
  have mem (k : Fin d.P.n) (y : d.F) (hy : (x,y) ∈ sliceSet k s) :
      x ∈ d.P.U i ∩ d.P.U j := by
    rw [← Results.enter_base d.Z k x hy.2.1 y]
    exact ⟨hi hy.1, hj hy.1⟩
  by_cases hx : x ∈ d.P.U i ∩ d.P.U j
  · let g := d.P.gauge i (d.P.sec j x)
    have eq : Prod.mk x ⁻¹' sliceSet j s = d.r.act g ⁻¹' (Prod.mk x ⁻¹' sliceSet i s) := by
      ext y
      have he : d.Z.enter i (x,d.r.act g y) = d.Z.enter j (x,y) := by
        rw [← (Results.changes d.Z i j).2 x hx y]
        apply Results.enter_leave
        change d.Z.base _ ∈ d.P.U i
        rw [Results.enter_base d.Z j x hx.2 y]
        exact hx.1
      simp only [sliceSet, mem_preimage, mem_inter_iff, mem_prod, hx.1, hx.2,
        mem_univ, and_true, he]
    rw [eq]
    exact ((hc.1.2 g).measure_preimage (s := Prod.mk x ⁻¹' sliceSet i s)
      (((slice_meas i hs).preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet)).symm
  · have empty (k : Fin d.P.n) : Prod.mk x ⁻¹' sliceSet k s = ∅ :=
      eq_empty_of_forall_notMem fun y hy => hx (mem k y hy)
    rw [empty, empty]

open Sobolev (chart rho X)
def idx (d : BundleData) : Fin d.M.dim ≃ Fin d.X.dim ⊕ Fin d.F.dim :=
  (finCongr d.Z.dim).trans finSumFinEquiv.symm

def split (d : BundleData) : X d.M ≃L[ℝ] X d.X × X d.F :=
  ((LinearEquiv.piCongrLeft ℝ (fun _ => ℝ) (idx d)).trans
    (LinearEquiv.sumPiEquivProdPi ℝ _ _ (fun _ => ℝ))).toContinuousLinearEquiv

lemma split_volume (d : BundleData) : MeasurePreserving (split d) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ => ℝ)).comp
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) (idx d))

variable {M : Manifold}
lemma weight_meas (h : Closed M) (δ : PositiveDensity M) (a : M) :
    AEMeasurable (weight δ a) (volume.restrict (chart a).target) :=
  ((rho_smooth δ a).continuousOn.comp (continuousOn_extChartAt_symm a)
    (chart a).symm.mapsTo).aemeasurable (openTarget h a).measurableSet |>.ennreal_ofReal

def coords (a : d.X) (b : d.F) := Prod.map (chart a) (chart b)
def wt (a : d.X) (b : d.F) (z : X d.X × X d.F) :=
  weight c.a.δ a z.1 * weight c.b.δ b z.2

lemma prod_formula (a : d.X) (b : d.F) (s : Set (d.X × d.F)) (hs : MeasurableSet s)
    (ha : s ⊆ (chart a).source ×ˢ (chart b).source) :
    (c.a.μ.μ.prod c.b.μ.μ) s = ∫⁻ z in coords (d := d) a b '' s, wt c a b z := by
  let _ := LiftAveraging.finite_density d.hX c.a.μ
  let _ := LiftAveraging.finite_density d.hF c.b.μ
  let e := (chart a).prod (chart b)
  have hc := ((isOpen_extChartAt_source (I := d.X.model) a).measurableSet.prod
    (isOpen_extChartAt_source (I := d.F.model) b).measurableSet)
  have ht := (openTarget d.hX a).measurableSet.prod (openTarget d.hF b).measurableSet
  have hi : MeasurableSet (e '' s) := by
    rw [← show e.symm ⁻¹' s ∩ e.target = e '' s from by
      ext y
      constructor
      · exact fun h => ⟨_,h.1,e.right_inv h.2⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨show e.symm (e x) ∈ s by rw [e.left_inv (ha hx)]; exact hx,e.map_source (ha hx)⟩]
    exact preimageOn ((continuousOn_extChartAt_symm a).prodMap
      (continuousOn_extChartAt_symm b)) ht hs
  have he : e ⁻¹' (e '' s) ∩ e.source = s := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,ey⟩,hx⟩
      exact e.injOn (ha hy) hx ey ▸ hy
    · exact fun hx => ⟨mem_image_of_mem _ hx,ha hx⟩
  have eq := Measure.map_prod_map_of_aemeasurable
    (c.a.μ.μ.restrict (chart a).source) (c.b.μ.μ.restrict (chart b).source)
    ((continuousOn_extChartAt a).aemeasurable (isOpen_extChartAt_source a).measurableSet)
    ((continuousOn_extChartAt b).aemeasurable (isOpen_extChartAt_source b).measurableSet)
  rw [c.a.μ.formula, c.b.μ.formula] at eq
  erw [prod_withDensity₀ (weight_meas d.hX c.a.δ a)
    (weight_meas d.hF c.b.δ b), Measure.prod_restrict, Measure.prod_restrict] at eq
  have E := congrArg (fun ν : Measure (X d.X × X d.F) => ν (e '' s)) eq.symm
  change Measure.map e ((c.a.μ.μ.prod c.b.μ.μ).restrict e.source) (e '' s) =
    ((volume.restrict e.target).withDensity (wt c a b)) (e '' s) at E
  have ce : ContinuousOn e e.source :=
    (continuousOn_extChartAt a).prodMap (continuousOn_extChartAt b)
  erw [Measure.map_apply_of_aemeasurable (ce.aemeasurable hc) hi, Measure.restrict_apply' hc,
    he, withDensity_apply _ hi, Measure.restrict_restrict_of_subset
     ((e.mapsTo.mono_left ha).image_subset)] at E
  exact E

lemma total_closed (d : BundleData) : Closed d.M := Results.closed d.Z d.hX d.hF

structure Patch (d : BundleData) where
  i : Fin d.P.n
  a : d.X
  b : d.F
  u : d.M

namespace Patch
variable (p : Patch d)
def U := (chart p.u).source ∩ (d.Z.region p.i ∩
  d.Z.leave p.i ⁻¹' ((chart p.a).source ×ˢ (chart p.b).source))
lemma opened : IsOpen p.U :=
  (isOpen_extChartAt_source _).inter ((Results.leave_smooth d.Z p.i).continuousOn.isOpen_inter_preimage
    (Results.region_open d.Z p.i)
    ((isOpen_extChartAt_source _).prod (isOpen_extChartAt_source _)))

def toProd := coords (d := d) p.a p.b ∘ d.Z.leave p.i
def fromProd := d.Z.enter p.i ∘ Prod.map (chart p.a).symm (chart p.b).symm
def f := (split d).symm ∘ p.toProd ∘ (chart p.u).symm
def g := chart p.u ∘ p.fromProd ∘ split d
variable {m : d.M}
lemma inv (hm : m ∈ p.U) : p.fromProd (p.toProd m) = m := by
  exact (congrArg (d.Z.enter p.i) (((chart p.a).prod (chart p.b)).left_inv hm.2.2)).trans
    (Results.enter_leave d.Z p.i m hm.2.1)

lemma at_chart (hm : m ∈ p.U) :
    p.f (chart p.u m) = (split d).symm (p.toProd m) := by
  simp only [f, Function.comp_apply, (chart p.u).left_inv hm.1]

lemma smooth (hm : m ∈ p.U) : ContDiffAt ℝ ∞ p.f (chart p.u m) := by
  have hl := (Results.leave_smooth d.Z p.i).contMDiffAt
    ((Results.region_open d.Z p.i).mem_nhds hm.2.1)
  have ht : ContMDiffAt d.M.model 𝓘(ℝ,X d.X × X d.F) ∞ p.toProd m :=
    ((SymbolRules.chartSmooth hm.2.2.1).comp m hl.fst).prodMk_space
      ((SymbolRules.chartSmooth hm.2.2.2).comp m hl.snd)
  apply (split d).symm.contDiff.contDiffAt.comp
  apply ContMDiffAt.contDiffAt
  exact (show ContMDiffAt d.M.model 𝓘(ℝ,X d.X × X d.F) ∞ p.toProd
    ((chart p.u).symm (chart p.u m)) by rw [(chart p.u).left_inv hm.1]; exact ht).comp _
      (CornerDensity.back (total_closed d) p.u ((chart p.u).map_source hm.1))

lemma smooth_inv (hm : m ∈ p.U) : ContDiffAt ℝ ∞ p.g (p.f (chart p.u m)) := by
  have hs := (split d).contDiff.contDiffAt (x := p.f (chart p.u m)) (n := ∞)
  have eq : split d (p.f (chart p.u m)) = p.toProd m := by
    rw [p.at_chart hm, ContinuousLinearEquiv.apply_symm_apply]
  have ha := (CornerDensity.back d.hX p.a ((chart p.a).map_source hm.2.2.1))
  have hb := (CornerDensity.back d.hF p.b ((chart p.b).map_source hm.2.2.2))
  have ht : ContMDiffAt 𝓘(ℝ,X d.X × X d.F) (d.X.model.prod d.F.model) ∞
      (Prod.map (chart p.a).symm (chart p.b).symm) (p.toProd m) :=
    (ContMDiffAt.comp (p.toProd m) (f := Prod.fst) ha contDiffAt_fst.contMDiffAt).prodMk
      (ContMDiffAt.comp (p.toProd m) (f := Prod.snd) hb contDiffAt_snd.contMDiffAt)
  have hl : ContMDiffAt 𝓘(ℝ,X d.X × X d.F) d.M.model ∞ p.fromProd (p.toProd m) := by
    refine ContMDiffAt.comp _ ?_ ht
    have he : Prod.map (chart p.a).symm (chart p.b).symm (p.toProd m) = d.Z.leave p.i m :=
      ((chart p.a).prod (chart p.b)).left_inv hm.2.2
    rw [he]
    exact (Results.enter_smooth d.Z p.i).contMDiffAt
      (((d.P.opened p.i).prod isOpen_univ).mem_nhds ⟨hm.2.1,trivial⟩)
  have h := (show ContMDiffAt d.M.model 𝓘(ℝ,X d.M) ∞ (chart p.u)
      (p.fromProd (p.toProd m)) by rw [p.inv hm]; exact SymbolRules.chartSmooth hm.1).comp _ hl
  change ContDiffAt ℝ ∞ ((chart p.u ∘ p.fromProd) ∘ split d) _
  refine ContDiffAt.comp _ ?_ hs
  rw [eq]
  exact h.contDiffAt

lemma nonzero (hm : m ∈ p.U) :
    (fderiv ℝ p.f (chart p.u m)).toLinearMap.det ≠ 0 := by
  have ht := (chart p.u).map_source hm.1
  have he : p.g ∘ p.f =ᶠ[𝓝 (chart p.u m)] id := by
    have h := (CornerDensity.back (total_closed d) p.u ht).continuousAt
    have hmem : (chart p.u).symm (chart p.u m) ∈ p.U := by
      rwa [(chart p.u).left_inv hm.1]
    filter_upwards [h.preimage_mem_nhds (p.opened.mem_nhds hmem),
      (openTarget (total_closed d) p.u).mem_nhds ht] with t h1 h2
    change p.g (p.f t) = t
    simp only [g, f, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply,
      p.inv h1, (chart p.u).right_inv h2]
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((p.smooth_inv hm).differentiableAt (by simp))
    ((p.smooth hm).differentiableAt (by simp)), fderiv_id] at hd
  have hj := congrArg (fun A : X d.M →L[ℝ] X d.M => A.toLinearMap.det) hd
  change LinearMap.det ((fderiv ℝ p.g _).toLinearMap.comp
    (fderiv ℝ p.f (chart p.u m)).toLinearMap) = LinearMap.det (LinearMap.id : X d.M →ₗ[ℝ] X d.M) at hj
  rw [LinearMap.det_comp, LinearMap.det_id] at hj
  exact right_ne_zero_of_mul (hj ▸ one_ne_zero : _ ≠ (0 : ℝ))

def coeff (m : d.M) :=
  |(fderiv ℝ p.f (chart p.u m)).toLinearMap.det| *
    (rho c.a.δ p.a (d.Z.leave p.i m).1 * rho c.b.δ p.b (d.Z.leave p.i m).2)

lemma coeff_pos (hm : m ∈ p.U) : 0 < p.coeff c m :=
  mul_pos (abs_pos.mpr (p.nonzero hm))
    (mul_pos (rho_pos _ _ hm.2.2.1) (rho_pos _ _ hm.2.2.2))

lemma coeff_smooth (hm : m ∈ p.U) :
    ContMDiffAt d.M.model 𝓘(ℝ,ℝ) ∞ (p.coeff c) m := by
  have hl := (Results.leave_smooth d.Z p.i).contMDiffAt
    ((Results.region_open d.Z p.i).mem_nhds hm.2.1)
  have ha := (rho_smooth c.a.δ p.a).contMDiffAt ((isOpen_extChartAt_source _).mem_nhds hm.2.2.1)
  have hb := (rho_smooth c.b.δ p.b).contMDiffAt ((isOpen_extChartAt_source _).mem_nhds hm.2.2.2)
  have hd := (CornerDensity.detSmooth d.M).contDiffAt.comp (chart p.u m)
    ((p.smooth hm).fderiv_right (m := ∞) (by simp))
  exact (((hd.abs (p.nonzero hm)).contMDiffAt.comp m (SymbolRules.chartSmooth hm.1))).mul
    ((ha.comp m hl.fst).mul (hb.comp m hl.snd))

lemma leave_enter (z : d.X × d.F) (hz : z.1 ∈ d.P.U p.i) :
    d.Z.leave p.i (d.Z.enter p.i z) = z := by
  obtain ⟨e,hs,_,hf,hg⟩ := Results.charts d.Z p.i
  rw [← hg, ← hf]
  exact e.left_inv (by rw [hs]; exact ⟨hz,trivial⟩)

lemma formula {s : Set d.M} (hs : MeasurableSet s) (hu : s ⊆ p.U) :
    localMeasure c p.i s = ∫⁻ t in chart p.u '' s,
      ENNReal.ofReal (p.coeff c ((chart p.u).symm t)) := by
  have hsub : sliceSet p.i s ⊆ (chart p.a).source ×ˢ (chart p.b).source := by
    intro z hz
    have h : d.Z.leave p.i (d.Z.enter p.i z) ∈ (chart p.a).source ×ˢ (chart p.b).source :=
      (hu hz.1).2.2
    rwa [p.leave_enter z hz.2.1] at h
  have he : coords (d := d) p.a p.b '' sliceSet p.i s =
      split d '' (p.f '' (chart p.u '' s)) := by
    ext z
    constructor
    · rintro ⟨v,hv,rfl⟩
      refine ⟨_,mem_image_of_mem p.f (mem_image_of_mem (chart p.u) (show d.Z.enter p.i v ∈ s from hv.1)),?_⟩
      rw [p.at_chart (hu hv.1), ContinuousLinearEquiv.apply_symm_apply]
      exact congrArg (coords (d := d) p.a p.b) (p.leave_enter v hv.2.1)
    · rintro ⟨_,⟨_,⟨m,hm,rfl⟩,rfl⟩,rfl⟩
      rw [p.at_chart (hu hm), ContinuousLinearEquiv.apply_symm_apply]
      refine ⟨d.Z.leave p.i m, ⟨?_,(hu hm).2.1,trivial⟩,rfl⟩
      change d.Z.enter p.i (d.Z.leave p.i m) ∈ s
      rwa [Results.enter_leave d.Z p.i m (hu hm).2.1]
  have hi : InjOn p.f (chart p.u '' s) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    rw [p.at_chart (hu hx),p.at_chart (hu hy)] at h
    have H := congrArg p.fromProd ((split d).symm.injective h)
    rw [p.inv (hu hx),p.inv (hu hy)] at H
    rw [H]
  have hd : ∀ t ∈ chart p.u '' s, HasFDerivWithinAt p.f (fderiv ℝ p.f t) (chart p.u '' s) t := by
    rintro _ ⟨m,hm,rfl⟩
    exact ((p.smooth (hu hm)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have ht := measurableImage (openTarget (total_closed d)) p.u s hs (fun _ h => (hu h).1)
  rw [local_apply c p.i hs, prod_formula c p.a p.b _ (slice_meas _ hs) hsub, he,
    ← (split_volume d).setLIntegral_comp_emb (split d).toHomeomorph.measurableEmbedding,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ht hd hi]
  apply setLIntegral_congr_fun ht
  rintro _ ⟨m,hm,rfl⟩
  dsimp only
  rw [p.at_chart (hu hm), ContinuousLinearEquiv.apply_symm_apply, (chart p.u).left_inv (hu hm).1]
  unfold coeff wt D01_02.Density.weight
  change _ * (ENNReal.ofReal (rho c.a.δ p.a ((chart p.a).symm (chart p.a (d.Z.leave p.i m).1))) *
    ENNReal.ofReal (rho c.b.δ p.b ((chart p.b).symm (chart p.b (d.Z.leave p.i m).2)))) = _
  rw [(chart p.a).left_inv (hu hm).2.2.1, (chart p.b).left_inv (hu hm).2.2.2,
    ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul (rho_pos c.a.δ p.a (hu hm).2.2.1).le]

end Patch

section Reference
variable (hM : Closed M) (δ : PositiveDensity M) (ν : Sobolev.DensityMeasure δ)
include hM

lemma positive_open : Measure.IsOpenPosMeasure ν.μ := by
  constructor
  rintro U ho ⟨a,ha⟩ hz
  let s := U ∩ (chart a).source
  have hs : MeasurableSet s := ho.measurableSet.inter (isOpen_extChartAt_source a).measurableSet
  have h0 := measure_mono_null (show s ⊆ U from inter_subset_left) hz
  rw [CornerDensity.formula δ hM ν a s hs inter_subset_right] at h0
  have hi := measurableImage (openTarget hM) a s hs inter_subset_right
  have ha' : a ∈ s := ⟨ha,mem_extChartAt_source a⟩
  have ht := (chart a).map_source ha'.2
  have hn : chart a '' s ∈ 𝓝 (chart a a) := by
    rw [← D01_02.Density.imageSet a s inter_subset_right]
    have he : (chart a).symm (chart a a) ∈ s := by rwa [(chart a).left_inv ha'.2]
    exact inter_mem ((CornerDensity.back hM a ht).continuousAt.preimage_mem_nhds
      ((ho.inter (isOpen_extChartAt_source a)).mem_nhds he)) ((openTarget hM a).mem_nhds ht)
  have hsub : chart a '' s ⊆ (chart a).target :=
    ((chart a).mapsTo.mono_left inter_subset_right).image_subset
  have hw := (weight_meas hM δ a).mono_measure (Measure.restrict_mono hsub le_rfl)
  have he := (setLIntegral_eq_zero_iff' hi hw).mp h0
  apply (Measure.measure_pos_of_mem_nhds (μ := volume) hn).ne'
  apply measure_mono_null _ (ae_iff.mp he)
  intro y hy
  exact fun h => (ENNReal.ofReal_pos.mpr (rho_pos δ a
    ((chart a).map_target (hsub hy)))).ne' (h hy)

lemma weighted_formula (a : M) (s : Set M) (hs : MeasurableSet s)
    (ha : s ⊆ (chart a).source) (r : M → ℝ) (hr : ContinuousOn r s) :
    ∫⁻ m in s, ENNReal.ofReal (r m) ∂ν.μ =
    ∫⁻ t in chart a '' s, weight δ a t * ENNReal.ofReal (r ((chart a).symm t)) := by
  have hi := measurableImage (openTarget hM) a s hs ha
  have ht := ((chart a).mapsTo.mono_left ha).image_subset
  have hc := (isOpen_extChartAt_source (I := M.model) a).measurableSet
  have he : chart a ⁻¹' (chart a '' s) ∩ (chart a).source = s := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,ey⟩,hx⟩
      exact (chart a).injOn (ha hy) hx ey ▸ hy
    · exact fun hx => ⟨mem_image_of_mem _ hx,ha hx⟩
  have eq := congrArg (fun μ : Measure (X M) => μ.restrict (chart a '' s)) (ν.formula a)
  change (Measure.map (chart a) (ν.μ.restrict (chart a).source)).restrict (chart a '' s) =
    ((volume.restrict (chart a).target).withDensity (weight δ a)).restrict (chart a '' s) at eq
  erw [Measure.restrict_map_of_aemeasurable ((continuousOn_extChartAt a).aemeasurable hc) hi,
    Measure.restrict_restrict' hc, he, restrict_withDensity hi,
    Measure.restrict_restrict_of_subset ht] at eq
  have hm : MapsTo (chart a).symm (chart a '' s) s := by
    rintro _ ⟨x,hx,rfl⟩
    rwa [(chart a).left_inv (ha hx)]
  have hg : AEMeasurable (fun t => ENNReal.ofReal (r ((chart a).symm t)))
      (volume.restrict (chart a '' s)) :=
    ((hr.comp ((continuousOn_extChartAt_symm a).mono ht) hm).aemeasurable hi).ennreal_ofReal
  have hw := (weight_meas hM δ a).mono_measure (Measure.restrict_mono ht le_rfl)
  have hg' := hg.mono_ac (withDensity_absolutelyContinuous _ (weight δ a))
  rw [← eq] at hg'
  erw [← lintegral_withDensity_eq_lintegral_mul₀ hw hg, ← eq, lintegral_map' hg'
    (((continuousOn_extChartAt a).mono ha).aemeasurable hs)]
  apply setLIntegral_congr_fun hs
  intro x hx
  dsimp only
  rw [(chart a).left_inv (ha hx)]
end Reference

namespace Patch
variable (δ : PositiveDensity d.M) (p : Patch d)
def ratio (m : d.M) := p.coeff c m / rho δ p.u m

lemma ratio_pos {m : d.M} (hm : m ∈ p.U) : 0 < p.ratio c δ m :=
  div_pos (p.coeff_pos c hm) (rho_pos δ p.u hm.1)

lemma ratio_smooth {m : d.M} (hm : m ∈ p.U) :
    ContMDiffAt d.M.model 𝓘(ℝ,ℝ) ∞ (p.ratio c δ) m :=
  (p.coeff_smooth c hm).div₀ ((rho_smooth δ p.u).contMDiffAt
    ((isOpen_extChartAt_source _).mem_nhds hm.1)) (rho_pos δ p.u hm.1).ne'

lemma ratio_cont : ContinuousOn (p.ratio c δ) p.U :=
  fun _ h => (p.ratio_smooth c δ h).continuousAt.continuousWithinAt

lemma comparison (ν : Sobolev.DensityMeasure δ) {s : Set d.M}
    (hs : MeasurableSet s) (hu : s ⊆ p.U) :
    localMeasure c p.i s = ∫⁻ m in s, ENNReal.ofReal (p.ratio c δ m) ∂ν.μ := by
  rw [p.formula c hs hu, weighted_formula (total_closed d) δ ν p.u s hs
    (fun _ h => (hu h).1) _ ((p.ratio_cont c δ).mono hu)]
  apply setLIntegral_congr_fun (measurableImage (openTarget (total_closed d)) p.u s hs
    (fun _ h => (hu h).1))
  rintro _ ⟨m,hm,rfl⟩
  dsimp only [D01_02.Density.weight,ratio]
  have hp := rho_pos δ p.u (hu hm).1
  rw [(chart p.u).left_inv (hu hm).1, ← ENNReal.ofReal_mul hp.le,mul_div_cancel₀ _ hp.ne']

lemma agree (ν : Sobolev.DensityMeasure δ) (hc : ProductCorners.Compatible c)
    (q : Patch d) {m : d.M} (hp : m ∈ p.U) (hq : m ∈ q.U) :
    p.ratio c δ m = q.ratio c δ m := by
  let _ := positive_open (total_closed d) δ ν
  let _ := LiftAveraging.finite_density (total_closed d) ν
  have ho := p.opened.inter q.opened
  have h1 : ContinuousOn (fun x => ENNReal.ofReal (p.ratio c δ x)) (p.U ∩ q.U) :=
    ENNReal.continuous_ofReal.comp_continuousOn ((p.ratio_cont c δ).mono inter_subset_left)
  have h2 : ContinuousOn (fun x => ENNReal.ofReal (q.ratio c δ x)) (p.U ∩ q.U) :=
    ENNReal.continuous_ofReal.comp_continuousOn ((q.ratio_cont c δ).mono inter_subset_right)
  have he : (ν.μ.restrict (p.U ∩ q.U)).withDensity (fun x => ENNReal.ofReal (p.ratio c δ x)) =
      (ν.μ.restrict (p.U ∩ q.U)).withDensity (fun x => ENNReal.ofReal (q.ratio c δ x)) := by
    apply Measure.ext
    intro s hs
    have hs' := hs.inter ho.measurableSet
    have hp' : s ∩ (p.U ∩ q.U) ⊆ p.U := fun _ h => h.2.1
    have hq' : s ∩ (p.U ∩ q.U) ⊆ q.U := fun _ h => h.2.2
    rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs,
      ← p.comparison c δ ν hs' hp', ← q.comparison c δ ν hs' hq']
    exact overlap c hc p.i q.i hs' (fun _ h => (hp' h).2.1) (fun _ h => (hq' h).2.1)
  have ha := (withDensity_eq_iff_of_sigmaFinite (h1.aemeasurable ho.measurableSet)
    (h2.aemeasurable ho.measurableSet)).mp he
  exact (ENNReal.ofReal_eq_ofReal_iff (p.ratio_pos c δ hp).le (q.ratio_pos c δ hq).le).mp
    (Measure.eqOn_open_of_ae_eq ha ho h1 h2 ⟨hp,hq⟩)

lemma cover (m : d.M) : ∃ p : Patch d, m ∈ p.U := by
  obtain ⟨i,hi⟩ := Results.covers d.P (d.Z.base m)
  exact ⟨⟨i,(d.Z.leave i m).1,(d.Z.leave i m).2,m⟩,mem_extChartAt_source _,
    d.P.supp i hi,mem_extChartAt_source _,mem_extChartAt_source _⟩
end Patch

def scale (δ : PositiveDensity M) (r : M → ℝ) (hr : ∀ m, 0 < r m)
    (h : ContMDiff M.model 𝓘(ℝ,ℝ) ∞ r) : PositiveDensity M where
  value m b := r m * δ.value m b
  positive m b := mul_pos (hr m) (δ.positive m b)
  change m b e := by rw [δ.change m b e, mul_left_comm]
  smooth U ho b hb := h.contMDiffOn.mul (δ.smooth U ho b hb)

lemma local_support (i : Fin d.P.n) {s : Set d.M} (hs : MeasurableSet s) :
    localMeasure c i s = localMeasure c i (s ∩ d.Z.region i) := by
  rw [local_apply c i hs,local_apply c i (hs.inter (Results.region_open d.Z i).measurableSet)]
  have he : sliceSet i s = sliceSet i (s ∩ d.Z.region i) := by
    ext z
    constructor
    · rintro ⟨hz,ht⟩
      refine ⟨⟨hz,?_⟩,ht⟩
      change d.Z.base (d.Z.enter i (z.1,z.2)) ∈ d.P.U i
      rw [Results.enter_base d.Z i z.1 ht.1 z.2]
      exact ht.1
    · exact fun h => ⟨h.1.1,h.2⟩
  rw [he]

/-- The local Radon–Nikodym ratios are smooth and agree everywhere by positivity
of the reference measure on open sets. Scale its density by their common value. -/
theorem existsProduct : Spec.existsProduct := by
  intro d c hc
  have hM := total_closed d
  let _ := hM.1
  obtain ⟨g⟩ := OrderSymbolClass.metric_exists hM
  let δ := D01_02.Density.ofMetric g
  obtain ⟨ν⟩ := D01_02.Density.existsMeasure δ (openTarget hM)
    (fun ha hb => rho_change δ ha hb)
  choose P hP using (Patch.cover (d := d))
  let r := fun m : d.M => (P m).ratio c δ m
  have he (p : Patch d) (m : d.M) (hm : m ∈ p.U) : r m = p.ratio c δ m :=
    (P m).agree c δ ν hc p (hP m) hm
  have hr (m) : 0 < r m := (P m).ratio_pos c δ (hP m)
  have hs : ContMDiff d.M.model 𝓘(ℝ,ℝ) ∞ r := by
    intro m
    apply ((P m).ratio_smooth c δ (hP m)).congr_of_eventuallyEq
    filter_upwards [(P m).opened.mem_nhds (hP m)] with x hx
    exact he _ _ hx
  let D := scale δ r hr hs
  obtain ⟨μ⟩ := D01_02.Density.existsMeasure D (openTarget hM)
    (fun ha hb => rho_change D ha hb)
  have local_eq (p : Patch d) (s : Set d.M) (h : MeasurableSet s) (hu : s ⊆ p.U) :
      μ.μ s = localMeasure c p.i s := by
    have ha : s ⊆ (chart p.u).source := fun _ h => (hu h).1
    rw [CornerDensity.formula D hM μ p.u s h ha,p.formula c h hu]
    apply setLIntegral_congr_fun (measurableImage (openTarget hM) p.u s h ha)
    rintro _ ⟨m,hm,rfl⟩
    dsimp only [D01_02.Density.weight]
    rw [(chart p.u).left_inv (ha hm)]
    apply congrArg ENNReal.ofReal
    rw [rho_adapted D p.u (ha hm)]
    change r m * δ.value m _ = _
    rw [← rho_adapted δ p.u (ha hm), he p m (hu hm)]
    exact div_mul_cancel₀ _ (rho_pos δ p.u (ha hm)).ne'
  refine ⟨D,μ,?_⟩
  intro i
  let V := fun m => (P m).U
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover V (fun m => (P m).opened)
    (fun m _ => mem_iUnion.mpr ⟨m,hP m⟩)
  change μ.μ.restrict (d.Z.region i) = localMeasure c i
  apply Measure.ext_of_biUnion_eq_univ (s := V) t.countable_toSet (univ_subset_iff.mp ht)
  intro m _
  apply Measure.ext
  intro s h
  have h' := h.inter (P m).opened.measurableSet
  have h'' := h'.inter (Results.region_open d.Z i).measurableSet
  have hu : (s ∩ V m) ∩ d.Z.region i ⊆ (P m).U := fun _ hx => hx.1.2
  rw [Measure.restrict_apply h, Measure.restrict_apply h, Measure.restrict_apply h',
    local_support c i h', local_eq (P m) _ h'' hu]
  exact overlap c hc _ _ h'' (fun _ hx => (hu hx).2.1) inter_subset_right

/-- The product measure condition shared by the two slice calculations. -/
abbrev Results.ProductMeasure {d : BundleData} (c : Corners d) {δ : PositiveDensity d.M}
    (μ : Sobolev.DensityMeasure δ) : Prop :=
  EnergyDensity.ProductMeasure c μ

end IndexGeometry.GEO12.EnergyDensity
