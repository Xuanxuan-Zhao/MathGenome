import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CornerDensity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftAveraging
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD01_02

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter
namespace IndexGeometry.GEO12.CornerDensity
open LiftBundleGeometry LiftAveraging Psi SymbolRules Sobolev.Scale
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {K : CompactGroup} {M : Manifold} (r : BaseAction K M)
  (d : PositiveDensity M)

def push (g : K.G) (x : M) (b : Frame M x) : Frame M (r.act g x) :=
  b.map ((baseEquiv r g).mfderivToContinuousLinearEquiv (by simp) x).toLinearEquiv

lemma push_apply (g : K.G) (x : M) (b : Frame M x) (i) :
    push r g x b i = mfderiv M.model M.model (r.act g) x (b i) := rfl

def pull (g : K.G) (x : M) (b : Frame M x) := d.value _ (push r g x b)

lemma pull_change (g : K.G) (x : M) (b c : Frame M x) :
    pull r d g x c = |(b.toMatrix c).det| * pull r d g x b := by
  unfold pull
  rw [d.change _ (push r g x b)]
  congr 3
  ext i j
  simp [push, Module.Basis.toMatrix_apply]

lemma pull_mul (g h : K.G) (x : M) (b : Frame M x) :
    pull r d g _ (push r h x b) = pull r d (g*h) x b := by
  have H (f : M → M) (e : f = r.act g ∘ r.act h)
      (c : Frame M (f x))
      (hc : ∀ i, c i = mfderiv M.model M.model f x (b i)) :
      pull r d g _ (push r h x b) = d.value _ c := by
    subst f
    unfold pull
    apply congrArg (d.value _)
    ext i
    refine Eq.trans ?_ (hc i).symm
    erw [push_apply, push_apply, mfderiv_comp x
      (show MDifferentiableAt M.model M.model (r.act g) _ from
        (baseEquiv r g).contMDiff.mdifferentiableAt (by simp))
      (show MDifferentiableAt M.model M.model (r.act h) _ from
        (baseEquiv r h).contMDiff.mdifferentiableAt (by simp))]
    rfl
  exact H _ (funext (r.mul g h)) _ (push_apply r (g*h) x b)

abbrev coord (a : M) := Sobolev.chart a
def localAct (a b : M) (g : K.G) : Sobolev.X M → Sobolev.X M :=
  coord b ∘ r.act g ∘ (coord a).symm

lemma back (hm : Closed M) (a : M) {t} (ht : t ∈ (coord a).target) :
    ContMDiffAt 𝓘(ℝ,Sobolev.X M) M.model ∞ (coord a).symm t :=
  (contMDiffOn_extChartAt_symm a).contMDiffAt ((openTarget hm a).mem_nhds ht)

lemma local_diff (hm : Closed M) (a b : M) (g : K.G) (x : M)
    (ha : x ∈ chartDomain a) (hb : r.act g x ∈ chartDomain b) :
    DifferentiableAt ℝ (localAct r a b g) (coord a x) := by
  have h : ContMDiffAt M.model M.model ∞ (r.act g) x := (baseEquiv r g).contMDiff.contMDiffAt
  have h' := (chartSmooth hb).comp x h
  have he := (coord a).left_inv ha
  exact ((show ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ (coord b ∘ r.act g)
    ((coord a).symm (coord a x)) by rw [he]; exact h').comp _ (back hm a
      ((coord a).map_source ha))).contDiffAt.differentiableAt (by simp)

/-- The pullback on coordinate frames uses the absolute Jacobian, including for orientation-reversing maps. -/
lemma jac (hm : Closed M) (a b : M) (g : K.G) (x : M)
    (ha : x ∈ chartDomain a) (hb : r.act g x ∈ chartDomain b) :
    pull r d g x (chartBasis a x) =
      |(fderiv ℝ (localAct r a b g) (coord a x)).toLinearMap.det| *
        densityAt d b (r.act g x) := by
  let L := fderiv ℝ (localAct r a b g) (coord a x)
  have eq : localAct r a b g ∘ coord a =ᶠ[𝓝 x] coord b ∘ r.act g := by
    filter_upwards [extChartAt_source_mem_nhds' ha] with y hy
    simp only [Function.comp_apply,localAct,(coord a).left_inv hy]
  have H := eq.mfderiv_eq (I := M.model) (I' := 𝓘(ℝ,Model M))
  have hg : MDifferentiableAt M.model M.model (r.act g) x :=
    (baseEquiv r g).contMDiff.mdifferentiableAt (by simp)
  rw [mfderiv_comp x (local_diff r hm a b g x ha hb).mdifferentiableAt
    ((chartSmooth ha).mdifferentiableAt (by simp)),mfderiv_eq_fderiv,
    mfderiv_comp x ((chartSmooth hb).mdifferentiableAt (by simp)) hg] at H
  let J := mfderiv M.model 𝓘(ℝ,Model M) (coord b) (r.act g x)
  have hj (v : Tangent M (r.act g x)) (i) :
      (chartBasis b _).repr v i = J v i := by
    have h : (chartBasis b (r.act g x)).equivFun.toLinearMap = J.toLinearMap := by
      apply (chartBasis b (r.act g x)).ext
      intro j
      refine Eq.trans ?_ (LiftMeanDiagonal.chart_diff hm hb j).symm
      funext k
      simp [Module.Basis.equivFun_self,Pi.single_apply,eq_comm]
    exact congrFun (DFunLike.congr_fun h v) i
  have mat : (chartBasis b _).toMatrix (push r g x (chartBasis a x)) =
      LinearMap.toMatrix (stdBasis M) (stdBasis M) L.toLinearMap := by
    ext i j
    rw [Module.Basis.toMatrix_apply,hj,push_apply,LinearMap.toMatrix_apply]
    have e := DFunLike.congr_fun H (chartBasis a x j)
    change L (mfderiv M.model 𝓘(ℝ,Model M) (extChartAt M.model a) x (chartBasis a x j)) =
      J (mfderiv M.model M.model (r.act g) x (chartBasis a x j)) at e
    rw [LiftMeanDiagonal.chart_diff hm ha] at e
    refine (congrFun e.symm i).trans ?_
    simp only [stdBasis,Pi.basisFun_apply,Pi.basisFun_repr]; rfl
  unfold pull densityAt
  rw [d.change _ (chartBasis b _),mat,LinearMap.det_toMatrix]

lemma detSmooth (M : Manifold) :
    ContDiff ℝ ∞ (fun A : Sobolev.X M →L[ℝ] Sobolev.X M => A.toLinearMap.det) := by
  let B := stdBasis M
  simp_rw [← LinearMap.det_toMatrix B]
  apply contDiffOn_univ.mp
  apply JointExpansions.AN19.Coordinate.matrix_det_smooth
  intro i j
  simp only [LinearMap.toMatrix_apply]
  exact (B.coord i).toContinuousLinearMap.contDiff.comp_contDiffOn
    (contDiffOn_id.clm_apply contDiffOn_const)

open LiftMeanOrbit
def field (a : M) (g : K.G) (t : Sobolev.X M) :=
  pull r d g⁻¹ _ (chartBasis a ((coord a).symm t))

/-- Work in a fixed target chart near each pair of group element and base point. -/
lemma joint (hm : Closed M) (a : M) :
    Joint (K := K) (univ ×ˢ (coord a).target)
      (fun p => field r d a p.1 p.2) := by
  intro p hp
  let Y := fun q : K.G × Sobolev.X M => r.act q.1⁻¹ ((coord a).symm q.2)
  have hY (q : K.G × Sobolev.X M) (hq : q.2 ∈ (coord a).target) :
      ContMDiffAt (K.G.model.prod 𝓘(ℝ,Sobolev.X M)) M.model ∞ Y q :=
    r.smooth.contMDiffAt.comp q ((K.inv.contMDiffAt.comp q contMDiffAt_fst).prodMk
      ((back hm a hq).comp q contMDiffAt_snd))
  let b := Y p
  let A := (univ ×ˢ (coord a).target) ∩ Y ⁻¹' chartDomain b
  have hn : A ∈ 𝓝 p := inter_mem
    ((isOpen_univ.prod (openTarget hm a)).mem_nhds hp)
    ((hY p hp.2).continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds'
      (show Y p ∈ chartDomain b from mem_extChartAt_source b)))
  have hj : Joint (K := K) A (coord b ∘ Y) :=
    fun q hq => (chartSmooth (show Y q ∈ chartDomain b from hq.2)).comp q (hY q hq.1.2)
  let D := fun q : K.G × Sobolev.X M => (dx (coord b ∘ Y) q).toLinearMap.det
  have eq (q) (hq : q ∈ A) : field r d a q.1 q.2 = |D q| * densityAt d b (Y q) := by
    have e := jac r d hm a b q.1⁻¹ _ ((coord a).map_target hq.1.2) hq.2
    rw [(coord a).right_inv hq.1.2] at e
    exact e
  have ne : D p ≠ 0 := by
    intro he
    have e := eq p (mem_of_mem_nhds hn)
    rw [he,abs_zero,zero_mul] at e
    exact (d.positive _ _).ne' e
  have hd := ((detSmooth M).contDiffAt.abs ne).contMDiffAt.comp p
    (hj.dx p (mem_of_mem_nhds hn))
  have hv := ((densitySmooth d b).contMDiffAt (extChartAt_source_mem_nhds'
    (show Y p ∈ chartDomain b from mem_extChartAt_source b))).comp p (hY p hp.2)
  exact (hd.mul hv).congr_of_eventuallyEq ((eventually_mem_set.mpr hn).mono eq)

local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩

/-- Inverse translates turn the action on frames into left translations of Haar measure. -/
def avg (x : M) (b : Frame M x) :=
  ∫ g, pull r d g⁻¹ x b ∂probability K

lemma avg_change (x : M) (b c : Frame M x) :
    avg r d x c = |(b.toMatrix c).det| * avg r d x b := by
  unfold avg
  simp_rw [pull_change r d _ x b c,integral_const_mul]

lemma avg_pos (hm : Closed M) (x : M) (b : Frame M x) : 0 < avg r d x b := by
  have hc : Continuous (fun g : K.G => field r d x g (coord x x)) :=
    continuous_iff_continuousAt.mpr fun g =>
      (joint r d hm x (g,coord x x) ⟨trivial,(coord x).map_source
        (mem_extChartAt_source x)⟩).continuousAt.comp (f := fun k : K.G => (k,coord x x))
          (continuous_id.prodMk continuous_const).continuousAt
  have hc' : Continuous (fun g : K.G => pull r d g⁻¹ x b) := by
    unfold field at hc
    erw [(coord x).left_inv (mem_extChartAt_source x)] at hc
    simp_rw [pull_change r d _ x (chartBasis x x) b]
    exact continuous_const.mul hc
  let : Measure.IsOpenPosMeasure (probability K) := by unfold probability; infer_instance
  exact integral_pos_of_integrable_nonneg_nonzero (x := 1) hc'
    (hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ => (d.positive _ _).le) (d.positive _ _).ne'

lemma avg_chart (hm : Closed M) (a : M) :
    ScalarOn M (chartDomain a) (fun x => avg r d x (chartBasis a x)) := by
  let f := fun g t => (field r d a g t : ℂ)
  have h : Joint (K := K) (univ ×ˢ (coord a).target) (fun p => f p.1 p.2) :=
    fun p hp => Complex.ofRealCLM.contDiff.contMDiff.contMDiffAt.comp p (joint r d hm a p hp)
  have hf : Parameter.SmoothFamily (coord a).target f := by
    refine ⟨openTarget hm a,fun g t ht => ?_,fun l p hp => ?_⟩
    · exact ((h (g,t) ⟨trivial,ht⟩).comp t
        ((contMDiffAt_const (c := g)).prodMk contMDiffAt_id)).contDiffAt.contDiffWithinAt
    · exact (reg_partials l (h.reg l.length) p hp).continuousWithinAt
  have H := Complex.reCLM.contDiff.comp_contDiffOn (Parameter.mean_smooth (probability K) hf)
  intro x hx
  apply ((H.contMDiffOn.contMDiffAt ((openTarget hm a).mem_nhds ((coord a).map_source hx))).comp
    x (chartSmooth hx)).contMDiffWithinAt.congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [Function.comp_apply,f,integral_complex_ofReal,Complex.reCLM_apply,Complex.ofReal_re,
      field,coord,Sobolev.chart,avg]
    erw [(extChartAt M.model a).left_inv hy]
  · simp only [Function.comp_apply,f,integral_complex_ofReal,Complex.reCLM_apply,Complex.ofReal_re,
      field,coord,Sobolev.chart,avg]
    erw [(extChartAt M.model a).left_inv hx]

def averaged (hm : Closed M) : PositiveDensity M where
  value := avg r d
  positive := avg_pos r d hm
  change := avg_change r d
  smooth U ho b hb := by
    intro x hx
    have ht := extChartAt_source_mem_nhds' (show x ∈ chartDomain x from mem_extChartAt_source x)
    have hv := ((d.smooth U ho b hb).contMDiffAt (ho.mem_nhds hx)).div₀
      ((densitySmooth d x).contMDiffAt ht) (d.positive _ _).ne'
    apply ContMDiffAt.contMDiffWithinAt
    apply (hv.mul ((avg_chart r d hm x).contMDiffAt ht)).congr_of_eventuallyEq
    filter_upwards with y
    simp only [Pi.mul_apply,Pi.div_apply]
    rw [avg_change r d y (chartBasis x y) (b y), d.change y (chartBasis x y) (b y)]
    unfold densityAt
    rw [mul_div_cancel_right₀ _ (d.positive _ _).ne']

lemma invariant (hm : Closed M) (h : K.G) (x : M) (b : Frame M x) :
    pull r (averaged r d hm) h x b = avg r d x b := by
  change avg r d _ (push r h x b) = _
  unfold avg
  simp_rw [pull_mul]
  simpa only [mul_inv_rev,inv_inv] using
    (integral_mul_left_eq_self (μ := probability K) (fun g => pull r d g⁻¹ x b) h⁻¹)

open D01_02.Density
lemma formula (hm : Closed M) (μ : Sobolev.DensityMeasure d) (a : M) (s : Set M)
    (hs : MeasurableSet s) (ha : s ⊆ chartDomain a) :
    μ.μ s = ∫⁻ t in coord a '' s, weight d a t := by
  have hc : MeasurableSet (coord a).source := (isOpen_extChartAt_source a).measurableSet
  have hi := measurableImage (openTarget hm) a s hs ha
  have eq : (coord a) ⁻¹' (coord a '' s) ∩ (coord a).source = s := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,e⟩,hx⟩
      exact (coord a).injOn (ha hy) hx e ▸ hy
    · exact fun hx => ⟨mem_image_of_mem _ hx,ha hx⟩
  have e := congrArg (fun ν : Measure (Sobolev.X M) => ν (coord a '' s)) (μ.formula a)
  rw [Measure.map_apply_of_aemeasurable ((continuousOn_extChartAt a).aemeasurable hc) hi,
    Measure.restrict_apply' hc,eq,withDensity_apply _ hi,
    Measure.restrict_restrict_of_subset ((coord a).mapsTo.mono_left ha).image_subset] at e
  exact e

lemma rho_eq (a x : M) (hx : x ∈ chartDomain a) :
    Sobolev.rho d a x = densityAt d a x := by
  rw [rho_adapted d a hx]
  rfl

lemma local_preserve (hm : Closed M) (μ : Sobolev.DensityMeasure d)
    (inv : ∀ g x b, pull r d g x b = d.value x b)
    (g : K.G) (a b : M) (s : Set M) (hs : MeasurableSet s)
    (ha : s ⊆ chartDomain a) (hb : r.act g '' s ⊆ chartDomain b) :
    μ.μ (r.act g '' s) = μ.μ s := by
  have hi : MeasurableSet (r.act g '' s) :=
    (baseEquiv r g).toHomeomorph.measurableEmbedding.measurableSet_image' hs
  rw [formula d hm μ b _ hi hb,formula d hm μ a s hs ha]
  let f := localAct r a b g
  have e (x) (hx : x ∈ s) : f (coord a x) = coord b (r.act g x) :=
    congrArg (coord b ∘ r.act g) ((coord a).left_inv (ha hx))
  have he : coord b '' (r.act g '' s) = f '' (coord a '' s) := by
    rw [image_image,image_image]
    exact image_congr (fun x hx => (e x hx).symm)
  have inj : InjOn f (coord a '' s) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    rw [e x hx,e y hy] at h
    exact congrArg (coord a) ((baseEquiv r g).injective ((coord b).injOn
      (hb (mem_image_of_mem _ hx)) (hb (mem_image_of_mem _ hy)) h))
  have hf : ∀ t ∈ coord a '' s, HasFDerivWithinAt f (fderiv ℝ f t) (coord a '' s) t := by
    rintro _ ⟨x,hx,rfl⟩
    exact (local_diff r hm a b g x (ha hx) (hb (mem_image_of_mem _ hx))).hasFDerivAt.hasFDerivWithinAt
  have ht := measurableImage (openTarget hm) a s hs ha
  rw [he,lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ht hf inj]
  apply setLIntegral_congr_fun ht
  rintro _ ⟨x,hx,rfl⟩
  have hy := hb (mem_image_of_mem (r.act g) hx)
  change ENNReal.ofReal |(fderiv ℝ f (coord a x)).toLinearMap.det| *
    ENNReal.ofReal (Sobolev.rho d b ((coord b).symm (f (coord a x)))) =
    ENNReal.ofReal (Sobolev.rho d a ((coord a).symm (coord a x)))
  rw [e x hx,(coord b).left_inv hy,(coord a).left_inv (ha hx),rho_eq d b _ hy,
    rho_eq d a _ (ha hx),← ENNReal.ofReal_mul (abs_nonneg _)]
  exact congrArg ENNReal.ofReal ((jac r d hm a b g x (ha hx) hy).symm.trans (inv _ _ _))

/-- Compare restrictions on a finite cover where the inverse action fits in a pair of charts. -/
lemma preserve (hm : Closed M) (μ : Sobolev.DensityMeasure d)
    (inv : ∀ g x b, pull r d g x b = d.value x b) (g : K.G) :
    MeasurePreserving (r.act g) μ.μ μ.μ := by
  let _ := hm.1
  have hg : Continuous (r.act g) := (baseEquiv r g).continuous
  refine ⟨hg.measurable,?_⟩
  let U := fun x : M => chartDomain x ∩ r.act g⁻¹ ⁻¹' chartDomain (r.act g⁻¹ x)
  have ho (x : M) : IsOpen (U x) :=
    (isOpen_extChartAt_source x).inter ((isOpen_extChartAt_source _).preimage
      (show Continuous (r.act g⁻¹) from (baseEquiv r g⁻¹).continuous))
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U ho (fun x _ =>
    mem_iUnion.mpr ⟨x,mem_extChartAt_source x,mem_extChartAt_source _⟩)
  apply Measure.ext_of_biUnion_eq_univ (s := U) t.countable_toSet (univ_subset_iff.mp ht)
  intro x _
  apply Measure.ext
  intro s hs
  have he := hs.inter (ho x).measurableSet
  rw [Measure.restrict_apply hs,Measure.restrict_apply hs,Measure.map_apply hg.measurable he]
  have eq : r.act g ⁻¹' (s ∩ U x) = r.act g⁻¹ '' (s ∩ U x) := by
    ext y
    constructor
    · exact fun h => ⟨r.act g y,h,by rw [← r.mul,inv_mul_cancel,r.one]⟩
    · rintro ⟨z,hz,rfl⟩
      rw [mem_preimage,← r.mul,mul_inv_cancel,r.one]
      exact hz
  rw [eq]
  exact local_preserve r d hm μ inv g⁻¹ x (r.act g⁻¹ x) _ he
    (fun _ hy => hy.2.1) (image_subset_iff.mpr fun _ hy => hy.2.2)

theorem existsInvariant : Spec.existsInvariant := by
  intro K M hm r
  let _ := hm.1
  obtain ⟨m⟩ := OrderSymbolClass.metric_exists hm
  let d := ofMetric m
  let δ := averaged r d hm
  obtain ⟨μ⟩ := existsMeasure δ (openTarget hm) (fun ha hb => rho_change δ ha hb)
  refine ⟨δ,μ,?_,preserve r δ hm μ (invariant r d hm)⟩
  intro g x b c h
  have e : c = push r g x b := by
    ext i
    exact (h i).symm
  rw [e]
  exact invariant r d hm g x b

end IndexGeometry.GEO12.CornerDensity
