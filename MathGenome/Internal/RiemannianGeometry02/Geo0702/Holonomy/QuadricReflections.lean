import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.QuadricReflections
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Models
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.GlobalReflections
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.EuclideanSphericalModels
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.HyperboloidModel

set_option autoImplicit false
noncomputable section

namespace Geo0702.Holonomy.QuadricReflections

open Set Filter
open scoped Topology
open P202.SpaceFormData P202.HyperboloidData P202.MetricData
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData SmoothManifolds.BundleData
open Specs.Geo0702.Holonomy.QuadricReflections
open Specs.Geo0702.Holonomy.Reflection
open P202.ExponentialJacobiData (castTangent)

private def lineReflection {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : LinearMap.BilinForm ℝ V) (p : V) : V →ₗ[ℝ] V :=
  ((2 / b p p) • b.flip p).smulRight p - LinearMap.id

private theorem lineReflection_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : LinearMap.BilinForm ℝ V) (p x : V) :
    lineReflection b p x = (2 * b x p / b p p) • p - x := by
  simp only [lineReflection, LinearMap.sub_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div]
  rfl

private theorem lineReflection_fixed {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : LinearMap.BilinForm ℝ V) (p : V) (hp : b p p ≠ 0) :
    lineReflection b p p = p := by
  rw [lineReflection_apply, mul_div_cancel_right₀ _ hp, two_smul, add_sub_cancel_right]

private theorem lineReflection_involutive {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : LinearMap.BilinForm ℝ V) (p : V) (hp : b p p ≠ 0) :
    Function.Involutive (lineReflection b p) := by
  intro x
  conv_lhs => rw [show lineReflection b p x = _ from lineReflection_apply b p x]
  rw [map_sub, map_smul, lineReflection_fixed b p hp, lineReflection_apply, sub_sub_cancel]

private theorem lineReflection_preserves {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : LinearMap.BilinForm ℝ V) (hs : ∀ x y, b x y = b y x)
    (p : V) (hp : b p p ≠ 0) (x y : V) :
    b (lineReflection b p x) (lineReflection b p y) = b x y := by
  simp only [lineReflection_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  rw [hs p y]
  field_simp
  ring

private theorem sphere_norm {n : ℕ} {a : ℝ} (p : Sphere n a) : ‖p.val‖ = a := by
  have h := Metric.mem_sphere.mp p.property
  simp_all

private theorem sphere_form {n : ℕ} {a : ℝ} (p : Sphere n a) :
    inner ℝ p.val p.val = a ^ 2 := by
  rw [real_inner_self_eq_norm_sq, sphere_norm p]

private theorem sphere_lineReflection {n : ℕ} {a : ℝ} (p : Sphere n a) :
    ⇑(lineReflection (innerₗ _) p.val) = sphericalFormula a p.val := by
  funext x
  rw [lineReflection_apply]
  change (2 * inner ℝ x p.val / inner ℝ p.val p.val) • p.val - x = _
  rw [sphere_form]
  rfl

open P202.Geometry.HyperboloidModel
  (lorentzBilinear lorentz_comm projectionHomeomorph spatialDot_self_nonneg)

private theorem hyperbolic_lineReflection {n : ℕ} {a : ℝ} (p : Hyperboloid n a) :
    ⇑(lineReflection lorentzBilinear p.val) = hyperbolicFormula a p.val := by
  funext x
  rw [lineReflection_apply]
  change (2 * lorentz x p.val / lorentz p.val p.val) • p.val - x = _
  rw [p.property.1, div_neg, ← neg_div, ← neg_mul]
  rfl

theorem sphericalAmbientReflection : SphericalAmbientReflection := by
  intro n a ha p
  have hne : innerₗ _ p.val p.val ≠ 0 := by
    change inner ℝ p.val p.val ≠ 0
    rw [sphere_form]
    exact pow_ne_zero 2 ha.ne'
  have hpres (x y : E (n + 1)) :=
    lineReflection_preserves (innerₗ _) (fun x y => real_inner_comm y x) p.val hne x y
  have hfix := lineReflection_fixed (innerₗ _) p.val hne
  have hinv := lineReflection_involutive (innerₗ _) p.val hne
  rw [sphere_lineReflection p] at hpres hfix hinv
  refine ⟨hpres, hinv, ?_, hfix, ?_⟩
  · intro y hy
    have h := hpres y y
    change inner ℝ (sphericalFormula a p.val y) (sphericalFormula a p.val y) =
      inner ℝ y y at h
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    have hn := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
    simpa only [Metric.mem_sphere, dist_zero_right, hn] using hy
  · intro v hv
    rw [real_inner_comm] at hv
    simp [sphericalFormula, hv]

private def asContinuousLinearMap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (L : V →ₗ[ℝ] V) : V →L[ℝ] V :=
  ⟨L, L.continuous_of_finiteDimensional⟩

theorem hyperbolicAmbientReflection : HyperbolicAmbientReflection := by
  intro n a ha p
  have hne : lorentzBilinear p.val p.val ≠ 0 := by
    change lorentz p.val p.val ≠ 0
    rw [p.property.1]
    exact neg_ne_zero.mpr (pow_ne_zero 2 ha.ne')
  have hpres (x y : Ambient n) :
      lorentz (hyperbolicFormula a p.val x) (hyperbolicFormula a p.val y) = lorentz x y := by
    rw [← hyperbolic_lineReflection p]
    exact lineReflection_preserves lorentzBilinear lorentz_comm p.val hne x y
  have hfix := lineReflection_fixed lorentzBilinear p.val hne
  have hinv := lineReflection_involutive lorentzBilinear p.val hne
  rw [hyperbolic_lineReflection p] at hfix hinv
  refine ⟨hpres, hinv, ?_, hfix, ?_⟩
  · intro y hy
    have hquad : ∀ q : Hyperboloid n a, lorentz (hyperbolicFormula a p.val q.val)
        (hyperbolicFormula a p.val q.val) = -(a ^ 2) :=
      fun q => (hpres q.val q.val).trans q.property.1
    refine ⟨hquad ⟨y, hy⟩, ?_⟩
    let f : Hyperboloid n a → ℝ := fun q => (hyperbolicFormula a p.val q.val).2
    have hf : Continuous f := by
      simp only [f, ← hyperbolic_lineReflection p]
      exact continuous_snd.comp
        ((asContinuousLinearMap (lineReflection lorentzBilinear p.val)).continuous.comp
          continuous_subtype_val)
    have := (P202.Geometry.HyperboloidModel.topology n a ha).1
    have hp : 0 < f p := by simpa only [f, hfix] using p.property.2
    by_contra! hn
    obtain ⟨q, hq⟩ := intermediate_value_univ (⟨y, hy⟩ : Hyperboloid n a) p hf
      (show (0 : ℝ) ∈ Icc (f ⟨y, hy⟩) (f p) from ⟨hn, hp.le⟩)
    have h := hquad q
    change (hyperbolicFormula a p.val q.val).2 = 0 at hq
    simp only [lorentz, hq, mul_zero, sub_zero] at h
    have hnn := spatialDot_self_nonneg (hyperbolicFormula a p.val q.val).1
    nlinarith [sq_pos_of_pos ha]
  · intro v hv
    change lorentz p.val v = 0 at hv
    have hv' : lorentz v p.val = 0 := (lorentz_comm v p.val).trans hv
    simp [hyperbolicFormula, hv']


section Restriction

variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Q : Set V} {S : SmoothManifold n .euclidean Q}
  {J : (q : Q) → TangentSpace S q →ₗ[ℝ] V}

private structure AmbientChart
    (S : SmoothManifold n .euclidean Q)
    (J : (q : Q) → TangentSpace S q →ₗ[ℝ] V) (q : Q) where
  chart : ModelChart n .euclidean Q
  member : chart ∈ S.smoothStructure.val
  source : q ∈ chart.source
  domain : Set (Euclidean n)
  domain_open : IsOpen domain
  point_mem : (chart q).val ∈ domain
  param : Euclidean n → V
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) param domain
  param_eq : ∀ x ∈ chart.source, param (chart x).val = x.val
  project : V →L[ℝ] Euclidean n
  project_eq : ∀ x ∈ chart.source, project x.val = (chart x).val
  tangent_eq : ∀ v, J q v = fderiv ℝ param (chart q).val
    ((tangentStructure S).fiberCoordinates.equiv chart member q source v)

private theorem AmbientChart.pullback_eventually {q : Q}
    (c : AmbientChart S J q) {F G : Euclidean n → V}
    (h : (fun y => F (c.chart y).val) =ᶠ[𝓝 q] (fun y => G (c.chart y).val)) :
    F =ᶠ[𝓝 (c.chart q).val] G := by
  let e := P202.Geometry.HyperboloidModel.euclideanModelHomeomorph n
  let inv : Euclidean n → Q := fun x => c.chart.symm (e x)
  have he : e (c.chart q).val = c.chart q := Subtype.ext rfl
  have hi : Tendsto inv (𝓝 (c.chart q).val) (𝓝 q) := by
    have hcont := c.chart.symm.continuousAt (c.chart.map_source c.source)
    rw [← he] at hcont
    simpa only [inv, Function.comp_def, he, c.chart.left_inv c.source] using
      (hcont.comp e.continuous.continuousAt).tendsto
  have ht : ∀ᶠ x in 𝓝 (c.chart q).val, e x ∈ c.chart.target :=
    e.continuous.continuousAt.preimage_mem_nhds
      (c.chart.open_target.mem_nhds (he ▸ c.chart.map_source c.source))
  filter_upwards [hi.eventually h, ht] with x hx hxt
  rw [show (c.chart (inv x)).val = x from congrArg Subtype.val (c.chart.right_inv hxt)] at hx
  exact hx

private theorem restrictedLinearMap_smooth
    (C : ∀ q, AmbientChart S J q) (L : V →L[ℝ] V)
    (f : Q → Q) (hf : ∀ q, (f q).val = L q.val) (hcont : Continuous f) :
    IsSmoothMap S S f := by
  intro q
  let c := C q
  let d := C (f q)
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart _ _ _
    S.smoothStructure.property.1 S.smoothStructure.property.1 f q).mpr
  refine ⟨hcont.continuousAt, c.chart, c.member, d.chart, d.member, c.source, d.source,
    c.domain, c.domain_open, c.point_mem, d.project ∘ L ∘ c.param,
    (d.project.comp L).contDiff.comp_contDiffOn c.smooth, ?_⟩
  filter_upwards [c.chart.open_source.mem_nhds c.source,
    hcont.continuousAt.preimage_mem_nhds (d.chart.open_source.mem_nhds d.source)] with x hx hfx
  change d.project (L (c.param (c.chart x).val)) = (d.chart (f x)).val
  rw [c.param_eq x hx, ← hf, d.project_eq (f x) hfx]

private theorem restrictedLinearMap_differential
    (C : ∀ q, AmbientChart S J q) (L : V →L[ℝ] V)
    (f : Q → Q) (hf : ∀ q, (f q).val = L q.val) (hs : IsSmoothMap S S f)
    (q : Q) (v : TangentSpace S q) :
    J (f q) (SmoothManifolds.differential S S f hs q v) = L (J q v) := by
  let c := C q
  let d := C (f q)
  let H := d.project ∘ L ∘ c.param
  have hH : ContDiffOn ℝ (⊤ : ℕ∞) H c.domain :=
    (d.project.comp L).contDiff.comp_contDiffOn c.smooth
  have hnear := (hs q).1.preimage_mem_nhds (d.chart.open_source.mem_nhds d.source)
  have hcoord : (fun x => H (c.chart x).val) =ᶠ[𝓝 q] (fun x => (d.chart (f x)).val) := by
    filter_upwards [c.chart.open_source.mem_nhds c.source, hnear] with x hx hfx
    change d.project (L (c.param (c.chart x).val)) = (d.chart (f x)).val
    rw [c.param_eq x hx, ← hf, d.project_eq (f x) hfx]
  have hparam : d.param ∘ H =ᶠ[𝓝 (c.chart q).val] L ∘ c.param := by
    apply c.pullback_eventually
    filter_upwards [c.chart.open_source.mem_nhds c.source, hnear, hcoord] with x hx hfx he
    change d.param (H (c.chart x).val) = L (c.param (c.chart x).val)
    rw [he, d.param_eq (f x) hfx, c.param_eq x hx, hf]
  have hbase := hcoord.eq_of_nhds
  have hd := (d.smooth.contDiffAt (d.domain_open.mem_nhds d.point_mem)).differentiableAt (by simp)
  have hc := (c.smooth.contDiffAt (c.domain_open.mem_nhds c.point_mem)).differentiableAt (by simp)
  have hHd := (hH.contDiffAt (c.domain_open.mem_nhds c.point_mem)).differentiableAt (by simp)
  have hD :=
    SmoothManifolds.differential_jacobian S S f hs q _
      (SmoothManifolds.differential_spec S S f hs q) c.chart d.chart
      c.member d.member c.source d.source _ _
      ((tangentStructure S).fiberCoordinates.isCoordinates c.chart c.member q c.source)
      ((tangentStructure S).fiberCoordinates.isCoordinates d.chart d.member (f q) d.source)
      c.domain H c.domain_open c.point_mem hH hcoord v
  rw [d.tangent_eq, c.tangent_eq, hD]
  have hchain := congrArg (fun K : Euclidean n →L[ℝ] V =>
    K ((tangentStructure S).fiberCoordinates.equiv c.chart c.member q c.source v))
    (hparam.fderiv_eq)
  rw [fderiv_comp _ (show DifferentiableAt ℝ d.param (H (c.chart q).val) from hbase.symm ▸ hd) hHd,
    fderiv_comp _ L.differentiableAt hc, L.fderiv] at hchain
  simpa only [ContinuousLinearMap.comp_apply, hbase] using hchain

private theorem restriction_isReflection
    (C : ∀ q, AmbientChart S J q)
    (g : RiemannianMetric S) (b : LinearMap.BilinForm ℝ V)
    (hg : ∀ q v w, pairing g q v w = b (J q v) (J q w))
    (hJ : ∀ q, Function.Injective (J q)) (p : Q)
    (L : V →L[ℝ] V) (hL : ∀ x y, b (L x) (L y) = b x y)
    (hmap : MapsTo L Q Q) (hinv : Function.Involutive L)
    (hfix : L p.val = p.val) (hneg : ∀ v, L (J p v) = -J p v) :
    ∃ s : Diffeomorph S.smoothStructure.val S.smoothStructure.val,
      IsGlobalInvolutiveReflectionValue g p s ∧
        (∀ q, (s.toEquiv q).val = L q.val) ∧
        ∀ q v, J (s.toEquiv q)
          (SmoothManifolds.differential S S s.toEquiv s.contDiff_toFun q v) = L (J q v) := by
  let f : Q → Q := fun q => ⟨L q.val, hmap q.property⟩
  have hi : Function.Involutive f := fun q => Subtype.ext (hinv q.val)
  have hf : ∀ q, (f q).val = L q.val := fun _ => rfl
  have hs := restrictedLinearMap_smooth C L f hf
    ((L.continuous.comp continuous_subtype_val).subtype_mk _)
  let s : Diffeomorph S.smoothStructure.val S.smoothStructure.val :=
    ⟨⟨f, f, hi, hi⟩, hs, hs⟩
  have hD := restrictedLinearMap_differential C L f hf hs
  have hiso : Specs.Geo0702.Core.Metric.isometryValue g g s := by
    intro q v w
    change pairing g (f q) (SmoothManifolds.differential S S f hs q v)
      (SmoothManifolds.differential S S f hs q w) = pairing g q v w
    rw [hg, hg q, hD q v, hD q w, hL]
  have hcenter : HasReflectionCenterValue (S := S) f p := by
    have hp : f p = p := Subtype.ext hfix
    refine ⟨hp, ?_⟩
    have heq (v : TangentSpace S p) :
        SmoothManifolds.differential S S f hs p v = (castTangent S hp).symm (-v) := by
      apply hJ (f p)
      rw [hD, hneg]
      have hcast (x y : Q) (h : x = y) (w : TangentSpace S y) :
          J x ((castTangent S h).symm w) = J y w := by
        subst y
        rfl
      rw [hcast]
      exact (map_neg (J p) v).symm
    have he : SmoothManifolds.differential S S f hs p =
        (castTangent S hp).symm.toLinearMap.comp
          (LinearMap.lsmul ℝ (TangentSpace S p) (-1)) := by
      apply LinearMap.ext
      intro v
      change SmoothManifolds.differential S S f hs p v =
        (castTangent S hp).symm ((-1 : ℝ) • v)
      exact (heq v).trans (congrArg (castTangent S hp).symm (neg_one_smul ℝ v).symm)
    rw [← he]
    exact SmoothManifolds.differential_spec S S f hs p
  exact ⟨s, ⟨(Geo0702.globalIsometricReflection_iff_center g p s).mpr ⟨hiso, hcenter⟩, hi⟩,
    hf, hD⟩

end Restriction


open P202.Geometry.EuclideanSphericalModels
open SmoothManifolds.SphereTorusData (hemisphere squareSum omitCoordinate)

private theorem sphericalAmbientChart {n : ℕ} {a : ℝ} (ha : 0 < a) (q : Sphere n a) :
    Nonempty (AmbientChart (sphericalModel n a ha).manifold
      (Specs.Geo0702.Core.Models.sphericalDifferentialValue (sphericalModel n a ha)) q) := by
  classical
  obtain ⟨i, s, h⟩ := SmoothManifolds.SphereTorus.hemisphere_cover n
    (sphereSquareHomeomorph n a ha q)
  let c := sphereChart ha i s
  have hq : q ∈ c.source := (sphereChart_source ha i s q).mpr h
  let A := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)
  refine ⟨
    { chart := c
      member := sphereChart_mem ha i s
      source := hq
      domain := {y | squareSum y < 1}
      domain_open := isOpen_lt (SmoothManifolds.SphereTorus.continuous_squareSum n) continuous_const
      point_mem := SmoothManifolds.SphereTorus.hemisphere_omit_mem i s _ h
      param := sphereParam a i s
      smooth := (hemisphereParam_smooth i s).const_smul a
      param_eq := sphereChart_param_ambient ha i s
      project := a⁻¹ • (omitCLM i).comp A.toContinuousLinearMap
      project_eq := ?_
      tangent_eq := ?_ }⟩
  · intro x hx
    rfl
  · intro v
    exact sphereDifferential_coordinates ha i s q hq v

open P202.Geometry.HyperboloidModel
  (graph_smooth graphPoint_projection ambientDifferential_formula graphHeight_fderiv)

private def hyperbolicAmbientChart {n : ℕ} {a : ℝ} (ha : 0 < a)
    (B : Specs.Geo0702.Core.Models.HyperboloidModel n a) (q : Hyperboloid n a) :
    AmbientChart B.manifold (Specs.Geo0702.Core.Models.hyperboloidDifferentialValue B.manifold) q := by
  classical
  let c := Classical.choose B.chart
  obtain ⟨hc, hs, _, hproj⟩ := Classical.choose_spec B.chart
  have hq : q ∈ c.source := hs ▸ mem_univ q
  have hg : ContDiff ℝ (⊤ : ℕ∞) (graphPoint a : Spatial n → Ambient n) :=
    graph_smooth n a ha
  have hg' : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Spatial n => Real.sqrt (a ^ 2 + spatialDot x x)) :=
    (ContinuousLinearMap.snd ℝ (Spatial n) ℝ).contDiff.comp hg
  refine
    { chart := c
      member := hc
      source := hq
      domain := univ
      domain_open := isOpen_univ
      point_mem := mem_univ _
      param := graphPoint a
      smooth := hg.contDiffOn
      param_eq := fun x _ => (congrArg (graphPoint a) (hproj x)).trans (graphPoint_projection x)
      project := ContinuousLinearMap.fst ℝ _ _
      project_eq := fun x _ => (hproj x).symm
      tangent_eq := ?_ }
  intro v
  change ambientDifferential B.manifold q v = _
  rw [ambientDifferential_formula ha B.manifold c hc hs hproj]
  have hgD := (hg'.differentiable (by simp) ((c q).val)).hasFDerivAt
  change _ = fderiv ℝ (fun x : Spatial n => (x, Real.sqrt (a ^ 2 + spatialDot x x))) _ _
  have hpair : HasFDerivAt
      (fun x : Spatial n => (x, Real.sqrt (a ^ 2 + spatialDot x x)))
      ((ContinuousLinearMap.id ℝ (Spatial n)).prod
        (fderiv ℝ (fun x : Spatial n => Real.sqrt (a ^ 2 + spatialDot x x)) (c q).val))
      (c q).val := (hasFDerivAt_id (𝕜 := ℝ) ((c q).val)).prodMk hgD
  rw [hpair.fderiv]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
  rw [graphHeight_fderiv ha]
  have hqproj : (c q).val = q.val.1 := hproj q
  -- Keep the chart coordinate in the tangent equivalence, changing only the base coordinate.
  simp only [hqproj]
  change (_, _) = (_, _ / (graphPoint a q.val.1).2)
  have hheight : (graphPoint a q.val.1).2 = q.val.2 :=
    congrArg Prod.snd (graphPoint_projection q)
  rw [hheight]

theorem sphericalReflections : SphericalReflections := by
  intro n a ha
  let B := sphericalModel n a ha
  let J := Specs.Geo0702.Core.Models.sphericalDifferentialValue B
  refine ⟨euclideanModel (n + 1), B, fun p => ?_⟩
  let L := asContinuousLinearMap (lineReflection (innerₗ _) p.val)
  have hL : ⇑L = sphericalFormula a p.val := sphere_lineReflection p
  obtain ⟨hpres, hinv, hmap, hfix, hneg⟩ := sphericalAmbientReflection ha p
  obtain ⟨s, hs, hpoint, ht⟩ :=
    restriction_isReflection (fun q => Classical.choice (sphericalAmbientChart ha q)) B.metric (innerₗ _)
      (fun q => (Geo0702.Models.sphericalDifferential_spec B q).2.2)
      (fun q => (Geo0702.Models.sphericalDifferential_spec B q).1) p L
      (by rw [hL]; exact hpres) (hL.symm ▸ hmap) (hL.symm ▸ hinv)
      (by rw [hL]; exact hfix) (by
        intro v
        rw [hL]
        exact hneg _ ((B.tangent_range p (J p v)).mp ⟨v, rfl⟩))
  exact ⟨s, hs, fun q => (hpoint q).trans (congrFun hL _),
    fun q v => (ht q v).trans (congrFun hL _)⟩

theorem hyperbolicReflections : HyperbolicReflections := by
  intro n a ha B p
  let J := Specs.Geo0702.Core.Models.hyperboloidDifferentialValue B.manifold
  let L := asContinuousLinearMap (lineReflection lorentzBilinear p.val)
  have hL : ⇑L = hyperbolicFormula a p.val := hyperbolic_lineReflection p
  obtain ⟨hpres, hinv, hmap, hfix, hneg⟩ := hyperbolicAmbientReflection ha p
  obtain ⟨s, hs, hpoint, ht⟩ :=
    restriction_isReflection (hyperbolicAmbientChart ha B) B.metric lorentzBilinear
      B.induced (fun q => (B.tangent q).1) p L
      (by rw [hL]; exact hpres) (hL.symm ▸ hmap) (hL.symm ▸ hinv)
      (by rw [hL]; exact hfix) (by
        intro v
        rw [hL]
        exact hneg (J p v) ((B.tangent p).2 ▸ (show J p v ∈ range (J p) from ⟨v, rfl⟩)))
  exact ⟨s, hs, fun q => (hpoint q).trans (congrFun hL _),
    fun q v => (ht q v).trans (congrFun hL _)⟩

end Geo0702.Holonomy.QuadricReflections
