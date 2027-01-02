import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FixedZeroClosed
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FixedZeroPerturb
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FixedZeroPresentation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FixedZeroTrace
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.NoncommRing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.EuclideanTubular
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.AtlasComparison
import Mathlib.Topology.Homotopy.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FixedZero
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.ThomSpace

/-!
# Regular zero sections for the fixed-bundle Thom correspondence

We work at a given even stage. The base map of an interior lift can be
merely continuous. Only its projection model and the corresponding
section are made smooth.

* `inverse` uses normal displacement to recover the prescribed marking.
* `linearization` rescales the section along normal lines and extends
  the homotopy through the Thom basepoint.
* `recovery` constructs a regular representative using finite splittings,
  relative smoothing of idempotents and transverse perturbation.
* `relative` performs the same construction on a cylinder with fixed
  product models and yields the marked normal bordism.
-/

noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open scoped Classical
namespace IndexGeometry.TOP08.FixedZero
open NormalSpec NormalMapSpec FixedZeroSpec
variable {X : TopCat.{0}} {A : Oriented X} {n : ℕ}

section Coordinates
open scoped Manifold ContDiff Topology
open SmoothManifolds
  SmoothManifolds.EuclideanTubularData
  SmoothManifolds.MapClassData Filter Set Topology
open IndexGeometry.GEO12

open private euclideanInteriorChart euclideanInteriorChart_source euclideanInteriorAtlas
  euclideanInteriorAtlas_isContDiffAtlas from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products

variable (M : GEO12.Manifold) (hM : M.model.boundary M = ∅) {d : ℕ}
    (j : M → V d) (hj : Embedded M j)

include hM in
lemma interior_chart (x : M) : extChartAt M.model x x ∈ interior (range M.model) :=
  (M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
    (show x ∉ M.model.boundary M by simp [hM])

include hM in
lemma compatible_charts :
    ∃ E : SmoothManifold M.dim .euclidean M, ∀ x : M,
      ∃ e ∈ E.smoothStructure.val, x ∈ e.source ∧
        ∀ y : M, (e y).val = extChartAt M.model x y := by
  have hsub : range M.model ⊆ modelSet M.dim M.kind := by
    rintro _ ⟨z,rfl⟩
    rw [M.inclusion]
    exact z.property
  have empty : intrinsicBoundary M.presentation = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have hc := intrinsicBoundary_iff_chart M.presentation (Atlas.chart M x)
      (M.compatible (chart_mem_atlas _ x)) x (mem_chart_source _ x)
    apply (mem_modelFace_iff_not_mem_interior _).mp (hc.mp hx)
    exact (show extChartAt M.model x x = (Atlas.chart M x x).val from M.inclusion _ ) ▸ interior_mono hsub (interior_chart M hM x)
  have hA := euclideanInteriorAtlas_isContDiffAtlas M.presentation empty
  let E : SmoothManifold M.dim .euclidean M :=
    ⟨⟨inferInstance,inferInstance,_,hA.1⟩,⟨_,maximalExtension_isMaximal hA⟩⟩
  refine ⟨E,fun x => ⟨euclideanInteriorChart (Atlas.chart M x),
    subset_maximalExtension hA ⟨_,M.compatible (chart_mem_atlas _ x),rfl⟩,?_,fun y => (M.inclusion _).symm⟩⟩
  rw [euclideanInteriorChart_source]
  refine ⟨mem_chart_source _ x,?_⟩
  change (Atlas.chart M x x).val ∈ interior (modelSet M.dim M.kind)
  exact (show extChartAt M.model x x = (Atlas.chart M x x).val from M.inclusion _ ) ▸ interior_mono hsub (interior_chart M hM x)

lemma standard_atlas (q : ℕ) : ∃ T : SmoothManifold q .euclidean (Euclidean q),
    EmbeddedData.euclideanChart q ∈ T.smoothStructure.val := by
  have hA : IsContDiffAtlas (⊤ : ℕ∞) ({EmbeddedData.euclideanChart q} : Set (ModelChart q .euclidean (Euclidean q))) := by
    refine ⟨fun x => ⟨_,rfl,mem_univ _⟩,?_⟩
    rintro _ rfl _ rfl
    apply contDiffCompatible_of_germs <;> intro x hx hy <;>
      exact LocalCoordinateExtension.self _ _ _
  exact ⟨⟨⟨inferInstance,inferInstance,_,hA.1⟩,⟨_,maximalExtension_isMaximal hA⟩⟩,
    subset_maximalExtension hA (mem_singleton _)⟩

include hM hj in
lemma chart_formula (x : M) (e : ModelChart M.dim .euclidean M)
    (hx : x ∈ e.source) (he : ∀ y, (e y).val = extChartAt M.model x y) :
    ChartContDiffAt ⊤ e (EmbeddedData.euclideanChart d) j x ∧
      ∀ v : GEO12.Tangent M x,
        FiniteRegularityData.chartDerivative e (EmbeddedData.euclideanChart d) j x
          (tangentSpaceCastModel M.model x v) = derivative M j x v := by
  have hm := mem_interior_iff_mem_nhds.mp (interior_chart M hM x)
  have ht := extChartAt_target_mem_nhdsWithin (I := M.model) x
  rw [nhdsWithin_eq_nhds.mpr hm] at ht
  let B := extChartAt M.model x
  let F := j ∘ B.symm
  have hd : ContDiffOn ℝ ∞ F B.target := by
    have h := (contMDiff_iff.mp hj.1).2 x (j x)
    rw [extChartAt_model_space_eq_id] at h
    exact h.mono (fun y hy => ⟨hy,mem_univ _⟩)
  have hg : (fun y => F (e y).val) =ᶠ[𝓝 x] j := by
    filter_upwards [extChartAt_source_mem_nhds (I := M.model) x] with y hy
    rw [he]
    exact congrArg j (B.left_inv hy)
  constructor
  · refine ⟨interior B.target,isOpen_interior,?_,F,hd.mono interior_subset,hg⟩
    change (e x).val ∈ interior B.target
    rw [he]
    exact mem_interior_iff_mem_nhds.mpr ht
  · have heq : FiniteRegularityData.chartDerivative e (EmbeddedData.euclideanChart d) j x =
        fderiv ℝ F (B x) := by
      apply FiniteRegularity.coordinateDerivative_eq e _ x hx
      refine ⟨F,?_,hg⟩
      rw [he]
      exact ((hd.contDiffAt ht).differentiableAt (by simp)).hasFDerivAt
    intro v
    rw [heq]
    have md := (hj.1 x).mdifferentiableAt (by simp)
    unfold derivative
    rw [mfderiv,ite_eq_left md,fderivWithin_of_mem_nhds hm]
    unfold writtenInExtChartAt
    rw [extChartAt_model_space_eq_id]
    rfl

include hM hj in
lemma normal_presentation :
    ∃ (E : SmoothManifold M.dim .euclidean M) (T : SmoothManifold d .euclidean (V d)),
      EmbeddedData.euclideanChart d ∈ T.smoothStructure.val ∧
      IsSmoothEmbedding E T j ∧ normalFiber E j = normal M j := by
  obtain ⟨E,hE⟩ := compatible_charts M hM
  obtain ⟨T,hT⟩ := standard_atlas d
  have hs : IsSmoothMap E T j := by
    intro x
    obtain ⟨e,he,hx,hv⟩ := hE x
    exact (manifoldContDiffAt_iff_oneChart ⊤ _ _ E.smoothStructure.property.1
      T.smoothStructure.property.1 j x).mpr
      ⟨hj.2.1.continuous.continuousAt,e,he,_,hT,hx,mem_univ _,
        (chart_formula M hM j hj x e hx hv).1⟩
  refine ⟨E,T,hT,⟨hs,hj.2.1.injective,?_,hj.2.1.toHomeomorph,fun _ => rfl⟩,?_⟩
  · intro x
    obtain ⟨e,he,hx,hv⟩ := hE x
    have h1 := manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ j (by simp) hs
    apply (MapClasses.chart_invariants E T j h1 x e _ he hT hx (mem_univ _)).2.1.mpr
    intro a b hab
    obtain ⟨u,rfl⟩ := (tangentSpaceCastModel M.model x).surjective a
    obtain ⟨v,rfl⟩ := (tangentSpaceCastModel M.model x).surjective b
    have hc := (chart_formula M hM j hj x e hx hv).2
    rw [hc,hc] at hab
    exact congrArg _ (hj.2.2 x hab)
  · funext x
    obtain ⟨e,he,hx,hv⟩ := hE x
    have hc := (chart_formula M hM j hj x e hx hv).2
    have heq : ambientTangent E j x = LinearMap.range (derivative M j x) := by
      rw [EuclideanTubular.ambientTangent_eq_chart E j T hT hs x e he hx]
      ext w
      constructor
      · rintro ⟨a,rfl⟩
        obtain ⟨u,rfl⟩ := (tangentSpaceCastModel M.model x).surjective a
        exact ⟨u,(hc u).symm⟩
      · rintro ⟨u,rfl⟩
        exact ⟨_,hc u⟩
    unfold normalFiber
    rw [heq]
    ext v
    change (∀ w ∈ LinearMap.range (derivative M j x), dotProduct v w = 0) ↔
      ∀ w ∈ LinearMap.range (derivative M j x), JointTopology.Bundles.Frames.pairing w v = 0
    simp only [dotProduct,JointTopology.Bundles.Frames.pairing,star_trivial,mul_comm]

lemma uniform_tube [CompactSpace M] (P : M → Submodule ℝ (V d))
    (U : Set {q : M × V d // q.2 ∈ P q.1}) (hu : IsOpen U)
    (hz : ∀ x : M, (⟨(x,0),Submodule.zero_mem _⟩ : {q : M × V d // q.2 ∈ P q.1}) ∈ U)
    (ho : IsOpenEmbedding (fun p : U => j p.val.val.1 + p.val.val.2)) :
    ∃ a : ℝ, 0 < a ∧ IsOpenEmbedding
      (fun p : {q : M × V d // q.2 ∈ P q.1 ∧ ‖q.2‖ < a} => j p.val.1 + p.val.2) := by
  obtain ⟨O,hO,rfl⟩ := isOpen_induced_iff.mp hu
  have hs : (Set.univ : Set M) ×ˢ ({0} : Set (V d)) ⊆ O := by
    rintro ⟨x,v⟩ ⟨_,hv⟩
    change v = 0 at hv
    subst v
    exact hz x
  obtain ⟨_,_,_,hop,h1,h2,hh⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton hO hs
  obtain ⟨a,ha,hball⟩ := Metric.mem_nhds_iff.mp (hop.mem_nhds (h2 (Set.mem_singleton 0)))
  let Z := {q : M × V d // q.2 ∈ P q.1}
  let T := {p : Z | p.val ∈ O}
  let B := {q : M × V d // q.2 ∈ P q.1 ∧ ‖q.2‖ < a}
  have hm (p : B) : p.val ∈ O := hh ⟨h1 (Set.mem_univ _),
    hball (by simpa [Metric.mem_ball] using p.property.2)⟩
  let i : B → T := fun p => ⟨⟨p.val,p.property.1⟩,hm p⟩
  have hi : IsEmbedding i := by
    apply IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _ |>.subtype_mk _)
      (continuous_subtype_val.comp continuous_subtype_val)
    exact IsEmbedding.subtypeVal
  refine ⟨a,ha,ho.comp (show IsOpenEmbedding i from ⟨hi,?_⟩)⟩
  have eq : range i = {p : T | ‖p.val.val.2‖ < a} := by
    ext p
    constructor
    · rintro ⟨z,rfl⟩
      exact z.property.2
    · intro h
      exact ⟨⟨_,p.val.property,h⟩,rfl⟩
  rw [eq]
  exact isOpen_lt (continuous_subtype_val.comp continuous_subtype_val).snd.norm continuous_const

lemma ambient_smooth {T : SmoothManifold d .euclidean (V d)}
    (hT : EmbeddedData.euclideanChart d ∈ T.smoothStructure.val)
    {W : Set (V d)} (hw : IsOpen W) (g : V d → V d)
    (hg : ManifoldSmooth (openSubsetAtlas T.smoothStructure.val W hw)
      T.smoothStructure.val (fun x : W => g x.val)) : ContDiffOn ℝ ∞ g W := by
  intro x hx
  let y : W := ⟨x,hx⟩
  let c := EmbeddedData.euclideanChart d
  let e := c.subtypeRestr (s := ⟨W,hw⟩) ⟨y⟩
  have he : y ∈ e.source := by
    rw [show e.source = _ from c.subtypeRestr_source (s := ⟨W,hw⟩) ⟨y⟩]
    exact mem_univ _
  obtain ⟨U,ho,hu,H,hH,eq⟩ := (hg y).2 e ⟨⟨y⟩,c,hT,rfl⟩ c hT he (mem_univ _)
  have h : H =ᶠ[𝓝 x] g := by
    rw [show 𝓝 x = map (Subtype.val : W → V d) (𝓝 y) from
      (hw.isOpenEmbedding_subtypeVal.map_nhds_eq y).symm]
    exact eventually_map.mpr eq
  exact ((hH.contDiffAt (ho.mem_nhds (show x ∈ U from hu))).congr_of_eventuallyEq h.symm).contDiffWithinAt

structure Foot (M : GEO12.Manifold) {d : ℕ} (j : M → V d) where
  W : Set (V d)
  op : IsOpen W
  r : C(W,M)
  s : V d → V d
  smooth : ContDiffOn ℝ ∞ s W
  mem : ∀ x, j x ∈ W
  fix : ∀ x, r ⟨_,mem x⟩ = x
  eq : ∀ y : W, s y.val = y.val - j (r y)
  normal_mem : ∀ y : W, s y.val ∈ normal M j (r y)
  line : ∀ x (v : normal M j x),
    ∀ᶠ t : ℝ in 𝓝 0, s (j x + t • v.val) = t • v.val

include hM hj in
theorem foot_exists : Nonempty (Foot M j) := by
  obtain ⟨E,T,hT,he,hn⟩ := normal_presentation M hM j hj
  obtain ⟨N,_,U,W,hu,hw,e,h⟩ := EuclideanTubular.euclidean_tubular E T hT j he
  obtain ⟨r,_,hr,hr',hf,_⟩ := h.2.2.2.2.2.2
  have hm (x : M) : j x ∈ W := h.2.2.2.1 ⟨x,rfl⟩
  let g := Function.extend (Subtype.val : W → V d) (j ∘ r) (fun _ => 0)
  have eq (p : W) : g p.val = j (r p) :=
    Subtype.val_injective.extend_apply (j ∘ r) (fun _ => 0) p
  have hg : ContDiffOn ℝ ∞ g W := by
    apply ambient_smooth hT hw
    rw [show (fun x : W => g x.val) = j ∘ r from funext eq]
    exact manifoldContDiff_comp ⊤ _ _ _ E.smoothStructure.property.1.1 _ _ hr he.1
  let s := fun y => y - g y
  have hs (y : W) : s y.val = (e.symm y).val.val.2 := by
    have ha : j (e.symm y).val.val.1 + (e.symm y).val.val.2 = y.val :=
      (h.2.2.1 (e.symm y)).symm.trans (congrArg Subtype.val (e.apply_symm_apply y))
    unfold s
    rw [eq,hr',← ha,add_sub_cancel_left]
  refine ⟨⟨W,hw,⟨r,continuous_iff_continuousAt.mpr (fun x => (hr x).1)⟩,s,
    contDiffOn_id.sub hg,hm,fun x => hf x _,fun y => congrArg (y.val - ·) (eq y),?_,?_⟩⟩
  · intro y
    change s y.val ∈ normal M j (r y)
    rw [hs,hr',← hn]
    exact (e.symm y).val.property
  · intro x v
    let a : ℝ → NormalTotal E j := fun t => ⟨(x,t • v.val),by
      change t • v.val ∈ normalFiber E j x
      rw [hn]
      exact Submodule.smul_mem _ t v.property⟩
    have ca : Continuous a := by unfold a; fun_prop
    have ha : a 0 = normalZero E j x := by
      apply Subtype.ext
      exact Prod.ext rfl (zero_smul ℝ _)
    filter_upwards [(hu.preimage ca).mem_nhds (show (0 : ℝ) ∈ a ⁻¹' U by change a 0 ∈ U; rw [ha]; exact h.1 x)] with t ht
    let p : U := ⟨a t,ht⟩
    change s (normalAddition E j p.val) = _
    rw [← h.2.2.1 p,hs,e.symm_apply_apply]

namespace Foot
variable {M : GEO12.Manifold} {j : M → V d} (L : Foot M j)

lemma zero (x : M) : L.s (j x) = 0 := by
  have h := L.eq ⟨_,L.mem x⟩
  rw [L.fix] at h
  exact h.trans (sub_self _)

lemma vertical (x : M) (v : normal M j x) :
    fderiv ℝ L.s (j x) v.val = v.val := by
  have hd := (L.smooth.contDiffAt (L.op.mem_nhds (L.mem x))).differentiableAt (by simp)
  have hc : HasDerivAt (fun t : ℝ => j x + t • v.val) v.val 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const v.val).const_add (j x))
  have h : HasFDerivAt L.s (fderiv ℝ L.s (j x)) (j x + (0 : ℝ) • v.val) := by
    simpa using hd.hasFDerivAt
  have he : (fun t : ℝ => t • v.val) =ᶠ[𝓝 0] L.s ∘ (fun t : ℝ => j x + t • v.val) :=
    EventuallyEq.symm (L.line x v)
  have h' := (h.comp_hasDerivAt 0 hc).congr_of_eventuallyEq he
  exact h'.unique (by simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v.val)

lemma tangent (hj : Embedded M j) (x : M) (v : GEO12.Tangent M x) :
    fderiv ℝ L.s (j x) (derivative M j x v) = 0 := by
  have hd := L.smooth.contDiffAt (L.op.mem_nhds (L.mem x))
  have hm : MDifferentiableAt 𝓘(ℝ,V d) 𝓘(ℝ,V d) L.s (j x) :=
    (hd.differentiableAt (by simp)).mdifferentiableAt
  have h := mfderiv_comp x hm ((hj.1 x).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,show L.s ∘ j = fun _ => (0 : V d) from funext L.zero,
    mfderiv_const] at h
  exact (congrArg (fun m => m v) h).symm

lemma normal_range [CompactSpace M] (hj : Embedded M j) (x : M) (v : V d) :
    fderiv ℝ L.s (j x) v ∈ normal M j x := by
  obtain ⟨e,he⟩ := ((NormalBundles.ambient M).2 d j hj).2 x
  obtain ⟨⟨u,w⟩,rfl⟩ := e.surjective v
  rw [he,map_add,L.tangent hj,L.vertical,zero_add]
  exact w.property

def proj (y : V d) := fderiv ℝ L.s (y - L.s y)

lemma proj_eq (y : L.W) : L.proj y.val = fderiv ℝ L.s (j (L.r y)) := by
  rw [proj,L.eq,sub_sub_cancel]

lemma proj_smooth : ContDiffOn ℝ ∞ L.proj L.W := by
  apply (L.smooth.fderiv_of_isOpen L.op (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).comp
    (contDiffOn_id.sub L.smooth)
  intro y hy
  change y - L.s y ∈ L.W
  have h : L.s y = y - j (L.r ⟨y,hy⟩) := L.eq ⟨y,hy⟩
  rw [h,sub_sub_cancel]
  exact L.mem _

variable [CompactSpace M] (hj : Embedded M j)

def coord (y : L.W) : V d →ₗ[ℝ] normal M j (L.r y) :=
  (L.proj y.val).toLinearMap.codRestrict _ (fun v => by
    change L.proj y.val v ∈ _
    rw [L.proj_eq]
    exact L.normal_range hj _ _)

lemma coord_fixed (y : L.W) (v : normal M j (L.r y)) : L.coord hj y v.val = v := by
  apply Subtype.ext
  change L.proj y.val v.val = v.val
  rw [L.proj_eq,L.vertical]

lemma coord_continuous :
    Continuous (fun p : L.W × V d =>
      (⟨(L.r p.1,(L.coord hj p.1 p.2).val),(L.coord hj p.1 p.2).property⟩ :
        {q : M × V d // q.2 ∈ normal M j q.1})) := by
  have hc : Continuous (fun p : L.W => L.proj p.val) :=
    L.proj_smooth.continuousOn.domRestrict
  exact ((L.r.continuous.comp continuous_fst).prodMk
    ((hc.comp continuous_fst).clm_apply continuous_snd)).subtype_mk _

end Foot

theorem tube_exists (R : FixedClosed n A) : ∃ a, Tube R a := by
  have := R.val.compact
  obtain ⟨E,T,hT,he,hn⟩ := normal_presentation R.val.M R.property R.val.b.emb R.val.b.regular
  obtain ⟨N,_,U,W,hu,hw,e,h⟩ := EuclideanTubular.euclidean_tubular E T hT R.val.b.emb he
  have hop : IsOpenEmbedding (fun p : U => R.val.b.emb p.val.val.1 + p.val.val.2) := by
    have eq : (fun p : U => R.val.b.emb p.val.val.1 + p.val.val.2) = Subtype.val ∘ e :=
      funext fun p => (h.2.2.1 p).symm
    rw [eq]
    exact hw.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have ht := uniform_tube R.val.M R.val.b.emb (normalFiber E R.val.b.emb) U hu h.1 hop
  rw [hn] at ht
  exact ht

end Coordinates

section Radius
variable (W : PlaneBundle ℝ X) (g : W.Metric)

theorem normSq_continuous : Continuous (Thom.normSq W g) := by
  apply continuous_sigma_iff.mpr
  intro k
  let F := W.part k
  let diag : F.Total → (F.sum F).Total := fun p => ⟨p.1,p.2,p.2⟩
  have hd : Continuous diag := by
    apply (FiberBundle.Prod.isInducing_diag F.F F.E F.F F.E).continuous_iff.mpr
    exact continuous_id.prodMk continuous_id
  exact (g k).continuous.comp hd

theorem normSq_zero (x : X) : Thom.normSq W g (W.point x 0) = 0 := by
  let k := W.rank x
  let y : Level W.rank k := ⟨x,rfl⟩
  have h := (g k).smul y 0 0 0
  simp only [zero_smul,zero_mul] at h
  exact h

def rawRadius : Thom.Augmented W g → ℝ :=
  Sum.elim (fun p => Thom.normSq W g p.val) (fun _ => 1)

theorem rawRadius_inf (p : Thom.Augmented W g) (h : Thom.atInfinity W g p) :
    rawRadius W g p = 1 := by
  cases p with
  | inl p => exact h
  | inr => rfl

def radiusSq : C(Thom.space W g,ℝ) where
  toFun := Quot.lift (rawRadius W g) (fun p q h =>
    (rawRadius_inf W g p h.1).trans (rawRadius_inf W g q h.2).symm)
  continuous_toFun := by
    apply continuous_quot_lift
    exact ((normSq_continuous W g).comp continuous_subtype_val).sumElim continuous_const

end Radius

variable (D : Stage n A)

theorem hit_iff (y : Y D) : Hit D y ↔ radiusSq (B D) D.g y = 0 := by
  constructor
  · rintro ⟨x,p,h,rfl⟩
    change Thom.normSq (B D) D.g p.val = 0
    rw [h, normSq_zero]
  · intro h
    rcases Thom.point_or_mk (B D) D.g y with rfl | ⟨p,rfl⟩
    · exact (one_ne_zero (α := ℝ) h).elim
    refine ⟨(B D).proj p.val,p,?_,rfl⟩
    change Thom.normSq (B D) D.g p.val = 0 at h
    rcases p with ⟨⟨k,⟨⟨x,hx⟩,v⟩⟩,hp⟩
    subst k
    have hv : v = 0 := by
      by_contra hn
      exact ((D.g _).pos ⟨x,rfl⟩ v hn).ne' h
    subst v
    rfl

theorem no_hit_point : ¬ Hit D (Y D).point := by
  rw [hit_iff]
  exact one_ne_zero (α := ℝ)

theorem hit_closed : IsClosed {y | Hit D y} := by
  simp_rw [hit_iff]
  exact isClosed_eq (radiusSq (B D) D.g).continuous continuous_const

theorem compact_zeros (f : Map D) :
    IsCompact {x : V (dim D) | Hit D (f.val x)} := by
  have h : IsCompact {x : S D | Hit D (f.val x)} :=
    ((hit_closed D).preimage f.val.continuous).isCompact
  apply OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' h
  rintro (_|x) hx
  · exact (no_hit_point D (f.property ▸ (show Hit D (f.val OnePoint.infty) from hx))).elim
  · exact ⟨x,rfl⟩

theorem hit_mk_iff (x : X) (v : (B D).Fiber x) (p : Thom.Disk (B D) D.g)
    (hp : p.val = (B D).point x v) : Hit D (Thom.mk (B D) D.g p) ↔ v = 0 := by
  constructor
  · intro hy
    have h : Thom.normSq (B D) D.g p.val = 0 := (hit_iff D _).mp hy
    rw [hp] at h
    by_contra hn
    exact ((D.g _).pos ⟨x,rfl⟩ v hn).ne' h
  · rintro rfl
    exact ⟨x,p,hp,rfl⟩

theorem collapse_zero_iff {f : Map D} {R : FixedClosed n A} {a : ℝ}
    (c : Collapse f R a) (h : R.val.b.ambient = dim D) (u : V (dim D)) :
    Hit D (f.val u) ↔ ∃ x, resize h (R.val.b.emb x) = u := by
  obtain ⟨_,_,hj,hc⟩ := c
  constructor
  · intro hy
    have ne : f.val u ≠ (Y D).point := fun e => no_hit_point D (e ▸ hy)
    obtain ⟨x,v,p,hu,hp,he⟩ := (hc u _ ne).mp rfl
    rw [← he] at hy
    have aux : ∀ j, j = D.j → ∀ v : (stabilized A j).Fiber (R.val.f x),
        HEq p.val ((stabilized A j).point (R.val.f x) v) → v = 0 := by
      rintro _ rfl v hv
      exact (hit_mk_iff D _ _ p (eq_of_heq hv)).mp hy
    have hv := (R.val.b.iso x).map_eq_zero_iff.mp (aux _ hj _ hp)
    subst v
    exact ⟨x, by simpa [compress] using hu⟩
  · rintro ⟨x,rfl⟩
    let y := R.val.f x
    let p : Thom.Disk (B D) D.g :=
      ⟨(B D).point y 0, by rw [normSq_zero]; exact zero_le_one⟩
    have hy : Hit D (Thom.mk (B D) D.g p) := ⟨y,p,rfl,rfl⟩
    have ne : Thom.mk (B D) D.g p ≠ (Y D).point :=
      fun e => no_hit_point D (e ▸ hy)
    have aux : ∀ j, j = D.j → HEq p.val ((stabilized A j).point y 0) := by
      rintro _ rfl
      rfl
    have he := (hc (resize h (R.val.b.emb x)) _ ne).mpr
      ⟨x,0,p,by simp [compress],by rw [map_zero]; exact aux _ hj,rfl⟩
    rw [he]
    exact hy

theorem compress_small {d : ℕ} {a : ℝ} (ha : 0 < a) (v : V d)
    (hv : ‖v‖ ≤ a/2) : compress a v = v := by
  rw [compress,max_eq_left (sub_nonpos.mpr hv),add_zero,div_self ha.ne',one_smul]

section Inverse
open Topology
open scoped ContDiff
variable {D : Stage n A} (R : FixedClosed n A)

abbrev N (x : R.val.M) := normal R.val.M R.val.b.emb x
abbrev Feet := Foot R.val.M R.val.b.emb

structure Mark (D : Stage n A) where
  e : ∀ x, N R x ≃ₗ[ℝ] (B D).Fiber (R.val.f x)
  continuous : Continuous (fun p : {z : R.val.M × V R.val.b.ambient // z.2 ∈ N R z.1} =>
    (B D).point (R.val.f p.val.1) (e p.val.1 ⟨p.val.2,p.property⟩))
  same : ∀ x v, HEq (e x v) (R.val.b.iso x v)
  point : ∀ x v, HEq ((B D).point (R.val.f x) (e x v))
      ((stabilized A R.val.b.extra).point (R.val.f x) (R.val.b.iso x v))

lemma mark_exists (hs : R.val.b.extra = D.j) : Nonempty (Mark R D) := by
  have aux : ∀ k, k = D.j → ∀ (e : ∀ x, N R x ≃ₗ[ℝ] (stabilized A k).Fiber (R.val.f x)),
      Continuous (fun p : {z : R.val.M × V R.val.b.ambient // z.2 ∈ N R z.1} =>
        (stabilized A k).point (R.val.f p.val.1) (e p.val.1 ⟨p.val.2,p.property⟩)) →
      (∀ x v, HEq (e x v) (R.val.b.iso x v)) →
      (∀ x v, HEq ((stabilized A k).point (R.val.f x) (e x v))
        ((stabilized A R.val.b.extra).point (R.val.f x) (R.val.b.iso x v))) →
      Nonempty (Mark R D) := by
    rintro _ rfl e h h1 h2
    exact ⟨⟨e,h,h1,h2⟩⟩
  exact aux _ hs R.val.b.iso R.val.b.forward (fun _ _ => HEq.rfl) (fun _ _ => HEq.rfl)

variable (L : Feet R) (m : Mark R D)

def displacement (p : L.W) : N R (L.r p) := ⟨L.s p.val,L.normal_mem p⟩

def vectorAt (p : L.W) : (B D).Total :=
  (B D).point (R.val.f (L.r p)) (m.e (L.r p) (displacement R L p))

set_option maxHeartbeats 900000 in
lemma vectorAt_continuous : Continuous (vectorAt R L m) := by
  let i : L.W → {p : R.val.M × V R.val.b.ambient // p.2 ∈ N R p.1} :=
    fun p => ⟨(L.r p,L.s p.val),L.normal_mem p⟩
  have hi : Continuous i := (L.r.continuous.prodMk
    L.smooth.continuousOn.domRestrict).subtype_mk _
  have ht := m.continuous.comp hi
  exact ht

lemma germ_domain {a : ℝ} (ha : 0 < a) :
    ∃ U : Set (V R.val.b.ambient), IsOpen U ∧ (∀ x, R.val.b.emb x ∈ U) ∧
      ∃ h : U ⊆ L.W, ∀ p : U, ‖L.s p.val‖ < a/2 ∧
        Thom.normSq (B D) D.g (vectorAt R L m (Set.inclusion h p)) < 1 := by
  let T := {p : L.W | ‖L.s p.val‖ < a/2 ∧ Thom.normSq (B D) D.g (vectorAt R L m p) < 1}
  have ho : IsOpen T := (isOpen_lt L.smooth.continuousOn.domRestrict.norm continuous_const).inter
    (isOpen_lt ((normSq_continuous _ _).comp (vectorAt_continuous R L m)) continuous_const)
  have h : Subtype.val '' T ⊆ L.W := by rintro _ ⟨p,_,rfl⟩; exact p.property
  refine ⟨Subtype.val '' T,L.op.isOpenMap_subtype_val T ho,?_,h,?_⟩
  · intro x
    let p : L.W := ⟨_,L.mem x⟩
    have hz : displacement R L p = 0 := Subtype.ext (L.zero x)
    refine ⟨p,⟨?_,?_⟩,rfl⟩
    · change ‖L.s (R.val.b.emb x)‖ < a/2
      rw [L.zero,norm_zero]
      exact half_pos ha
    · rw [vectorAt,hz,map_zero,normSq_zero]
      exact zero_lt_one
  · rintro ⟨_,p,hp,rfl⟩
    exact hp

section ModelConstruction
variable {U : Set (V R.val.b.ambient)} (ho : IsOpen U) (h : U ⊆ L.W)
local instance compactM : CompactSpace R.val.M := R.val.compact

def decodeAt (p : L.W) : V R.val.b.ambient →ₗ[ℝ] (B D).Fiber (R.val.f (L.r p)) :=
  (m.e (L.r p)).toLinearMap.comp (L.coord R.val.b.regular p)

lemma decode_fixed (p : L.W) (v : N R (L.r p)) :
    decodeAt R L m p v.val = m.e (L.r p) v := by
  change m.e _ (L.coord R.val.b.regular p v.val) = _
  rw [L.coord_fixed]

def footModel (ho : IsOpen U) (h : U ⊆ L.W) : Model D (V R.val.b.ambient) where
  U := U
  op := ho
  m := R.val.b.ambient
  P := L.proj
  smoothP := L.proj_smooth.mono h
  idem y hy v := by
    have he : L.proj y = _ := L.proj_eq ⟨y,h hy⟩
    rw [he]
    exact L.vertical _ ⟨_,L.normal_range R.val.b.regular _ _⟩
  base := ⟨fun p => R.val.f (L.r (Set.inclusion h p)),
    R.val.f.continuous.comp (L.r.continuous.comp (continuous_inclusion h))⟩
  decode p := decodeAt R L m (Set.inclusion h p)
  continuous := m.continuous.comp ((L.coord_continuous R.val.b.regular).comp
    (((continuous_inclusion h).comp continuous_fst).prodMk continuous_snd))
  onto p := by
    intro w
    obtain ⟨v,rfl⟩ := (m.e (L.r (Set.inclusion h p))).surjective w
    exact ⟨v.val,decode_fixed R L m _ v⟩
  kernel p v := by
    let u := Set.inclusion h p
    change m.e (L.r u) (L.coord R.val.b.regular u v) = 0 ↔ _
    rw [LinearEquiv.map_eq_zero_iff]
    exact ⟨fun hv => congrArg Subtype.val hv,fun hv => Subtype.ext hv⟩
  s := L.s
  smooth := L.smooth.mono h
  section_mem y hy := by
    have he : L.proj y = _ := L.proj_eq ⟨y,h hy⟩
    rw [he]
    exact L.vertical _ (displacement R L ⟨y,h hy⟩)
  transverse y _ hy := by rw [Foot.proj,hy,sub_zero]
end ModelConstruction

def Marked {d : ℕ} (K : Model D (V d)) (x : V d) (y : X)
    {I T : Type} (v : I → V d) (w : I → T) : Prop :=
  ∃ h : x ∈ K.U, K.s x = 0 ∧ K.base ⟨x,h⟩ = y ∧
    ∀ i, HEq (K.decode ⟨x,h⟩ (fderiv ℝ K.s x (v i))) (w i)

lemma resize_model {d e : ℕ} (he : d = e) (K : Model D (V d)) :
    ∃ K' : Model D (V e),
      (∀ x y, Presents K x y → Presents K' (resize he x) y) ∧
      ∀ (x : V d) (y : X) {I T : Type} (v : I → V d) (w : I → T),
        Marked K x y v w → Marked K' (resize he x) y (resize he ∘ v) w := by
  subst e
  exact ⟨K,fun _ _ h => h,fun _ _ _ _ _ _ h => h⟩

lemma foot_marked {U : Set (V R.val.b.ambient)} (ho : IsOpen U) (h : U ⊆ L.W)
    (x : R.val.M) (hx : R.val.b.emb x ∈ U) :
    Marked (footModel R L m ho h) (R.val.b.emb x) (R.val.f x)
      (fun v : N R x => v.val) (R.val.b.iso x) := by
  let p : L.W := ⟨_,L.mem x⟩
  refine ⟨hx,L.zero x,congrArg R.val.f (L.fix x),?_⟩
  intro v
  change HEq (decodeAt R L m p (fderiv ℝ L.s (R.val.b.emb x) v.val)) (R.val.b.iso x v)
  rw [L.vertical]
  have aux : ∀ y, L.r p = y → ∀ u : N R y, HEq (decodeAt R L m p u.val) (R.val.b.iso y u) := by
    rintro _ rfl u
    rw [decode_fixed]
    exact m.same _ _
  exact aux _ (L.fix x) v

set_option maxHeartbeats 1000000 in
theorem inverse : inverseType := by
  intro X _ _ n A D f R a c
  have hloc := collapse_zero_iff D c
  obtain ⟨ht,h,hs,hc⟩ := c
  obtain ⟨L⟩ := foot_exists R.val.M R.property R.val.b.emb R.val.b.regular
  obtain ⟨m⟩ := mark_exists R hs
  obtain ⟨U,ho,hm,hi,hu⟩ := germ_domain R L m ht.1
  obtain ⟨K,hp,hk⟩ := resize_model h (footModel R L m ho hi)
  refine ⟨⟨h,hs,K,?_,hloc h,?_⟩⟩
  · intro u
    obtain ⟨y,rfl⟩ := FixedZeroTrace.resize_onto h u
    apply hp
    constructor
    · intro hy
      obtain ⟨x,hx⟩ := (hloc h _).mp hy
      have hyx : R.val.b.emb x = y := by
        have inj : ∀ d e (h : d = e), Function.Injective (resize h) := by
          rintro d _ rfl
          exact Function.injective_id
        exact inj _ _ h hx
      exact hyx ▸ hm x
    intro hy
    let p : L.W := ⟨y,hi hy⟩
    have hq : Thom.normSq (B D) D.g (vectorAt R L m p) < 1 := (hu ⟨y,hy⟩).2
    let q : Thom.Disk (B D) D.g := ⟨_,hq.le⟩
    have hn : Thom.mk (B D) D.g q ≠ (Y D).point :=
      fun he => hq.ne ((Thom.mk_eq_point_iff _ _ _).mp he)
    refine ⟨q,hq,?_,?_⟩
    · change vectorAt R L m p = (B D).point (R.val.f (L.r p))
        (decodeAt R L m p (displacement R L p).val)
      rw [decode_fixed]
      rfl
    · symm
      apply (hc _ _ hn).mpr
      refine ⟨L.r p,displacement R L p,q,?_,m.point _ _,rfl⟩
      change resize h (R.val.b.emb (L.r p) + compress a (L.s y)) = _
      rw [compress_small ht.1 _ (hu ⟨y,hy⟩).1.le,
        show L.s y = y - R.val.b.emb (L.r p) from L.eq p,add_sub_cancel]
  · intro x
    exact hk _ _ _ _ (foot_marked R L m ho hi x (hm x))
end Inverse
theorem compress_bound {d : ℕ} {a : ℝ} (ha : 0 < a) (v : V d) :
    ‖compress a v‖ < a := by
  by_cases hv : ‖v‖ ≤ a/2
  · rw [compress_small ha _ hv]
    linarith
  rw [compress,max_eq_right (by linarith : 0 ≤ ‖v‖ - a/2),norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos ha (by linarith)),div_mul_eq_mul_div,div_lt_iff₀ (by linarith)]
  exact mul_lt_mul_of_pos_left (by linarith) ha

theorem compact_trace {f g : Map D} {H : C(Time × S D,Y D)}
    (hH : BasedPath D f g H) :
    IsCompact {p : Time × V (dim D) | Hit D (H (p.1,p.2))} := by
  have h : IsCompact {p : Time × S D | Hit D (H p)} :=
    ((hit_closed D).preimage H.continuous).isCompact
  apply (Topology.IsInducing.id.prodMap
    OnePoint.isOpenEmbedding_coe.isInducing).isCompact_preimage' h
  rintro ⟨t,_|x⟩ hx
  · change Hit D (H (t,OnePoint.infty)) at hx
    rw [hH.2.2] at hx
    exact (no_hit_point D hx).elim
  · exact ⟨(t,x),rfl⟩

section Chart
variable (W : PlaneBundle ℝ X) (g : W.Metric)

abbrev InteriorDisk := {p : Thom.Disk W g // Thom.normSq W g p.val < 1}

def chart : C(InteriorDisk W g,Thom.space W g) :=
  ⟨fun p => Thom.mk W g p.val,(Thom.mk W g).continuous.comp continuous_subtype_val⟩

def includeDisk (p : InteriorDisk W g) : Thom.Augmented W g := Sum.inl p.val

theorem chart_unique (p : InteriorDisk W g) (q : Thom.Augmented W g)
    (h : chart W g p = Quot.mk _ q) : includeDisk W g p = q := by
  let test : Thom.space W g → Prop := Quot.lift (fun z => includeDisk W g p = z)
    (fun a b hab => by
      have hn : ¬Thom.atInfinity W g (includeDisk W g p) := p.property.ne
      exact propext ⟨fun e => (hn (e.symm ▸ hab.1)).elim,fun e => (hn (e.symm ▸ hab.2)).elim⟩)
  have ht : test (chart W g p) := rfl
  rw [h] at ht
  exact ht

theorem chart_open : Topology.IsOpenEmbedding (chart W g) := by
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (chart W g).continuous
  · intro p q h
    exact Subtype.ext (Sum.inl.inj (chart_unique W g p (includeDisk W g q) h))
  intro U hu
  let q : Thom.Augmented W g → Thom.space W g := Quot.mk _
  have hq : Topology.IsQuotientMap q := isQuotientMap_quot_mk
  rw [← hq.isOpen_preimage]
  have eq : q ⁻¹' (chart W g '' U) = includeDisk W g '' U := by
    ext z
    constructor
    · rintro ⟨p,hp,e⟩
      exact ⟨p,hp,chart_unique W g p z e⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p,hp,rfl⟩
  rw [eq]
  have ho : IsOpen {p : Thom.Disk W g | Thom.normSq W g p.val < 1} :=
    isOpen_lt ((normSq_continuous W g).comp continuous_subtype_val) continuous_const
  exact (isOpenMap_inl.comp ho.isOpenEmbedding_subtypeVal.isOpenMap) U hu

theorem chart_range : Set.range (chart W g) = {(Thom.space W g).point}ᶜ := by
  ext y
  constructor
  · rintro ⟨p,rfl⟩
    exact fun h => p.property.ne ((Thom.mk_eq_point_iff W g p.val).mp h)
  · intro h
    rcases Thom.point_or_mk W g y with e | ⟨p,rfl⟩
    · exact (h e).elim
    exact ⟨⟨p,lt_of_le_of_ne p.property (fun e => h ((Thom.mk_eq_point_iff W g p).mpr e))⟩,rfl⟩

end Chart

open FixedZeroClosed (scale scale_continuous)
section Radial
open Bundle Filter Topology
variable (W : PlaneBundle ℝ X) (g : W.Metric)

theorem normSq_scale (p : W.Total) (a : ℝ) :
    Thom.normSq W g (scale W p a) = a^2 * Thom.normSq W g p := by
  let m := g p.1
  have h (u v : (W.part p.1).E p.2.1) : m.inner p.2.1 u v = m.inner p.2.1 v u := by
    simpa using m.symm p.2.1 u v
  change m.inner p.2.1 (a • p.2.2) (a • p.2.2) = a^2 * m.inner p.2.1 p.2.2 p.2.2
  rw [m.smul,h _ p.2.2,m.smul,pow_two,mul_assoc]

/-- The denominator is one below b, and at the final time equals the
radius above 2b. The square root cutoff keeps every point in the disk. -/
def denominator (b q : ℝ) (t : Time) :=
  max (Real.sqrt q) (1 - t.val * min 1 (max 0 ((q-b)/b)))

theorem denominator_pos {b : ℝ} (hb : 0 < b) (q : ℝ) (t : Time) :
    0 < denominator b q t := by
  by_cases h : q ≤ b
  · have hn : (q-b)/b ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le
    unfold denominator
    rw [max_eq_left hn,min_eq_right zero_le_one,mul_zero,sub_zero]
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  · exact lt_of_lt_of_le (Real.sqrt_pos.mpr (by linarith)) (le_max_left _ _)

theorem denominator_one {b q : ℝ} (hb : 0 < b) (hq : q ≤ 1) (t : Time)
    (h : t = 0 ∨ q ≤ b ∨ q = 1) : denominator b q t = 1 := by
  have hs : Real.sqrt q ≤ 1 := by simpa using Real.sqrt_le_sqrt hq
  unfold denominator
  rcases h with rfl|h|rfl
  · simp [max_eq_right hs]
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hb.le),
      min_eq_right zero_le_one,mul_zero,sub_zero,max_eq_right hs]
  · rw [Real.sqrt_one,max_eq_left]
    exact sub_le_self _ (mul_nonneg t.property.1 (le_min zero_le_one (le_max_left _ _)))

variable {b : ℝ} (hb : 0 < b)
include hb in
theorem scale_disk (p : Thom.Disk W g) (t : Time) :
    Thom.normSq W g (scale W p.val (denominator b (Thom.normSq W g p.val) t)⁻¹) ≤ 1 := by
  rw [normSq_scale,inv_pow,inv_mul_le_iff₀ (pow_pos (denominator_pos hb _ _) _),mul_one]
  exact ((le_max_left _ 0).trans Real.sq_sqrt'.ge).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) _)

def pushDisk (hb : 0 < b) : C(Thom.Disk W g × Time,Thom.Disk W g) where
  toFun z := ⟨_,scale_disk W g hb z.1 z.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine (scale_continuous W).comp (f := fun z : Thom.Disk W g × Time => (z.1.val,(denominator b (Thom.normSq W g z.1.val) z.2)⁻¹)) ?_
    refine (continuous_fst.subtype_val).prodMk ?_
    apply Continuous.inv₀ _ (fun z => (denominator_pos hb _ _).ne')
    have hq := (normSq_continuous W g).comp
      (continuous_subtype_val.comp (continuous_fst (Y := Time) (X := Thom.Disk W g)))
    unfold denominator
    fun_prop

theorem pushDisk_fixed (hb : 0 < b) (p : Thom.Disk W g) (t : Time)
    (h : t = 0 ∨ Thom.normSq W g p.val ≤ b ∨ Thom.normSq W g p.val = 1) :
    pushDisk W g hb (p,t) = p := by
  apply Subtype.ext
  change scale W p.val (denominator b (Thom.normSq W g p.val) t)⁻¹ = p.val
  rw [denominator_one hb p.property t h,inv_one]
  simp [scale]

theorem pushDisk_outer (hb : 0 < b) (p : Thom.Disk W g)
    (h : 2*b ≤ Thom.normSq W g p.val) :
    pushDisk W g hb (p,1) ∈ Thom.boundary W g := by
  let q := Thom.normSq W g p.val
  have hq : 0 < q := by unfold q; linarith
  have hm : 1 ≤ (q-b)/b := (le_div_iff₀ hb).mpr (by unfold q; linarith)
  have hd : denominator b q 1 = Real.sqrt q := by
    unfold denominator
    rw [min_eq_left (hm.trans (le_max_right _ _))]
    change max _ (1 - (1 : ℝ) * 1) = _
    rw [one_mul,sub_self,max_eq_left (Real.sqrt_nonneg _)]
  change Thom.normSq W g (scale W p.val (denominator b q 1)⁻¹) = 1
  rw [normSq_scale,hd,inv_pow,Real.sq_sqrt hq.le]
  exact inv_mul_cancel₀ hq.ne'

def rawPush (hb : 0 < b) : C(Thom.Augmented W g,C(Time,Thom.space W g)) :=
  let c := ContinuousMap.curry ((Thom.mk W g).comp (pushDisk W g hb))
  ⟨Sum.elim c (fun _ => ContinuousMap.const _ (Thom.space W g).point),
    c.continuous.sumElim continuous_const⟩

theorem rawPush_inf (hb : 0 < b) (p : Thom.Augmented W g) (h : Thom.atInfinity W g p) :
    rawPush W g hb p = ContinuousMap.const _ (Thom.space W g).point := by
  cases p with
  | inr => rfl
  | inl p =>
    ext t
    change Thom.mk W g (pushDisk W g hb (p,t)) = (Thom.space W g).point
    rw [pushDisk_fixed W g hb p t (.inr (.inr h))]
    exact (Thom.mk_eq_point_iff W g p).mpr h

def radial (hb : 0 < b) : C(Thom.space W g,C(Time,Thom.space W g)) where
  toFun := Quot.lift (rawPush W g hb) (fun p q h =>
    (rawPush_inf W g hb p h.1).trans (rawPush_inf W g hb q h.2).symm)
  continuous_toFun := continuous_quot_lift _ (rawPush W g hb).continuous

theorem radial_fixed (hb : 0 < b) (y : Thom.space W g) (t : Time)
    (h : t = 0 ∨ radiusSq W g y ≤ b) : radial W g hb y t = y := by
  rcases Thom.point_or_mk W g y with rfl | ⟨p,rfl⟩
  · rfl
  exact congrArg (Thom.mk W g) (pushDisk_fixed W g hb p t (h.imp_right Or.inl))

theorem radial_outer (hb : 0 < b) (y : Thom.space W g)
    (h : 2*b ≤ radiusSq W g y) : radial W g hb y 1 = (Thom.space W g).point := by
  rcases Thom.point_or_mk W g y with rfl | ⟨p,rfl⟩
  · rfl
  exact (Thom.mk_eq_point_iff W g _).mpr (pushDisk_outer W g hb p h)

end Radial

theorem positive_off_zero {y : Y D} (h : ¬ Hit D y) :
    0 < radiusSq (B D) D.g y := by
  rcases Thom.point_or_mk (B D) D.g y with rfl | ⟨p,rfl⟩
  · exact zero_lt_one
  rcases p with ⟨⟨k,⟨⟨x,hx⟩,v⟩⟩,hp⟩
  subst k
  exact (D.g _).pos ⟨x,rfl⟩ v (by rintro rfl; exact h ⟨x,_,rfl,rfl⟩)

theorem cutoff {Z : Type} [TopologicalSpace Z] (f : C(Z,Y D))
    (K : Set Z) (hc : IsCompact K) (hne : ∀ x ∈ K, ¬ Hit D (f x)) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ K, 2*b ≤ radiusSq (B D) D.g (f x) := by
  by_cases h : K.Nonempty
  · obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn h
      (((radiusSq (B D) D.g).continuous.comp f.continuous).continuousOn)
    refine ⟨radiusSq (B D) D.g (f x) / 2,half_pos (positive_off_zero D (hne x hx)),?_⟩
    intro y hy
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hmin hy
  exact ⟨1,zero_lt_one,fun x hx => (h ⟨x,hx⟩).elim⟩

/-- Collapse all of the complement simultaneously, without changing the germ at the zeros. -/
theorem localize (f : Map D) (U : Set (S D)) (ho : IsOpen U)
    (hu : ∀ x, Hit D (f.val x) → x ∈ U) :
    ∃ (g : Map D) (H : C(Time × S D,Y D)) (V : Set (S D)),
      BasedPath D f g H ∧ IsOpen V ∧ (∀ x, Hit D (f.val x) → x ∈ V) ∧
      (∀ t, ∀ x ∈ V, H (t,x) = f.val x) ∧
      ∀ x ∉ U, g.val x = (Y D).point := by
  obtain ⟨b,hb,hk⟩ := cutoff D f.val Uᶜ ho.isClosed_compl.isCompact
    (fun x hx h => hx (hu x h))
  let P := radial (B D) D.g hb
  let H : C(Time × S D,Y D) := ⟨fun z => P (f.val z.2) z.1,by fun_prop⟩
  have based (t : Time) : H (t,OnePoint.infty) = (Y D).point := by
    change P (f.val OnePoint.infty) t = _
    rw [f.property]
    rfl
  let g : Map D := ⟨⟨fun x => H (1,x), by fun_prop⟩, based 1⟩
  refine ⟨g,H,{x | radiusSq (B D) D.g (f.val x) < b},
    ⟨fun x => radial_fixed _ _ hb _ _ (.inl rfl),fun _ => rfl,based⟩,
    isOpen_lt ((radiusSq _ _).continuous.comp f.val.continuous) continuous_const,
    fun x hx => ?_,fun t x hx => radial_fixed _ _ hb _ _ (.inr (le_of_lt hx)),
    fun x hx => radial_outer _ _ hb _ (hk x hx)⟩
  exact ((hit_iff D _).mp hx).trans_lt hb

/-- Reparametrization homotopy to a path constant on the two outer quarters. -/
def flatten (t : Time) : Time :=
  ⟨max 0 (min 1 (2*t.val - 1/2)),le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

def clock (s t : Time) : Time :=
  ⟨(1-s.val)*t.val + s.val*(flatten t).val,by
    have h := s.property
    have ht := t.property
    have hf := (flatten t).property
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) ht.1) (mul_nonneg h.1 hf.1)
    · nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr ht.2),
        mul_nonneg h.1 (sub_nonneg.mpr hf.2)]⟩

theorem flat_left {t : Time} (h : t.val < 1/4) : (flatten t).val = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem flat_right {t : Time} (h : 1-t.val < 1/4) : (flatten t).val = 1 := by
  change max 0 (min 1 (2*t.val - 1/2)) = 1
  rw [min_eq_left (by linarith : 1 ≤ 2*t.val - 1/2),max_eq_right zero_le_one]

theorem collar_path {f g : Map D} {H : C(Time × S D,Y D)} (h : BasedPath D f g H) :
    ∃ K : C(Time × Time × S D,Y D),
      (∀ z, K (0,z) = H z) ∧
      (∀ s, BasedPath D f g ⟨fun z => K (s,z),by fun_prop⟩) ∧
      (∀ b : ℝ, 0 < b → Ends H f g b →
        ∀ s, Ends ⟨fun z => K (s,z),by fun_prop⟩ f g (min (1/4) b)) ∧
      Ends ⟨fun z => K (1,z),by fun_prop⟩ f g (1/4) := by
  have hc : Continuous fun p : Time × Time => clock p.1 p.2 := by
    unfold clock flatten
    fun_prop
  let K : C(Time × Time × S D,Y D) :=
    ⟨fun z => H (clock z.1 z.2.1,z.2.2),
      H.continuous.comp ((hc.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)⟩
  have c0 (t : Time) : clock 0 t = t := Subtype.ext (by simp [clock])
  have c1 (t : Time) : clock 1 t = flatten t := Subtype.ext (by simp [clock])
  have l (s : Time) : clock s 0 = 0 := by
    apply Subtype.ext
    simp [clock,flat_left (t := 0) (by norm_num)]
  have r (s : Time) : clock s 1 = 1 := by
    apply Subtype.ext
    simp [clock,flat_right (t := 1) (by norm_num)]
  refine ⟨K,?_,?_,?_,?_⟩
  · rintro ⟨t,x⟩
    exact congrArg (fun u => H (u,x)) (c0 t)
  · intro s
    exact ⟨fun x => (congrArg (fun u => H (u,x)) (l s)).trans (h.1 x),
      fun x => (congrArg (fun u => H (u,x)) (r s)).trans (h.2.1 x),
      fun t => h.2.2 (clock s t)⟩
  · intro b _ he s t x
    constructor
    · intro ht
      apply (he (clock s t) x).1
      change (1-s.val)*t.val + s.val*(flatten t).val < b
      rw [flat_left (lt_min_iff.mp ht).1]
      nlinarith [s.property.1,t.property.1,(lt_min_iff.mp ht).2]
    · intro ht
      apply (he (clock s t) x).2
      change 1 - ((1-s.val)*t.val + s.val*(flatten t).val) < b
      rw [flat_right (lt_min_iff.mp ht).1]
      nlinarith [s.property.1,t.property.2,(lt_min_iff.mp ht).2]
  · intro t x
    exact ⟨fun ht => (congrArg (fun u => H (u,x))
        ((c1 t).trans (show flatten t = 0 from Subtype.ext (flat_left ht)))).trans (h.1 x),
      fun ht => (congrArg (fun u => H (u,x))
        ((c1 t).trans (show flatten t = 1 from Subtype.ext (flat_right ht)))).trans (h.2.1 x)⟩

theorem lift_interior {Z : Type} [TopologicalSpace Z] (f : C(Z,Y D)) :
    ∃ U : Set Z, IsOpen U ∧ (∀ x, Hit D (f x) → x ∈ U) ∧
      ∃ s : C(U,InteriorDisk (B D) D.g), ∀ x : U, chart (B D) D.g (s x) = f x := by
  let U := f ⁻¹' Set.range (chart (B D) D.g)
  refine ⟨U,(chart_open _ _).isOpen_range.preimage f.continuous,?_,?_⟩
  · intro x hx
    change f x ∈ Set.range _
    rw [chart_range]
    exact fun h => no_hit_point D (h ▸ hx)
  · have aux : ∀ x : U, ∃ p, chart (B D) D.g p = f x := fun x => x.property
    choose s hs using aux
    have hc : Continuous s := by
      rw [(chart_open _ _).isEmbedding.continuous_iff]
      exact (f.continuous.comp continuous_subtype_val).congr (fun x => (hs x).symm)
    exact ⟨⟨s,hc⟩,hs⟩

section Scaling
variable {D} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Model D E)

private def clip (s : ℝ) := max 0 (min 1 s)

private lemma clipped (s : ℝ) : clip s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

/-- Continuous extension of the rescaled section difference to scale zero. -/
def zoom (x v : E) (t : ℝ) : V L.m :=
  ∫ s in (0 : ℝ)..1, fderiv ℝ L.s (x + clip s • (t • v)) v

lemma zoom_zero (x v : E) : zoom L x v 0 = fderiv ℝ L.s x v := by
  simp [zoom, intervalIntegral.integral_const]

lemma zoom_continuous {Z : Type} [TopologicalSpace Z] {x v : Z → E} {t : Z → ℝ}
    (hx : Continuous x) (hv : Continuous v) (ht : Continuous t)
    (hu : ∀ z r, r ∈ Set.Icc (0 : ℝ) 1 → x z + r • (t z • v z) ∈ L.U) :
    Continuous (fun z => zoom L (x z) (v z) (t z)) := by
  unfold zoom
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  have hc : Continuous (fun z : Z × ℝ => x z.1 + clip z.2 • (t z.1 • v z.1)) := by
    unfold clip
    fun_prop
  exact ((L.smooth.continuousOn_fderiv_of_isOpen L.op (by simp)).comp_continuous hc
    (fun z => hu z.1 _ (clipped z.2))).clm_apply (hv.comp continuous_fst)

lemma zoom_mul (x v : E) (t : ℝ)
    (hu : ∀ r ∈ Set.Icc (0 : ℝ) 1, x + r • (t • v) ∈ L.U) :
    t • zoom L x v t = L.s (x + t • v) - L.s x := by
  let c := fun r : ℝ => x + r • (t • v)
  have hc : Continuous c := by unfold c; fun_prop
  have hmem : Set.MapsTo c (Set.uIcc 0 1) L.U := by
    rw [Set.uIcc_of_le zero_le_one]
    exact hu
  have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (L.s ∘ c) (fderiv ℝ L.s (c r) (t • v)) r := by
    intro r hr
    have h := (L.smooth.differentiableOn (by simp) _ (hmem hr)).differentiableAt
      (L.op.mem_nhds (hmem hr))
    apply h.hasFDerivAt.comp_hasDerivAt
    simpa [c] using (((hasDerivAt_id' r).smul_const (t • v)).const_add x)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((L.smooth.continuousOn_fderiv_of_isOpen L.op (by simp)).comp hc.continuousOn hmem).clm_apply
      continuousOn_const).intervalIntegrable
  simp only [Function.comp_apply,c,one_smul,zero_smul,add_zero] at hi
  unfold zoom
  rw [← intervalIntegral.integral_smul,← hi]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [Set.uIcc_of_le zero_le_one] at hr
  simp only [clip,min_eq_right hr.2,max_eq_right hr.1,map_smul]

lemma zoom_section (x v : E) (t : ℝ) (hx : L.s x = 0)
    (hu : ∀ r ∈ Set.Icc (0 : ℝ) 1, x + r • (t • v) ∈ L.U) :
    L.P (x + t • v) (zoom L x v t) = zoom L x v t := by
  by_cases ht : t = 0
  · subst t
    have hm : x ∈ L.U := by simpa using hu 0 (Set.left_mem_Icc.mpr zero_le_one)
    have hr : fderiv ℝ L.s x v ∈ Set.range (L.P x) := by
      rw [← L.transverse x hm hx]
      exact ⟨v,rfl⟩
    obtain ⟨w,hw⟩ := hr
    rw [zoom_zero,zero_smul,add_zero,← hw,L.idem x hm]
  have hm : x + t • v ∈ L.U := by simpa using hu 1 (Set.right_mem_Icc.mpr zero_le_one)
  apply smul_right_injective _ ht
  dsimp only
  rw [← map_smul, zoom_mul L x v t hu,hx,sub_zero,L.section_mem _ hm]
end Scaling

section NormalZoom
variable {D} {f : Map D} {R : FixedClosed n A} (F : Regular f R)

def center (x : R.val.M) := resize F.spatial (R.val.b.emb x)

lemma center_continuous : Continuous (center F) := by
  exact continuous_pi fun i => (continuous_apply (Fin.cast F.spatial.symm i)).comp R.val.b.regular.2.1.continuous

lemma center_zero (x : R.val.M) :
    center F x ∈ F.L.U ∧ F.L.s (center F x) = 0 := by
  obtain ⟨h,hz,_⟩ := F.marking x
  exact ⟨h,hz⟩

lemma uniform_domain :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : R.val.M, ∀ v : V (dim D), ‖v‖ < δ →
      center F x + v ∈ F.L.U := by
  have := R.val.compact
  let c := fun z : R.val.M × V (dim D) => center F z.1 + z.2
  have hc : Continuous c := ((center_continuous F).comp continuous_fst).add continuous_snd
  have hs : (Set.univ : Set R.val.M) ×ˢ ({0} : Set (V (dim D))) ⊆ c ⁻¹' F.L.U := by
    rintro ⟨x,v⟩ ⟨_,hv⟩
    change v = 0 at hv
    subst v
    exact show center F x + 0 ∈ F.L.U by simpa using (center_zero F x).1
  obtain ⟨_,_,_,ho,ha,hb,hh⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (F.L.op.preimage hc) hs
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hb (Set.mem_singleton 0)))
  exact ⟨δ,hδ,fun x v hv => hh (a := (x,v))
    ⟨ha (Set.mem_univ x),hball (by simpa [Metric.mem_ball] using hv)⟩⟩

lemma normal_zoom_initial (x : R.val.M) (v : normal R.val.M R.val.b.emb x)
    (h : center F x ∈ F.L.U) :
    HEq (F.L.decode ⟨center F x,h⟩
      (zoom F.L (center F x) (resize F.spatial v.val) 0)) (R.val.b.iso x v) := by
  rw [zoom_zero]
  obtain ⟨_,_,_,hm⟩ := F.marking x
  exact hm v

lemma resize_inj {d e : ℕ} (h : d = e) : Function.Injective (resize h) := by
  subst e
  exact Function.injective_id

lemma normal_unique {a : ℝ} (ha : Tube R a) (x : R.val.M)
    (v : V R.val.b.ambient) (hn : v ∈ normal R.val.M R.val.b.emb x)
    (hv : ‖v‖ < a) (hz : Hit D (f.val (center F x + resize F.spatial v))) :
    v = 0 := by
  obtain ⟨y,hy⟩ := (F.locus _).mp hz
  have he : R.val.b.emb y = R.val.b.emb x + v := resize_inj F.spatial hy
  have eq := ha.2.injective (a₁ := ⟨(x,v),hn,hv⟩)
    (a₂ := ⟨(y,0),Submodule.zero_mem _,by simpa using ha.1⟩)
    (show R.val.b.emb x + v = R.val.b.emb y + 0 by rw [he,add_zero])
  exact congrArg (fun p => p.val.2) eq

lemma normal_zoom_ne {a : ℝ} (ha : Tube R a) (x : R.val.M)
    (v : normal R.val.M R.val.b.emb x) (hv : ‖v.val‖ < a) (hne : v.val ≠ 0)
    (t : Time)
    (hu : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      center F x + r • (t.val • resize F.spatial v.val) ∈ F.L.U)
    (h : center F x + t.val • resize F.spatial v.val ∈ F.L.U) :
    F.L.decode ⟨_,h⟩ (zoom F.L (center F x) (resize F.spatial v.val) t.val) ≠ 0 := by
  intro hz
  by_cases ht : t.val = 0
  · have he := normal_zoom_initial F x v (center_zero F x).1
    revert hz h
    rw [ht,zero_smul,add_zero]
    intro h hz
    rw [hz] at he
    obtain ⟨_,_,hb,_⟩ := F.marking x
    have aux : ∀ j, j = D.j → ∀ y, y = F.L.base ⟨center F x,(center_zero F x).1⟩ →
        ∀ w : (stabilized A j).Fiber y,
        HEq (0 : (B D).Fiber (F.L.base ⟨center F x,(center_zero F x).1⟩)) w → w = 0 := by
      rintro _ rfl _ rfl w hw
      exact (eq_of_heq hw).symm
    exact hne (congrArg Subtype.val ((R.val.b.iso x).map_eq_zero_iff.mp
      (aux _ F.stage _ hb.symm _ he)))
  rw [F.L.kernel,zoom_section F.L _ _ _ (center_zero F x).2 hu] at hz
  have hs := zoom_mul F.L _ _ _ hu
  rw [hz,smul_zero,(center_zero F x).2,sub_zero] at hs
  have hy := (FixedZeroTrace.zero_iff (F.presents _)).mpr ⟨h,hs.symm⟩
  have hb : ‖t.val • v.val‖ < a := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.property.2) hv
  exact smul_ne_zero ht hne (normal_unique F ha x _ (Submodule.smul_mem _ t.val v.property) hb hy)

abbrev DiskParam (R : FixedClosed n A) (b : ℝ) :=
  {p : R.val.M × V R.val.b.ambient //
    p.2 ∈ normal R.val.M R.val.b.emb p.1 ∧ ‖p.2‖ < b}

lemma resize_norm {d e : ℕ} (h : d = e) (v : V d) : ‖resize h v‖ = ‖v‖ := by
  subst e
  rfl

lemma resize_continuous {d e : ℕ} (h : d = e) : Continuous (resize h) := by
  subst e
  exact continuous_id

end NormalZoom

open Topology Filter
section Pasting
open Set
variable {Z T P : Type} [TopologicalSpace Z] [TopologicalSpace T] [TopologicalSpace P]

lemma extend_map {i : Z → T} (hi : IsOpenEmbedding i) (y : C(T,P)) (g : C(Z,P))
    {K : Set T} (hk : IsClosed K) (hs : K ⊆ Set.range i)
    (hg : ∀ z, i z ∉ K → g z = y (i z)) :
    ∃ G : C(T,P), (∀ z, G (i z) = g z) ∧ ∀ t ∉ K, G t = y t := by
  let G := Function.extend i g y
  have eq : G ∘ i = g := funext (hi.injective.extend_apply g y)
  have out (t) (ht : t ∉ K) : G t = y t := by
    by_cases h : t ∈ Set.range i
    · obtain ⟨z,rfl⟩ := h
      exact (congrFun eq z).trans (hg z ht)
    exact Function.extend_apply' _ _ _ h
  refine ⟨⟨G,continuous_iff_continuousAt.mpr ?_⟩,fun z => congrFun eq z,out⟩
  intro t
  by_cases ht : t ∈ Set.range i
  · obtain ⟨z,rfl⟩ := ht
    rw [← hi.continuousAt_iff,eq]
    exact g.continuous.continuousAt
  apply y.continuous.continuousAt.congr
  filter_upwards [hk.isOpen_compl.mem_nhds (show t ∈ Kᶜ from fun h => ht (hs h))] with u hu
  exact (out u hu).symm

lemma paste_paths {i : Z → T} (hi : IsOpenEmbedding i) (f : C(T,P)) (g : C(Time × Z,P))
    {K : Set T} (hk : IsClosed K) (hs : K ⊆ Set.range i)
    (hg : ∀ t z, i z ∉ K → g (t,z) = f (i z)) :
    ∃ G : C(Time × T,P), (∀ t z, G (t,i z) = g (t,z)) ∧
      ∀ t x, x ∉ K → G (t,x) = f x := by
  let e := Prod.map (id : Time → Time) i
  have hi' : IsOpenEmbedding e := IsOpenEmbedding.id.prodMap hi
  have sub : (Prod.snd : Time × T → T) ⁻¹' K ⊆ Set.range e := by
    rintro ⟨t,x⟩ hx
    obtain ⟨z,hz⟩ := hs hx
    exact ⟨(t,z),Prod.ext rfl hz⟩
  obtain ⟨G,he,hout⟩ := extend_map hi' (⟨fun z => f z.2, by fun_prop⟩ : C(Time × T,P))
    g (hk.preimage continuous_snd) sub (fun z h => hg z.1 z.2 h)
  exact ⟨G, fun t z => he (t,z),fun t x h => hout (t,x) h⟩

/-- Extend a compactly supported change in Euclidean coordinates across infinity.
For the cylinder, `r` clamps real heights to the parameter interval. -/
lemma compactify_paths [T2Space T] {E : Type} [TopologicalSpace E]
    {i : Z → T} (hi : IsOpenEmbedding i) (f : C(T,P))
    (j : C(Z,E)) (r : C(E,Z)) (hr : Function.LeftInverse r j) (g : C(Time × E,P))
    {K : Set E} (hk : IsCompact K)
    (hg : ∀ t z, j z ∉ K → g (t,j z) = f (i z)) :
    ∃ G : C(Time × T,P), (∀ t z, G (t,i z) = g (t,j z)) ∧
      ∀ t x, x ∉ range i → G (t,x) = f x := by
  have h : (i ∘ r) '' K ⊆ range i := by
    rintro _ ⟨x,_,rfl⟩
    exact mem_range_self _
  obtain ⟨G,he,hout⟩ := paste_paths hi f
    (⟨fun z => g (z.1,j z.2),by fun_prop⟩ : C(Time × Z,P))
    (hk.image (hi.continuous.comp r.continuous)).isClosed h (by
      intro t z hz
      exact hg t z (fun hj => hz ⟨j z,hj,congrArg i (hr z)⟩))
  exact ⟨G,he,fun t x hx => hout t x (fun h' => hx (h h'))⟩
end Pasting

section Extension
variable {Z T : Type} [TopologicalSpace Z] [TopologicalSpace T]

lemma extend_constant {i : Z → T} (hi : IsOpenEmbedding i)
    {P : Type} [TopologicalSpace P] (y : P) (g : C(Z,P))
    {K : Set T} (hk : IsClosed K) (hs : K ⊆ Set.range i)
    (hg : ∀ z, i z ∉ K → g z = y) :
    ∃ G : C(T,P), (∀ z, G (i z) = g z) ∧ ∀ t ∉ Set.range i, G t = y := by
  obtain ⟨G,he,hout⟩ := extend_map hi (ContinuousMap.const _ y) g hk hs hg
  exact ⟨G,he,fun t ht => hout t (fun h => ht (hs h))⟩

lemma smaller_tube {R : FixedClosed n A} {a b : ℝ} (ha : Tube R a)
    (hb : 0 < b) (hle : b ≤ a) : Tube R b := by
  let s : Set (R.val.M × V R.val.b.ambient) :=
    {p | p.2 ∈ normal R.val.M R.val.b.emb p.1 ∧ ‖p.2‖ < b}
  let t : Set (R.val.M × V R.val.b.ambient) :=
    {p | p.2 ∈ normal R.val.M R.val.b.emb p.1 ∧ ‖p.2‖ < a}
  have h : s ⊆ t := fun _ hp => ⟨hp.1,hp.2.trans_le hle⟩
  refine ⟨hb,ha.2.comp (IsOpenEmbedding.inclusion h ?_)⟩
  have e : (Subtype.val : t → _) ⁻¹' s = {p : t | ‖p.val.2‖ < b} :=
    Set.ext fun p => ⟨fun hp => hp.2,fun hp => ⟨p.property.1,hp⟩⟩
  rw [e]
  exact isOpen_lt continuous_subtype_val.snd.norm continuous_const

lemma path_join {D : Stage n A} {f g k : Map D} {H J : C(Time × S D,Y D)}
    (h : BasedPath D f g H) (j : BasedPath D k g J) :
    ∃ L, BasedPath D f k L := by
  let F : f.val.Homotopy g.val := ⟨H,h.1,h.2.1⟩
  let G : k.val.Homotopy g.val := ⟨J,j.1,j.2.1⟩
  let L := F.trans G.symm
  refine ⟨L.toContinuousMap,L.map_zero_left,L.map_one_left,?_⟩
  intro t
  change (F.trans G.symm) (t,OnePoint.infty) = _
  rw [ContinuousMap.Homotopy.trans_apply]
  split
  · exact h.2.2 _
  · exact j.2.2 _

end Extension

section Cap
variable (W : PlaneBundle ℝ X) (g : W.Metric)
    {Z : Type} [TopologicalSpace Z] (J : C(Z,W.Total)) (c : C(Z,ℝ))

def divisor (z : Z) := max (Real.sqrt (Thom.normSq W g (J z))) (c z)

variable (hc : ∀ z, 0 < divisor W g J c z)

include hc in
lemma cap_mem (z : Z) : Thom.normSq W g (scale W (J z) (divisor W g J c z)⁻¹) ≤ 1 := by
  rw [normSq_scale,inv_pow,inv_mul_le_iff₀ (pow_pos (hc z) _),mul_one]
  exact ((le_max_left _ 0).trans Real.sq_sqrt'.ge).trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) _)

def capDisk (hc : ∀ z, 0 < divisor W g J c z) : C(Z,Thom.Disk W g) where
  toFun z := ⟨_,cap_mem W g J c hc z⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine (scale_continuous W).comp (J.continuous.prodMk ?_)
    apply Continuous.inv₀ _ (fun z => (hc z).ne')
    exact ((normSq_continuous W g).comp J.continuous).sqrt.max c.continuous

def capMap (hc : ∀ z, 0 < divisor W g J c z) : C(Z,Thom.space W g) :=
  (Thom.mk W g).comp (capDisk W g J c hc)

lemma cap_outer (z : Z) (h : c z ≤ Real.sqrt (Thom.normSq W g (J z))) :
    capMap W g J c hc z = (Thom.space W g).point := by
  apply (Thom.mk_eq_point_iff _ _ _).mpr
  change Thom.normSq W g (scale W (J z) (divisor W g J c z)⁻¹) = 1
  have hp := hc z
  unfold divisor at hp ⊢
  rw [max_eq_left h] at hp ⊢
  have hq := Real.sqrt_pos.mp hp
  rw [normSq_scale,inv_pow,Real.sq_sqrt hq.le,inv_mul_cancel₀ hq.ne']

lemma cap_value (z : Z) (y : Thom.space W g) (hy : y ≠ (Thom.space W g).point) :
    capMap W g J c hc z = y ↔ 0 < c z ∧ ∃ p : Thom.Disk W g,
      p.val = scale W (J z) (c z)⁻¹ ∧ Thom.mk W g p = y := by
  constructor
  · intro he
    have h : Real.sqrt (Thom.normSq W g (J z)) < c z :=
      lt_of_not_ge fun h => hy (he.symm.trans (cap_outer W g J c hc z h))
    refine ⟨(Real.sqrt_nonneg _).trans_lt h,capDisk W g J c hc z,?_,he⟩
    change scale W (J z) (divisor W g J c z)⁻¹ = _
    rw [divisor,max_eq_right h.le]
  · rintro ⟨hp,p,he,rfl⟩
    have hm := p.property
    change Thom.normSq W g p.val ≤ 1 at hm
    rw [he,normSq_scale,inv_pow,inv_mul_le_iff₀ (pow_pos hp _),mul_one] at hm
    apply congrArg (Thom.mk W g)
    apply Subtype.ext
    change scale W (J z) (divisor W g J c z)⁻¹ = p.val
    rw [divisor,max_eq_right ((Real.sqrt_le_iff).mpr ⟨hp.le,hm⟩),he]

end Cap

section Profile

def profile (a r : ℝ) := min 1 (2 * (a-r) / a)

lemma profile_pos {a : ℝ} (ha : 0 < a) (r : ℝ) : 0 < profile a r ↔ r < a := by
  rw [profile,lt_min_iff,and_iff_right zero_lt_one,lt_div_iff₀ ha]
  constructor <;> intro h <;> linarith

lemma profile_small {a r : ℝ} (ha : 0 < a) (hr : r ≤ a/2) : profile a r = 1 :=
  min_eq_left ((le_div_iff₀ ha).mpr (by linarith))

lemma compress_expand {d : ℕ} {a : ℝ} (ha : 0 < a) (v : V d) (hv : ‖v‖ < a) :
    compress a ((profile a ‖v‖)⁻¹ • v) = v := by
  by_cases h : ‖v‖ ≤ a/2
  · rw [profile_small ha h,inv_one,one_smul,compress_small ha v h]
  have hp := (profile_pos ha _).mpr hv
  have he : profile a ‖v‖ = 2 * (a-‖v‖) / a :=
    min_eq_right ((div_le_iff₀ ha).mpr (by linarith))
  have hh : a/2 ≤ (profile a ‖v‖)⁻¹ * ‖v‖ := by
    rw [inv_mul_eq_div,le_div_iff₀ hp]
    exact le_trans (mul_le_of_le_one_right (by positivity) (min_le_left _ _)) (by linarith)
  rw [compress,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
    max_eq_right (sub_nonneg.mpr hh),smul_smul]
  suffices a / (a + ((profile a ‖v‖)⁻¹ * ‖v‖ - a/2)) * (profile a ‖v‖)⁻¹ = 1 by
    rw [this,one_smul]
  rw [← div_eq_mul_inv,div_eq_iff hp.ne',one_mul,div_eq_iff (by linarith : a +
    ((profile a ‖v‖)⁻¹ * ‖v‖ - a/2) ≠ 0)]
  rw [he]
  have : 0 < a - ‖v‖ := by linarith
  field_simp
  ring

lemma expand_compress {d : ℕ} {a : ℝ} (ha : 0 < a) (v : V d) :
    (profile a ‖compress a v‖)⁻¹ • compress a v = v := by
  by_cases h : ‖v‖ ≤ a/2
  · rw [compress_small ha v h,profile_small ha h,inv_one,one_smul]
  have hp : 0 < a + (‖v‖ - a/2) := by linarith
  have he : profile a (a / (a + (‖v‖ - a/2)) * ‖v‖) = a / (a + (‖v‖ - a/2)) := by
    unfold profile
    have ht : 2 * (a - a / (a + (‖v‖ - a/2)) * ‖v‖) / a =
        a / (a + (‖v‖ - a/2)) := by
      generalize hd : a + (‖v‖ - a/2) = d at hp ⊢
      field_simp
      rw [← hd]
      ring
    rw [ht,min_eq_right ((div_le_iff₀ hp).mpr (by linarith))]
  rw [compress,max_eq_right (by linarith : 0 ≤ ‖v‖ - a/2),norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos ha hp),he,inv_smul_smul₀ (div_pos ha hp).ne']

end Profile

section Global
variable {D} {Z : Type} [TopologicalSpace Z]

def taper (b q : ℝ) := 1 - min 1 (max 0 ((q-b)/b))

lemma taper_outer {b q : ℝ} (hb : 0 < b) (h : 2*b ≤ q) : taper b q = 0 := by
  have hm : 1 ≤ (q-b)/b := (le_div_iff₀ hb).mpr (by linarith)
  rw [taper,min_eq_left (hm.trans (le_max_right _ _)),sub_self]

lemma taper_zero {b : ℝ} (hb : 0 < b) : taper b 0 = 1 := by
  rw [taper,max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hb.le),
      min_eq_right zero_le_one,sub_zero]

variable (J : C(Time × Z,(B D).Total)) (r : C(Z,ℝ)) (a b : ℝ)

def blend : C(Time × Z,ℝ) where
  toFun z := (1-z.1.val) * profile a (r z.2) +
    z.1.val * taper b (Thom.normSq (B D) D.g (J (1,z.2)))
  continuous_toFun := by
    have h : Continuous fun z : Time × Z => Thom.normSq (B D) D.g (J (1,z.2)) :=
      (normSq_continuous _ _).comp (J.continuous.comp (continuous_const.prodMk continuous_snd))
    unfold profile taper
    fun_prop

lemma blend_pos (ha : 0 < a) (hb : 0 < b)
    (hn : ∀ t z, r z ≠ 0 → 0 < Thom.normSq (B D) D.g (J (t,z)))
    (hz : ∀ z, r z = 0 → Thom.normSq (B D) D.g (J (1,z)) = 0) :
    ∀ z, 0 < divisor (B D) D.g J (blend J r a b) z := by
  rintro ⟨t,z⟩
  by_cases h : r z = 0
  · apply lt_of_lt_of_le _ (le_max_right _ _)
    change 0 < (1-t.val) * profile a (r z) +
      t.val * taper b (Thom.normSq (B D) D.g (J (1,z)))
    rw [h,profile_small ha (by positivity),hz z h,taper_zero hb]
    linarith
  exact lt_of_lt_of_le (Real.sqrt_pos.mpr (hn t z h)) (le_max_left _ _)

variable (hc : ∀ z, 0 < divisor (B D) D.g J (blend J r a b) z)

lemma blend_end (hb : 0 < b) (z : Z) (q : Thom.Disk (B D) D.g) (hq : q.val = J (1,z)) :
    capMap (B D) D.g J (blend J r a b) hc (1,z) =
      radial (B D) D.g hb (Thom.mk (B D) D.g q) 1 := by
  change Thom.mk _ _ (capDisk _ _ _ _ _ _) = Thom.mk _ _ (pushDisk _ _ hb (q,1))
  apply congrArg (Thom.mk _ _)
  apply Subtype.ext
  change scale (B D) (J (1,z)) (divisor _ _ J (blend J r a b) (1,z))⁻¹ =
    scale (B D) q.val (denominator b (Thom.normSq _ _ q.val) 1)⁻¹
  simp [divisor,blend,denominator,taper,hq]

lemma blend_out (hb : 0 < b) (t : Time) (z : Z) (hr : a ≤ r z) (ha : 0 < a)
    (h : 2*b ≤ Thom.normSq (B D) D.g (J (1,z))) :
    capMap (B D) D.g J (blend J r a b) hc (t,z) = (Y D).point := by
  apply cap_outer
  apply le_trans _ (Real.sqrt_nonneg _)
  change (1-t.val) * profile a (r z) + t.val * taper b _ ≤ 0
  rw [taper_outer hb h,mul_zero,add_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2)
    (le_of_not_gt fun hp => hr.not_gt ((profile_pos ha _).mp hp))

end Global

section Glue
variable {D} {Z : Type} [TopologicalSpace Z]

set_option maxHeartbeats 600000 in
theorem glue_family (f : Map D) (i : Z → S D) (hi : IsOpenEmbedding i)
    (hin : OnePoint.infty ∉ Set.range i)
    (J : C(Time × Z,(B D).Total)) (r : C(Z,ℝ)) (a : ℝ) (ha : 0 < a)
    (U : Set (S D)) (ho : IsOpen U) (hs : closure U ⊆ Set.range i)
    (hu : ∀ x, Hit D (f.val x) → x ∈ U) (hr : ∀ z, r z < a → i z ∈ U)
    (he : ∀ z, ∃ q : Thom.Disk (B D) D.g, q.val = J (1,z) ∧ Thom.mk (B D) D.g q = f.val (i z))
    (hn : ∀ t z, r z ≠ 0 → 0 < Thom.normSq (B D) D.g (J (t,z)))
    (hz : ∀ z, r z = 0 → Hit D (f.val (i z))) :
    ∃ (k : Map D) (L : C(Time × S D,Y D)), BasedPath D f k L ∧
      ∀ x y, y ≠ (Y D).point → (k.val x = y ↔ ∃ z, i z = x ∧ r z < a ∧
        ∃ p : Thom.Disk (B D) D.g, p.val = scale (B D) (J (0,z)) (profile a (r z))⁻¹ ∧
          Thom.mk (B D) D.g p = y) := by
  obtain ⟨b,hb,hk⟩ := cutoff D f.val Uᶜ ho.isClosed_compl.isCompact
    (fun x hx h => hx (hu x h))
  have eq (z : Z) : Thom.normSq (B D) D.g (J (1,z)) = radiusSq (B D) D.g (f.val (i z)) := by
    obtain ⟨q,hq,hy⟩ := he z
    rw [← hy,← hq]
    rfl
  have hc := blend_pos J r a b ha hb hn (fun z h => (eq z).trans ((hit_iff D _).mp (hz z h)))
  let P := capMap (B D) D.g J (blend J r a b) hc
  let e := Prod.map (id : Time → Time) i
  have op : IsOpenEmbedding e := IsOpenEmbedding.id.prodMap hi
  have sub : (Prod.snd : Time × S D → S D) ⁻¹' closure U ⊆ Set.range e := by
    rintro ⟨t,x⟩ hx
    obtain ⟨z,hz⟩ := hs hx
    exact ⟨(t,z),Prod.ext rfl hz⟩
  obtain ⟨G,hG,hout⟩ := extend_constant op (Y D).point P
    (isClosed_closure.preimage continuous_snd) sub (by
      rintro ⟨t,z⟩ h
      have hx : i z ∉ U := fun hu => h (subset_closure hu)
      exact blend_out J r a b hc hb t z (le_of_not_gt fun hh => hx (hr z hh)) ha
        ((hk _ hx).trans_eq (eq z).symm))
  have outside (t : Time) (x : S D) (h : x ∉ Set.range i) : G (t,x) = (Y D).point := by
    apply hout
    rintro ⟨⟨s,z⟩,hh⟩
    exact h ⟨z,congrArg Prod.snd hh⟩
  let H : C(Time × S D,Y D) := ⟨fun z => radial _ _ hb (f.val z.2) z.1,by fun_prop⟩
  have based (t : Time) : H (t,OnePoint.infty) = (Y D).point := by
    change radial _ _ hb (f.val OnePoint.infty) t = _
    rw [f.property]
    rfl
  let g : Map D := ⟨⟨fun x => H (1,x),by fun_prop⟩,based 1⟩
  let k : Map D := ⟨⟨fun x => G (0,x),by fun_prop⟩,outside 0 _ hin⟩
  have h1 : BasedPath D f g H :=
    ⟨fun x => radial_fixed _ _ hb _ _ (.inl rfl),fun _ => rfl,based⟩
  have h2 : BasedPath D k g G := by
    refine ⟨fun _ => rfl,?_,fun t => outside t _ hin⟩
    intro x
    change G (1,x) = radial _ _ hb (f.val x) 1
    by_cases h : x ∈ Set.range i
    · obtain ⟨z,rfl⟩ := h
      obtain ⟨q,hq,hy⟩ := he z
      rw [← hy]
      exact (hG (1,z)).trans (blend_end J r a b hc hb z q hq)
    rw [outside _ _ h,radial_outer _ _ hb _ (hk x (fun hx => h (hs (subset_closure hx))))]
  obtain ⟨L,hL⟩ := path_join h1 h2
  refine ⟨k,L,hL,?_⟩
  intro x y hy
  have at_z (z : Z) : k.val (i z) = y ↔ r z < a ∧
      ∃ p : Thom.Disk (B D) D.g, p.val = scale (B D) (J (0,z)) (profile a (r z))⁻¹ ∧
        Thom.mk (B D) D.g p = y := by
    change G (e (0,z)) = y ↔ _
    rw [hG]
    unfold P
    rw [cap_value _ _ _ _ _ _ _ hy]
    simp [blend,profile_pos ha]
  constructor
  · intro h
    by_cases hx : x ∈ Set.range i
    · obtain ⟨z,rfl⟩ := hx
      exact ⟨z,rfl,(at_z z).mp h⟩
    exact (hy (h.symm.trans (outside 0 x hx))).elim
  · rintro ⟨z,rfl,hz⟩
    exact (at_z z).mpr hz
end Glue

section TubeDomain
variable {D} {f : Map D} {R : FixedClosed n A} (F : Regular f R) {b : ℝ}

def position (F : Regular f R) (z : DiskParam R b) : S D :=
  ↑(resize F.spatial (R.val.b.emb z.val.1 + z.val.2))

lemma position_open (hb : Tube R b) : IsOpenEmbedding (position F (b := b)) := by
  have hr : ∀ d e (h : d = e), IsOpenEmbedding (resize h) := by
    rintro d _ rfl
    exact IsOpenEmbedding.id
  exact OnePoint.isOpenEmbedding_coe.comp ((hr _ _ F.spatial).comp hb.2)

lemma position_hit (z : DiskParam R b) (h : ‖z.val.2‖ = 0) :
    Hit D (f.val (position F z)) := by
  apply (F.locus _).mpr
  exact ⟨z.val.1,by rw [norm_eq_zero.mp h,add_zero]⟩

lemma position_neighborhood (hb : Tube R b) :
    ∃ (U : Set (S D)) (a : ℝ), 0 < a ∧ a ≤ b ∧ IsOpen U ∧
      closure U ⊆ Set.range (position F (b := b)) ∧
      (∀ x, Hit D (f.val x) → x ∈ U) ∧
      ∀ z : DiskParam R b, ‖z.val.2‖ < a → position F z ∈ U := by
  have hc := (hit_closed D).preimage f.val.continuous
  have hs : f.val ⁻¹' {y | Hit D y} ⊆ Set.range (position F (b := b)) := by
    rintro (_|u) hu
    · change Hit D (f.val OnePoint.infty) at hu
      rw [f.property] at hu
      exact (no_hit_point D hu).elim
    obtain ⟨x,hx⟩ := (F.locus u).mp hu
    refine ⟨⟨(x,0),Submodule.zero_mem _,by simpa using hb.1⟩,?_⟩
    change (↑(resize F.spatial (R.val.b.emb x + 0)) : S D) = ↑u
    rw [add_zero,hx]
  obtain ⟨U,ho,hu,hcl⟩ := normal_exists_closure_subset hc (position_open F hb).isOpen_range hs
  have := R.val.compact
  let c := fun z : R.val.M × V R.val.b.ambient =>
    (↑(resize F.spatial (R.val.b.emb z.1 + z.2)) : S D)
  have cc : Continuous c := OnePoint.continuous_coe.comp ((resize_continuous F.spatial).comp
    ((R.val.b.regular.2.1.continuous.comp continuous_fst).add continuous_snd))
  have hs' : (Set.univ : Set R.val.M) ×ˢ ({0} : Set (V R.val.b.ambient)) ⊆ c ⁻¹' U := by
    rintro ⟨x,v⟩ ⟨_,hv⟩
    change v = 0 at hv
    subst v
    exact hu (position_hit F (b := b) ⟨(x,0),Submodule.zero_mem _,by simpa using hb.1⟩ (norm_zero))
  obtain ⟨_,_,_,hop,h1,h2,hh⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (ho.preimage cc) hs'
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hop.mem_nhds (h2 (Set.mem_singleton 0)))
  refine ⟨U,min b δ,lt_min hb.1 hδ,min_le_left _ _,ho,hcl,fun _ h => hu h,?_⟩
  intro z hz
  exact hh (a := z.val) ⟨h1 (Set.mem_univ _),hball (by simpa [Metric.mem_ball] using
    (lt_min_iff.mp hz).2)⟩

end TubeDomain

section Marked
variable {D} {f : Map D} {R : FixedClosed n A} (F : Regular f R) {b : ℝ}

include F in
lemma scale_marking {z : DiskParam R b} (w : (B D).Total)
    (hw : HEq w ((stabilized A R.val.b.extra).point (R.val.f z.val.1)
      (R.val.b.iso z.val.1 ⟨z.val.2,z.property.1⟩))) (c : ℝ) :
    HEq (scale (B D) w c) ((stabilized A R.val.b.extra).point (R.val.f z.val.1)
      (R.val.b.iso z.val.1 (c • (⟨z.val.2,z.property.1⟩ : normal R.val.M R.val.b.emb z.val.1)))) := by
  rw [map_smul]
  have aux : ∀ j, j = D.j → ∀ y (v : (stabilized A j).Fiber y),
      HEq w ((stabilized A j).point y v) →
        HEq (scale (B D) w c) ((stabilized A j).point y (c • v)) := by
    rintro _ rfl y v hv
    rw [eq_of_heq hv]
    rfl
  exact aux _ F.stage _ _ hw

set_option maxHeartbeats 650000 in
theorem collapse_of_profile (hb : Tube R b) (a : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (J : C(Time × DiskParam R b,(B D).Total))
    (hJ : ∀ p, HEq (J (0,p)) ((stabilized A R.val.b.extra).point (R.val.f p.val.1)
        (R.val.b.iso p.val.1 ⟨p.val.2,p.property.1⟩)))
    (k : Map D) (hk : ∀ x y, y ≠ (Y D).point → (k.val x = y ↔
      ∃ z : DiskParam R b, position F z = x ∧ ‖z.val.2‖ < a ∧
        ∃ p : Thom.Disk (B D) D.g, p.val = scale (B D) (J (0,z)) (profile a ‖z.val.2‖)⁻¹ ∧
          Thom.mk (B D) D.g p = y)) : Collapse k R a := by
  refine ⟨smaller_tube hb ha hab,F.spatial,F.stage,?_⟩
  intro u y hy
  rw [hk _ _ hy]
  constructor
  · rintro ⟨z,hz,hv,p,hp,he⟩
    let v : normal R.val.M R.val.b.emb z.val.1 := ⟨z.val.2,z.property.1⟩
    refine ⟨z.val.1,(profile a ‖z.val.2‖)⁻¹ • v,p,?_,?_,he⟩
    · change resize F.spatial (R.val.b.emb z.val.1 +
        compress a ((profile a ‖z.val.2‖)⁻¹ • z.val.2)) = u
      rw [compress_expand ha _ hv]
      exact OnePoint.coe_injective hz
    · rw [hp]
      exact scale_marking F (z := z) _ (hJ z) _
  · rintro ⟨x,v,p,hu,hp,he⟩
    have hm : compress a v.val ∈ normal R.val.M R.val.b.emb x :=
      Submodule.smul_mem _ _ v.property
    let z : DiskParam R b := ⟨(x,compress a v.val),hm,(compress_bound ha _).trans_le hab⟩
    refine ⟨z,congrArg (fun w : V (dim D) => (↑w : S D)) hu,compress_bound ha _,p,?_,he⟩
    have hv : (profile a ‖z.val.2‖)⁻¹ • (⟨z.val.2,hm⟩ : normal R.val.M R.val.b.emb x) = v :=
      Subtype.ext (expand_compress ha v.val)
    have hh := scale_marking F (z := z) _ (hJ z) (profile a ‖z.val.2‖)⁻¹
    change HEq _ ((stabilized A R.val.b.extra).point (R.val.f x)
      (R.val.b.iso x ((profile a ‖z.val.2‖)⁻¹ • (⟨z.val.2,hm⟩ : normal R.val.M R.val.b.emb x)))) at hh
    rw [hv] at hh
    exact eq_of_heq (hp.trans hh.symm)

set_option maxHeartbeats 1200000 in
/-- Rescaling of the given regular representative, in the actual target bundle.
The scale-one end lifts the original map, and the scale-zero end is the marking. -/
theorem derivative_family {a : ℝ} (ha : Tube R a) :
    ∃ b : ℝ, 0 < b ∧ b ≤ a ∧ ∃ J : C(Time × DiskParam R b,(B D).Total),
      (∀ p, HEq (J (0,p)) ((stabilized A R.val.b.extra).point (R.val.f p.val.1)
        (R.val.b.iso p.val.1 ⟨p.val.2,p.property.1⟩))) ∧
      (∀ p, ∃ q : Thom.Disk (B D) D.g, q.val = J (1,p) ∧
        Thom.mk (B D) D.g q = f.val (resize F.spatial (R.val.b.emb p.val.1 + p.val.2))) ∧
      ∀ t p, p.val.2 ≠ 0 → 0 < Thom.normSq (B D) D.g (J (t,p)) := by
  obtain ⟨δ,hδ,hu⟩ := uniform_domain F
  let b := min a δ
  let Z := Time × DiskParam R b
  let x : Z → V (dim D) := fun z => center F z.2.val.1
  let v : Z → V (dim D) := fun z => resize F.spatial z.2.val.2
  let t : Z → ℝ := fun z => z.1.val
  have cx : Continuous x := (center_continuous F).comp (continuous_subtype_val.comp continuous_snd).fst
  have cv : Continuous v := (resize_continuous F.spatial).comp
    (continuous_subtype_val.comp continuous_snd).snd
  have ct : Continuous t := continuous_subtype_val.comp continuous_fst
  have mem (z : Z) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
      x z + r • (t z • v z) ∈ F.L.U := by
    apply hu
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.1]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hr.2)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg z.1.property.1]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) z.1.property.2)
    exact (resize_norm F.spatial _).trans_lt (lt_min_iff.mp z.2.property.2).2
  have hm (z : Z) : x z + t z • v z ∈ F.L.U := by
    simpa only [one_smul] using mem z 1 (Set.right_mem_Icc.mpr zero_le_one)
  let u : Z → F.L.U := fun z => ⟨_,hm z⟩
  have cu : Continuous u := (cx.add (ct.smul cv)).subtype_mk hm
  let J : C(Z,(B D).Total) :=
    ⟨fun z => (B D).point (F.L.base (u z)) (F.L.decode (u z) (zoom F.L (x z) (v z) (t z))),
      F.L.continuous.comp (cu.prodMk (zoom_continuous F.L cx cv ct mem))⟩
  refine ⟨b,lt_min ha.1 hδ,min_le_left _ _,J,?_,?_,?_⟩
  · intro p
    have he : u (0,p) = ⟨_,(center_zero F p.val.1).1⟩ := by
      apply Subtype.ext
      simp [u,t,x]
    obtain ⟨_,_,hb,_⟩ := F.marking p.val.1
    have aux : ∀ j, j = D.j → ∀ y, F.L.base (u (0,p)) = y →
        ∀ (w : (B D).Fiber (F.L.base (u (0,p)))) (z : (stabilized A j).Fiber y),
        HEq w z → HEq ((B D).point _ w) ((stabilized A j).point y z) := by
      rintro _ rfl _ rfl w z hw
      rw [eq_of_heq hw]
    apply aux _ F.stage _ ((congrArg F.L.base he).trans hb)
    rw [he]
    exact normal_zoom_initial F _ ⟨_,p.property.1⟩ _
  · intro p
    obtain ⟨q,_,hq,hy⟩ := (F.presents _).2 (hm (1,p))
    have hz := zoom_mul F.L _ _ _ (mem (1,p))
    change (1 : ℝ) • _ = _ - F.L.s (center F p.val.1) at hz
    rw [one_smul,(center_zero F _).2,sub_zero] at hz
    refine ⟨q,?_,?_⟩
    · change q.val = (B D).point (F.L.base (u (1,p))) (F.L.decode (u (1,p))
        (zoom F.L (x (1,p)) (v (1,p)) (t (1,p))))
      rw [hz]
      exact hq
    · change Thom.mk _ _ q = f.val (center F p.val.1 + resize F.spatial p.val.2)
      simpa only [t,x,v,Set.Icc.coe_one,one_smul] using hy
  · intro s p hp
    exact (D.g _).pos ⟨F.L.base (u (s,p)),rfl⟩ _
      (normal_zoom_ne F ha p.val.1 ⟨_,p.property.1⟩ (lt_min_iff.mp p.property.2).1 hp s
        (mem (s,p)) (hm (s,p)))

include F in
theorem linearization_of_tube {c : ℝ} (ht : Tube R c) :
    ∃ (g : Map D) (a : ℝ) (H : C(Time × S D,Y D)),
      Collapse g R a ∧ BasedPath D f g H := by
  obtain ⟨b,hb,hbc,J,hJ,he,hn⟩ := derivative_family F ht
  have htb := smaller_tube ht hb hbc
  obtain ⟨U,a,ha,hab,ho,hs,hu,hr⟩ := position_neighborhood F htb
  let r : C(DiskParam R b,ℝ) := ⟨fun z => ‖z.val.2‖,continuous_subtype_val.snd.norm⟩
  have hin : OnePoint.infty ∉ Set.range (position F (b := b)) := by
    rintro ⟨z,hz⟩
    exact OnePoint.coe_ne_infty _ hz
  obtain ⟨k,L,hL,hk⟩ := glue_family f _ (position_open F htb) hin J r a ha U ho hs hu hr he
    (fun t z hz => hn t z (fun h => hz (norm_eq_zero.mpr h))) (position_hit F)
  exact ⟨k,a,L,collapse_of_profile F htb a ha hab J hJ k hk,hL⟩

end Marked

theorem linearization : linearizationType := by
  intro X _ _ n A D f R F
  obtain ⟨c,hc⟩ := tube_exists R
  exact linearization_of_tube F hc

end IndexGeometry.TOP08.FixedZero

open scoped ContDiff Topology
open Filter
namespace IndexGeometry.TOP08.FixedZero
section Correction
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

private theorem smallRoot (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] :
    ∃ f : R → R, f 0 = 0 ∧ ∀ᶠ y in 𝓝 (0 : R),
      ContDiffAt ℝ ∞ f y ∧ f y + f y * f y = y ∧ ‖f y‖ < 1/2 ∧
        IsUnit (1 + f y + f y) := by
  let g : R → R := fun x => x + x*x
  have hg : ContDiffAt ℝ ω g 0 := by unfold g; fun_prop
  have h := hasFDerivAt_id (𝕜 := ℝ) (0 : R)
  have hd : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ R) : R →L[ℝ] R) 0 := by
    simpa [g, Pi.mul_def, Pi.add_def, id] using h.add (h.mul' h)
  let e := hg.toOpenPartialHomeomorph g hd (by simp)
  let f := hg.localInverse hd (by simp)
  have h0 : g 0 = 0 := by simp [g]
  have hf : f 0 = 0 := by calc
    _ = f (g 0) := congrArg f h0.symm
    _ = 0 := hg.localInverse_apply_image hd (by simp)
  have hs : ContDiffAt ℝ ω f 0 := by rw [← h0]; exact hg.to_localInverse hd (by simp)
  have ht : (0 : R) ∈ e.target := by rw [← h0]; exact hg.image_mem_toOpenPartialHomeomorph_target hd (by simp)
  have hu : ContinuousAt (fun y => 1 + f y + f y) 0 :=
    (continuousAt_const.add hs.continuousAt).add hs.continuousAt
  refine ⟨f,hf,?_⟩
  filter_upwards [hs.eventually (by simp), e.open_target.mem_nhds ht,
    hs.continuousAt.norm.eventually (gt_mem_nhds (show ‖f 0‖ < 1/2 by simp [hf])),
    hu (Units.isOpen.mem_nhds (show IsUnit (1 + f 0 + f 0) by simp [hf]))] with y hy he hn hi
  exact ⟨hy.of_le (by simp),e.right_inv he,hn,hi⟩

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
private lemma root_commutes (x k : R) (he : k + k*k = x*x-x) (hn : ‖k‖ < 1/2) :
    x*k = k*x := by
  let c := x*k-k*x
  have hc : c = -(k*c+c*k) := by
    have h : x*(k+k*k) = (k+k*k)*x := by rw [he]; noncomm_ring
    apply eq_neg_of_add_eq_zero_left
    unfold c
    calc
      _ = x*(k+k*k) - (k+k*k)*x := by noncomm_ring
      _ = 0 := sub_eq_zero.mpr h
  apply sub_eq_zero.mp
  change c = 0
  by_contra h
  have hp := norm_pos_iff.mpr h
  have hb : ‖c‖ ≤ ‖k‖*‖c‖ + ‖c‖*‖k‖ :=
    calc
      _ = ‖k*c+c*k‖ := (congrArg norm hc).trans (norm_neg _)
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
  nlinarith

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
private lemma corrected (x k : R) (he : k + k*k = x*x-x) (hn : ‖k‖ < 1/2)
    (hu : IsUnit (1 + k + k)) :
    let q := (x+k)*Ring.inverse (1+k+k)
    q*q = q := by
  intro q
  let d := 1+k+k
  have hq : q*d = x+k := by
    unfold q d
    rw [mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  have hc := root_commutes x k he hn
  have hd : d*(x+k) = (x+k)*d := by
    unfold d
    simp only [add_mul,mul_add,one_mul,mul_one,hc]
    abel
  apply hu.mul_right_cancel
  change q*q*d = q*d
  rw [mul_assoc,hq]
  apply hu.mul_right_cancel
  change q*(x+k)*d = (x+k)*d
  rw [mul_assoc,← hd,← mul_assoc,hq]
  apply sub_eq_zero.mp
  calc
    _ = (x*x-x)-(k+k*k)+(x*k-k*x) := by unfold d; noncomm_ring
    _ = 0 := by rw [he,hc]; simp

/-- Smooth correction near all idempotents, including oblique collar projections. -/
theorem projectionRetraction (R : Type) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] :
    ∃ q : R → R, ∀ p, p*p = p → q p = p ∧
      ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ q x ∧ q x * q x = q x := by
  obtain ⟨f,hf,hs⟩ := smallRoot R
  let d := fun x : R => x*x-x
  let k := f ∘ d
  let b := fun x => 1 + k x + k x
  refine ⟨fun x => (x+k x)*Ring.inverse (b x), fun p hp => ⟨?_,?_⟩⟩
  · simp [b,k,d,hp,hf]
  · have hd : ContDiff ℝ ∞ d := by unfold d; fun_prop
    have ht : Tendsto d (𝓝 p) (𝓝 0) := by
      simpa [d,hp] using hd.continuous.continuousAt (x := p) |>.tendsto
    filter_upwards [ht.eventually hs] with x hx
    obtain ⟨ha,he,hn,hu⟩ := hx
    refine ⟨?_,corrected x (k x) he hn hu⟩
    have hk : ContDiffAt ℝ ∞ k x := ha.comp x hd.contDiffAt
    have hb : ContDiffAt ℝ ∞ b x := (contDiffAt_const.add hk).add hk
    have hi : ContDiffAt ℝ ∞ Ring.inverse (b x) := contDiffAt_ringInverse ℝ hu.unit
    exact (contDiffAt_id.add hk).mul (hi.comp x hb)

open Set
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K U C N : Set E}

/-- Relative smoothing with an arbitrary open constraint on the graph near a compact set. -/
theorem smoothNearCompact {p : E → F} (hK : IsCompact K) (hU : IsOpen U) (hs : K ⊆ U)
    (hp : ContinuousOn p U) (hC : IsClosed C) (hc : C ⊆ K)
    (hN : IsOpen N) (hn : C ⊆ N) (hr : ContDiffOn ℝ ∞ p N)
    (W : Set (E × F)) (hw : ∀ x ∈ K, W ∈ 𝓝 (x,p x)) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ EqOn g p C ∧
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, (y,g y) ∈ W := by
  obtain ⟨V,hV,hkv,hvu⟩ := normal_exists_closure_subset hK.isClosed hU hs
  obtain ⟨B,hB,hvb,hbu⟩ := normal_exists_closure_subset isClosed_closure hU hvu
  obtain ⟨a,ha,h1,_⟩ := exists_continuous_zero_one_of_isClosed hB.isClosed_compl
    isClosed_closure (disjoint_compl_left_iff_subset.mpr hvb)
  let f := fun x => a x • p x
  have he : EqOn f p V := by
    intro x hx
    have hx' : a x = 1 := h1 (subset_closure hx)
    simp [f,hx']
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact a.continuous.continuousAt.smul (hp.continuousAt (hU.mem_nhds hx))
    apply (continuousAt_const (y := (0 : F))).congr
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
      (show x ∈ (closure B)ᶜ from fun h => hx (hbu h))] with y hy
    have hy' : a y = 0 := ha (fun h => hy (subset_closure h))
    simp [f,hy']
  let T : E × F → E × F := fun z => (z.1,z.2 + f z.1)
  have ht : Continuous T := by unfold T; fun_prop
  have hsub : K ×ˢ ({0} : Set F) ⊆ T ⁻¹' interior W := by
    rintro ⟨x,v⟩ ⟨hx,hv⟩
    change v = 0 at hv
    subst v
    change (x,0 + f x) ∈ interior W
    rw [zero_add, he (hkv hx)]
    exact mem_interior_iff_mem_nhds.mpr (hw x hx)
  obtain ⟨O,L,ho,hl,hko,hzl,hprod⟩ := generalized_tube_lemma hK isCompact_singleton
    (isOpen_interior.preimage ht) hsub
  obtain ⟨ε,hε,hle⟩ := Metric.mem_nhds_iff.mp (hl.mem_nhds (hzl (mem_singleton 0)))
  obtain ⟨g,hg,hgf,hge,_⟩ := hf.exists_contDiff_approx_and_eqOn ⊤
    (ε := fun _ => ε) continuous_const (fun _ => hε) hC
    ((hN.inter hV).mem_nhdsSet.mpr (subset_inter hn (hc.trans hkv)))
    ((hr.mono inter_subset_left).congr (fun _ h => he h.2))
  refine ⟨g,hg,hge.trans (he.mono (hc.trans hkv)),fun x hx => ?_⟩
  filter_upwards [ho.mem_nhds (hko hx)] with y hy
  have hm : g y - f y ∈ L := hle (by simpa [Metric.mem_ball,dist_eq_norm] using hgf y)
  have ht' : (y,g y - f y + f y) ∈ interior W := hprod (show (y,g y - f y) ∈ O ×ˢ L from ⟨hy,hm⟩)
  rw [sub_add_cancel] at ht'
  exact interior_subset ht'

/-- Intertwining operator from the new splitting to the original one. -/
def splittingMap (p q : R) := p*q + (1-p)*(1-q)

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
lemma splittingMap_self {p : R} (hp : p*p = p) : splittingMap p p = 1 := by
  simp only [splittingMap,sub_mul,mul_sub,one_mul,mul_one,hp]
  abel

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
lemma splittingMap_intertwines {p q : R} (hp : p*p = p) (hq : q*q = q) :
    p * splittingMap p q = splittingMap p q * q := by
  have h : p*(1-p) = 0 := by rw [mul_sub,mul_one,hp,sub_self]
  have k : (1-q)*q = 0 := by rw [sub_mul,one_mul,hq,sub_self]
  rw [splittingMap,mul_add,← mul_assoc,hp,← mul_assoc,h,zero_mul,add_mul,
    mul_assoc,mul_assoc,hq,k,mul_zero]

theorem smoothProjection {p : E → R} (hK : IsCompact K) (hU : IsOpen U) (hs : K ⊆ U)
    (hp : ContinuousOn p U) (hid : ∀ x ∈ U, p x * p x = p x)
    (hC : IsClosed C) (hc : C ⊆ K)
    (hN : IsOpen N) (hn : C ⊆ N) (hr : ContDiffOn ℝ ∞ p N) :
    ∃ (q : E → R) (O : Set E), IsOpen O ∧ K ⊆ O ∧ O ⊆ U ∧
      ContDiffOn ℝ ∞ q O ∧ EqOn q p C ∧ (∀ x ∈ O, q x * q x = q x) ∧
      ∀ x ∈ O, IsUnit (splittingMap (p x) (q x)) := by
  obtain ⟨r,hr'⟩ := projectionRetraction R
  let W : Set (E × R) := {z | ContDiffAt ℝ ∞ r z.2 ∧ r z.2 * r z.2 = r z.2 ∧
    IsUnit (splittingMap (p z.1) (r z.2))}
  have hw (x) (hx : x ∈ K) : W ∈ 𝓝 (x,p x) := by
    have h := hid x (hs hx)
    obtain ⟨he,ha⟩ := hr' _ h
    have hp' := hp.continuousAt (hU.mem_nhds (hs hx))
    have hd := ha.self_of_nhds.1.continuousAt
    have ht : ContinuousAt (fun z : E × R => splittingMap (p z.1) (r z.2)) (x,p x) := by
      have h₁ : ContinuousAt (fun z : E × R => p z.1) (x,p x) :=
        hp'.comp continuousAt_fst
      have h₂ : ContinuousAt (fun z : E × R => r z.2) (x,p x) :=
        hd.comp (f := Prod.snd) (continuousAt_snd (p := (x,p x)))
      exact (h₁.mul h₂).add ((continuousAt_const.sub h₁).mul (continuousAt_const.sub h₂))
    have hu : IsUnit (splittingMap (p x) (r (p x))) := by rw [he,splittingMap_self h]; exact isUnit_one
    filter_upwards [(continuousAt_snd (p := (x,p x))).tendsto.eventually ha, ht (Units.isOpen.mem_nhds hu)]
      with z hz hi
    exact ⟨hz.1,hz.2,hi⟩
  obtain ⟨g,hg,hge,hgw⟩ := smoothNearCompact hK hU hs hp hC hc hN hn hr W hw
  let O := U ∩ interior {y | (y,g y) ∈ W}
  have ho (x) (hx : x ∈ O) : (x,g x) ∈ W := show x ∈ {y | (y,g y) ∈ W} from interior_subset hx.2
  refine ⟨r ∘ g,O,hU.inter isOpen_interior,fun x hx => ⟨hs hx,
    mem_interior_iff_mem_nhds.mpr (hgw x hx)⟩,inter_subset_left,?_,?_,
    fun x hx => (ho x hx).2.1, fun x hx => (ho x hx).2.2⟩
  · exact fun x hx => ((ho x hx).1.comp x hg.contDiffAt).contDiffWithinAt
  · intro x hx
    rw [Function.comp_apply,hge hx]
    exact (hr' _ (hid x (hs (hc hx)))).1
end Correction

open Set Topology NormalSpec NormalMapSpec FixedZeroSpec
section Approximation
variable {X : TopCat.{0}} {A : Oriented X} {n : ℕ} {D : Stage n A}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ} {U K C N O T : Set E}

section Transport
variable (L : Presentation D U m)

/-- The section in the presentation is the actual interior lift of the map. -/
def Encodes (f : C(E,Y D)) : Prop :=
  ∀ x : U, ∃ p : InteriorDisk (B D) D.g,
    p.val.val = (B D).point (L.base x) (L.decode x (L.s x)) ∧ chart (B D) D.g p = f x

/-- Comparison in the original coordinates on a specified fixed subset. -/
def Preserved (M : Presentation D O m) (C : Set E) : Prop :=
  ∀ x : O, x.val ∈ C → ∃ i : x.val ∈ U,
    M.s x = L.s x ∧ M.P x = L.P x ∧ M.base x = L.base ⟨x.val,i⟩ ∧
    ∀ v, HEq (M.decode x v) (L.decode ⟨x.val,i⟩ v)

set_option maxHeartbeats 1000000 in
/-- The comparison from the smooth splitting to the given splitting
transports the decoder. Its inverse transports the section, so the
decoded total point stays unchanged. -/
theorem smoothSplitting {f : C(E,Y D)} (hf : Encodes L f)
    (hK : IsCompact K) (hU : IsOpen U) (hs : K ⊆ U)
    (hC : IsClosed C) (hc : C ⊆ K)
    (hN : IsOpen N) (hn : C ⊆ N) (hr : ContDiffOn ℝ ∞ L.P N) :
    ∃ (O : Set E) (M : Presentation D O m), IsOpen O ∧ K ⊆ O ∧
      ContDiffOn ℝ ∞ M.P O ∧ Preserved L M C ∧ Encodes M f := by
  obtain ⟨q,O,ho,hko,i,hq,he,hid,hu⟩ := smoothProjection hK hU hs L.contP L.idem hC hc hN hn hr
  let b : O → U := Set.inclusion i
  let T := fun x => splittingMap (L.P x) (q x)
  let J := fun x => Ring.inverse (T x)
  have ht : ContinuousOn T O := by
    have p := L.contP.mono i
    have r := hq.continuousOn
    exact (p.mul r).add ((continuousOn_const.sub p).mul (continuousOn_const.sub r))
  have hj : ContinuousOn J O := by
    intro x hx
    have h : ContinuousAt Ring.inverse (T x) :=
      (contDiffAt_ringInverse (n := ∞) ℝ (hu x hx).unit).continuousAt
    exact h.comp_continuousWithinAt (f := T) (ht x hx)
  have left (x) (hx : x ∈ O) (v : V m) : J x (T x v) = v :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hu x hx)) v
  have right (x) (hx : x ∈ O) (v : V m) : T x (J x v) = v :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hu x hx)) v
  have inj (x) (hx : x ∈ O) : Function.Injective (T x) :=
    Function.LeftInverse.injective (left x hx)
  have intertwine (x) (hx : x ∈ O) (v : V m) : L.P x (T x v) = T x (q x v) :=
    DFunLike.congr_fun (splittingMap_intertwines (L.idem x (i hx)) (hid x hx)) v
  have tc (x) (hx : x ∈ C) : T x = 1 := by
    unfold T
    rw [he hx,splittingMap_self (L.idem x (hs (hc hx)))]
  let M : Presentation D O m := {
    base := ⟨L.base ∘ b,L.base.continuous.comp (continuous_inclusion i)⟩
    P := q
    contP := hq.continuousOn
    idem := hid
    decode := fun x => (L.decode (b x)).comp (T x).toLinearMap
    continuous := by
      have h : Continuous fun z : O × V m => (b z.1,T z.1.val z.2) :=
        ((continuous_inclusion i).comp continuous_fst).prodMk
          ((ht.domRestrict.comp continuous_fst).clm_apply continuous_snd)
      exact L.continuous.comp (f := fun z : O × V m => (b z.1,T z.1.val z.2)) h
    onto := by
      intro x w
      obtain ⟨v,rfl⟩ := L.onto (b x) w
      exact ⟨J x v,congrArg (L.decode (b x)) (right _ x.property v)⟩
    kernel := by
      intro x v
      change L.decode (b x) (T x v) = 0 ↔ _
      rw [L.kernel]
      change L.P x (T x v) = 0 ↔ _
      rw [intertwine _ x.property, map_eq_zero_iff _ (inj _ x.property)]
    s := fun x => J x (L.s x)
    cont := hj.clm_apply (L.cont.mono i)
    fixed := by
      intro x hx
      apply inj x hx
      rw [← intertwine x hx,right x hx,L.fixed x (i hx)] }
  refine ⟨O,M,ho,hko,hq,?_,?_⟩
  · intro x hx
    refine ⟨i x.property,?_,he hx,rfl,?_⟩
    · change J x (L.s x) = _
      simp [J,tc x hx]
    · intro v
      apply heq_of_eq
      change L.decode (b x) (T x v) = L.decode (b x) v
      rw [tc _ hx]
      rfl
  · intro x
    obtain ⟨p,hp,heq⟩ := hf (b x)
    refine ⟨p,?_,heq⟩
    change p.val.val = (B D).point (L.base (b x)) (L.decode (b x) (T x (J x (L.s x))))
    rw [right x x.property]
    exact hp

/-- Fixed data for smoothing and transversality in the projection coordinates. -/
structure RegularOn (N : Set E) : Prop where
  smoothP : ContDiffOn ℝ ∞ L.P N
  smooth : ContDiffOn ℝ ∞ L.s N
  transverse : ∀ x ∈ N, L.s x = 0 → range (fderiv ℝ L.s x) = range (L.P x)

omit [FiniteDimensional ℝ E] in
def asModel (ho : IsOpen U) (h : RegularOn L U) : Model D E where
  U := U
  op := ho
  m := m
  P := L.P
  smoothP := h.smoothP
  idem x hx v := DFunLike.congr_fun (L.idem x hx) v
  base := L.base
  decode := L.decode
  continuous := L.continuous
  onto := L.onto
  kernel := L.kernel
  s := L.s
  smooth := h.smooth
  section_mem := L.fixed
  transverse := h.transverse

omit [FiniteDimensional ℝ E] in
lemma transferRegular {M : Presentation D O m} (h : Preserved L M C) (hr : RegularOn L N)
    (ht : IsOpen T) (hto : T ⊆ O) (htc : T ⊆ C) (htn : T ⊆ N) : RegularOn M T := by
  have hs : EqOn M.s L.s T := fun x hx => (h ⟨x,hto hx⟩ (htc hx)).choose_spec.1
  have hp : EqOn M.P L.P T := fun x hx => (h ⟨x,hto hx⟩ (htc hx)).choose_spec.2.1
  refine ⟨hr.smoothP.congr_mono (fun _ hx => hp hx) htn,
    hr.smooth.congr_mono (fun _ hx => hs hx) htn,?_⟩
  intro x hx hz
  have e : M.s =ᶠ[𝓝 x] L.s := eventually_of_mem (ht.mem_nhds hx) hs
  rw [e.fderiv_eq,hp hx]
  exact hr.transverse _ (htn hx) ((hs hx).symm.trans hz)

omit [FiniteDimensional ℝ E] in
def withSection (i : O ⊆ U) (g : E → V m) (hg : ContinuousOn g O)
    (hfix : ∀ x ∈ O, L.P x (g x) = g x) : Presentation D O m where
  base := ⟨L.base ∘ inclusion i,L.base.continuous.comp (continuous_inclusion i)⟩
  P := L.P
  contP := L.contP.mono i
  idem x hx := L.idem x (i hx)
  decode x := L.decode (inclusion i x)
  continuous := L.continuous.comp (f := fun z : O × V m => (inclusion i z.1,z.2))
    (((continuous_inclusion i).comp continuous_fst).prodMk continuous_snd)
  onto x := L.onto (inclusion i x)
  kernel x := L.kernel (inclusion i x)
  s := g
  cont := hg
  fixed := hfix

end Transport

section Constraints
variable (L : Presentation D U m) (Z A₀ : Set E)
omit [FiniteDimensional ℝ E]

/-- Along the entire interpolation keep the decoded vector in the open disk.
On the closed slab Z require that any zero already lie in the inner region A₀. -/
def allowed : Set (E × V m) :=
  (Prod.map (Subtype.val : U → E) id) ''
    {z : U × V m |
      Thom.normSq (B D) D.g ((B D).point (L.base z.1) (L.decode z.1 z.2)) < 1 ∧
      (z.1.val ∉ Z ∨ z.1.val ∈ A₀ ∨ z.2 ≠ 0)}

lemma allowed_open (ho : IsOpen U) (hz : IsClosed Z) (ha : IsOpen A₀) :
    IsOpen (allowed L Z A₀) := by
  apply (ho.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id).isOpenMap
  have h : Continuous fun z : U × V m => z.1.val :=
    continuous_subtype_val.comp continuous_fst
  exact (isOpen_lt ((normSq_continuous _ D.g).comp L.continuous) continuous_const).inter
    ((hz.isOpen_compl.preimage h).union ((ha.preimage h).union
      (isOpen_ne.preimage continuous_snd)))

lemma allowed_iff (x : U) (v : V m) :
    (x.val,v) ∈ allowed L Z A₀ ↔
      Thom.normSq (B D) D.g ((B D).point (L.base x) (L.decode x v)) < 1 ∧
      (x.val ∉ Z ∨ x.val ∈ A₀ ∨ v ≠ 0) := by
  have h : Function.Injective (Prod.map (Subtype.val : U → E) (id : V m → V m)) :=
    Subtype.val_injective.prodMap Function.injective_id
  unfold allowed
  exact h.mem_set_image (a := (x,v))

lemma graph_allowed {f : C(E,Y D)} (hf : Encodes L f)
    (hA : ∀ x ∈ Z, Hit D (f x) → x ∈ A₀) (x : E) (hx : x ∈ U) :
    (x,L.s x) ∈ allowed L Z A₀ := by
  obtain ⟨p,hp,he⟩ := hf ⟨x,hx⟩
  apply (allowed_iff L Z A₀ ⟨x,hx⟩ _).mpr
  refine ⟨hp ▸ p.property,?_⟩
  by_cases h : x ∈ Z
  · right
    by_cases h' : L.s x = 0
    · left
      apply hA x h
      refine ⟨L.base ⟨x,hx⟩,p.val,?_,he⟩
      exact hp.trans (congrArg ((B D).point _) ((congrArg (L.decode ⟨x,hx⟩) h').trans (map_zero _)))
    exact .inr h'
  exact .inl h

end Constraints

section Interpolate
variable (L : Presentation D U m) {Z A₀ : Set E}
omit [FiniteDimensional ℝ E]

set_option maxHeartbeats 650000 in
lemma disk_homotopy {f : C(E,Y D)} (hf : Encodes L f) (i : O ⊆ U)
    {g : E → V m} (hg : ContinuousOn g O) (hfix : ∀ x ∈ O, L.P x (g x) = g x)
    (hw : ∀ x ∈ O, ∀ t ∈ Icc (0 : ℝ) 1, (x, (1-t) • L.s x + t • g x) ∈ allowed L Z A₀) :
    ∃ H : C(Time × O,Y D),
      (∀ (t : Time) (x : O), t = 0 ∨ g x = L.s x → H (t,x) = f x) ∧
      (∀ (t : Time) (x : O), x.val ∈ Z → Hit D (H (t,x)) → x.val ∈ A₀) ∧
      ∀ x : O, ∃ p : InteriorDisk (B D) D.g,
        p.val.val = (B D).point (L.base (inclusion i x)) (L.decode (inclusion i x) (g x)) ∧
        chart (B D) D.g p = H (1,x) := by
  let v (z : Time × O) := (1-z.1.val) • L.s z.2 + z.1.val • g z.2
  have cv : Continuous v := by
    have ct : Continuous fun z : Time × O => z.1.val := continuous_subtype_val.comp continuous_fst
    exact ((continuous_const.sub ct).smul ((L.cont.mono i).domRestrict.comp continuous_snd)).add
      (ct.smul (hg.domRestrict.comp continuous_snd))
  let b (z : Time × O) := inclusion i z.2
  let w (z : Time × O) := (B D).point (L.base (b z)) (L.decode (b z) (v z))
  have cw : Continuous w :=
    L.continuous.comp (f := fun z => (b z,v z))
      (((continuous_inclusion i).comp continuous_snd).prodMk cv)
  have hmem (z : Time × O) : Thom.normSq (B D) D.g (w z) < 1 ∧
      (z.2.val ∉ Z ∨ z.2.val ∈ A₀ ∨ v z ≠ 0) :=
    (allowed_iff L Z A₀ (b z) (v z)).mp (hw z.2 z.2.property z.1.val z.1.property)
  let q : C(Time × O, InteriorDisk (B D) D.g) :=
    ⟨fun z => ⟨⟨w z,(hmem z).1.le⟩,(hmem z).1⟩,(cw.subtype_mk _).subtype_mk _⟩
  refine ⟨(chart (B D) D.g).comp q,?_,?_,?_⟩
  · intro t x h
    obtain ⟨p,hp,he⟩ := hf (inclusion i x)
    have heq : v (t,x) = L.s x := by
      rcases h with rfl|h
      · simp [v]
      · simp [v,h,sub_smul]
    have eq : q (t,x) = p := by
      apply Subtype.ext
      apply Subtype.ext
      change (B D).point (L.base (inclusion i x)) (L.decode (inclusion i x) (v (t,x))) = _
      rw [heq]
      exact hp.symm
    exact (congrArg (chart (B D) D.g) eq).trans he
  · intro t x hx hit
    have hv := (hit_mk_iff D (L.base (b (t,x))) (L.decode (b (t,x)) (v (t,x)))
      (q (t,x)).val rfl).mp hit
    have fix : L.P x (v (t,x)) = v (t,x) := by
      simp only [v,map_add,map_smul,L.fixed _ (i x.property),hfix _ x.property]
    have hz : v (t,x) = 0 := fix.symm.trans ((L.kernel _ _).mp hv)
    exact ((hmem (t,x)).2.resolve_left (not_not.mpr hx)).resolve_right (not_not.mpr hz)
  · intro x
    refine ⟨q (1,x),?_,rfl⟩
    change (B D).point (L.base (inclusion i x)) (L.decode (inclusion i x) (v (1,x))) = _
    simp [v]

end Interpolate

section Change
variable {Z A₀ : Set E} {f : C(E,Y D)}

structure CompactChange (f : C(E,Y D)) (H : C(Time × E,Y D)) (T : Set E) : Prop where
  initial : ∀ x, H (0,x) = f x
  fixed : ∀ t x, x ∈ T → H (t,x) = f x
  support : ∃ K : Set E, IsCompact K ∧ ∀ t x, x ∉ K → H (t,x) = f x

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
/-- Start a straight homotopy only where the cutoff permits it. Its full
endpoint is attained on the inner region containing every possible zero. -/
lemma cutoff_paths (f : C(E,Y D)) (hK : IsCompact K) (ho : IsOpen O) (hko : K ⊆ O)
    (ha : closure A₀ ⊆ interior K) (H : C(Time × O,Y D))
    (h0 : ∀ x : O, H (0,x) = f x)
    (hfix : ∀ t (x : O), x.val ∈ K ∩ T → H (t,x) = f x) :
    ∃ J : C(Time × E,Y D), CompactChange f J T ∧
      (∀ x (hx : x ∈ K), ∃ t, J (1,x) = H (t,⟨x,hko hx⟩)) ∧
      (∀ x : O, x.val ∈ A₀ → J (1,x) = H (1,x)) ∧
      ∀ x ∉ K, J (1,x) = f x := by
  obtain ⟨a,hzero,hone,hb⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl isClosed_closure (disjoint_compl_left_iff_subset.mpr ha)
  let r : C(Time × O,Time) := ⟨fun z => ⟨z.1.val * a z.2,
    mul_nonneg z.1.property.1 (hb _).1,
    (mul_le_of_le_one_right z.1.property.1 (hb _).2).trans z.1.property.2⟩,by fun_prop⟩
  let G : C(Time × O,Y D) := ⟨fun z => H (r z,z.2),by fun_prop⟩
  have sub : K ⊆ range (Subtype.val : O → E) := fun x hx => ⟨⟨x,hko hx⟩,rfl⟩
  obtain ⟨J,hj,hout⟩ := paste_paths ho.isOpenEmbedding_subtypeVal f G hK.isClosed sub (by
    intro t x hx
    have h : a x = 0 := hzero (fun h => hx (interior_subset h))
    have hr : r (t,x) = 0 := Subtype.ext (by simp [r,h])
    exact (congrArg (fun s => H (s,x)) hr).trans (h0 x))
  refine ⟨J,⟨?_,?_,⟨K,hK,hout⟩⟩,fun x hx => ⟨_,hj 1 ⟨x,hko hx⟩⟩,?_,hout 1⟩
  · intro x
    by_cases hx : x ∈ K
    · let z : O := ⟨x,hko hx⟩
      have hr : r (0,z) = 0 := Subtype.ext (by simp [r])
      exact (hj 0 z).trans ((congrArg (fun s => H (s,z)) hr).trans (h0 z))
    exact hout 0 x hx
  · intro t x ht
    by_cases hx : x ∈ K
    · let z : O := ⟨x,hko hx⟩
      exact (hj t z).trans (hfix _ z ⟨hx,ht⟩)
    exact hout t x hx
  · intro x hx
    have h : a x = 1 := hone (subset_closure hx)
    have hr : r (1,x) = 1 := Subtype.ext (by simp [r,h])
    exact (hj 1 x).trans (congrArg (fun s => H (s,x)) hr)

set_option maxHeartbeats 700000 in
/-- A fixed smooth projection suffices to change the section and the actual
Thom map by a compactly supported homotopy, relative to T. -/
lemma change_section (L : Presentation D U m) (hf : Encodes L f) (hu : IsOpen U)
    (hp : ContDiffOn ℝ ∞ L.P U) (hz : IsClosed Z)
    (hK : IsCompact K) (hku : K ⊆ U) (hhit : ∀ x ∈ Z, Hit D (f x) → x ∈ interior K)
    (ht : IsClosed T) (hn : IsOpen N) (htn : K ∩ T ⊆ N) (hnu : N ⊆ U) (hr : RegularOn L N) :
    ∃ (O : Set E) (M : Presentation D O m) (ho : IsOpen O) (hm : RegularOn M O)
      (J : C(Time × E,Y D)), O ⊆ K ∧ Preserved L M T ∧ CompactChange f J T ∧
      ∀ x ∈ Z, Presents (asModel M ho hm) x (J (1,x)) := by
  obtain ⟨A₀,ha,hha,hak⟩ := normal_exists_closure_subset
    (hz.inter ((hit_closed D).preimage f.continuous)) isOpen_interior
    (show Z ∩ f ⁻¹' {y | Hit D y} ⊆ interior K from fun x hx => hhit x hx.1 hx.2)
  have ak : A₀ ⊆ K := subset_closure.trans (hak.trans interior_subset)
  have hit (x) (hx : x ∈ Z) (hy : Hit D (f x)) : x ∈ A₀ := hha ⟨hx,hy⟩
  obtain ⟨O,g,ho,hko,i,hg,hfix,⟨R,_,htr,_,heq⟩,hreg,hw⟩ :=
    perturb U K (K ∩ T) L.P L.s (allowed L Z A₀) hu hK hku hp
      (fun x hx v => DFunLike.congr_fun (L.idem x hx) v)
      L.cont L.fixed (hK.isClosed.inter ht) inter_subset_left
      ⟨N,hn,htn,hnu,hr.smooth⟩ (fun x hx => hr.transverse x (htn hx))
      (allowed_open L Z A₀ hu hz ha) (fun x hx => graph_allowed L Z A₀ hf hit x (hku hx))
  obtain ⟨H,h0,hh,hend⟩ := disk_homotopy L hf i hg.continuousOn hfix hw
  obtain ⟨J,hJ,hmid,hfull,hout⟩ := cutoff_paths f hK ho hko hak H
    (fun x => h0 0 x (.inl rfl)) (fun t x hx => h0 t x (.inr (heq (htr hx))))
  have ao := ak.trans hko
  let M := withSection L (ao.trans i) g (hg.continuousOn.mono ao) (fun x hx => hfix x (ao hx))
  have hm : RegularOn M A₀ := ⟨hp.mono (ao.trans i),hg.mono ao,fun x hx => hreg x (ao hx)⟩
  refine ⟨A₀,M,ha,hm,J,ak,?_,hJ,?_⟩
  · intro x hx
    exact ⟨i (ao x.property),heq (htr ⟨ak x.property,hx⟩),rfl,rfl,fun v => HEq.rfl⟩
  · intro x hx
    constructor
    · intro hy
      by_cases hk : x ∈ K
      · obtain ⟨t,ht⟩ := hmid x hk
        rw [ht] at hy
        exact hh t ⟨x,hko hk⟩ hx hy
      rw [hout _ hk] at hy
      exact hit x hx hy
    · intro hx'
      change x ∈ A₀ at hx'
      let z : O := ⟨x,ao hx'⟩
      obtain ⟨p,hp',he⟩ := hend z
      exact ⟨p.val,p.property,hp',he.trans (hfull z hx').symm⟩

end Change

section Regularize
variable {Z : Set E} {f : C(E,Y D)}

def hits (f : C(E,Y D)) (Z : Set E) := Z ∩ f ⁻¹' {y | Hit D y}

set_option maxHeartbeats 600000 in
/-- Smooth the projector relative to the larger closed region C, transport the
section, then make it transverse keeping the smaller closed region T fixed. -/
theorem regularize (L : Presentation D U m) (hf : Encodes L f) (hu : IsOpen U)
    (hz : IsClosed Z) (h : IsCompact (hits f Z)) (hs : hits f Z ⊆ U)
    (hn : IsOpen N) (hr : RegularOn L N) (hc : IsClosed C) (hcn : U ∩ C ⊆ N)
    (ht : IsClosed T) (htc : T ⊆ interior C) :
    ∃ (O : Set E) (M : Presentation D O m) (ho : IsOpen O) (hm : RegularOn M O)
      (J : C(Time × E,Y D)), Preserved L M T ∧ CompactChange f J T ∧
      ∀ x ∈ Z, Presents (asModel M ho hm) x (J (1,x)) := by
  obtain ⟨K,hK,hk,hku⟩ := exists_compact_between h hu hs
  obtain ⟨K',hK',hk',hkk⟩ := exists_compact_between h isOpen_interior hk
  have hsub : K ∩ C ⊆ N := fun _ hx => hcn ⟨hku hx.1,hx.2⟩
  obtain ⟨B₀,P,hb,hkb,hp,he,hf'⟩ := smoothSplitting L hf hK hu hku
    (hK.isClosed.inter hc) inter_subset_left hn hsub hr.smoothP
  let V₀ := interior K ∩ interior C
  have hv : IsOpen V₀ := isOpen_interior.inter isOpen_interior
  have hvk : V₀ ⊆ K ∩ C := inter_subset_inter interior_subset interior_subset
  have hvb : V₀ ⊆ B₀ := hvk.trans (inter_subset_left.trans hkb)
  have hv' := transferRegular L he hr hv hvb hvk (hvk.trans hsub)
  have hkt : K' ∩ T ⊆ V₀ := inter_subset_inter hkk htc
  obtain ⟨O,M,ho,hm,J,hok,he',hj,hfinal⟩ := change_section P hf' hb hp hz hK'
    (hkk.trans (interior_subset.trans hkb)) (fun _ hx hy => hk' ⟨hx,hy⟩)
    ht hv hkt hvb hv'
  refine ⟨O,M,ho,hm,J,?_,hj,hfinal⟩
  intro x hx
  obtain ⟨i,hs₁,hp₁,hb₁,hd₁⟩ := he' x hx
  obtain ⟨j,hs₂,hp₂,hb₂,hd₂⟩ := he ⟨x,i⟩ (hvk (hkt ⟨hok x.property,hx⟩))
  exact ⟨j,hs₁.trans hs₂,hp₁.trans hp₂,hb₁.trans hb₂,fun v => (hd₁ v).trans (hd₂ v)⟩

variable {W : Set E}

def totalLift (s : C(W,InteriorDisk (B D) D.g)) : C(W,(B D).Total) :=
  ⟨fun x => (s x).val.val,continuous_subtype_val.comp
    (continuous_subtype_val.comp s.continuous)⟩

omit [FiniteDimensional ℝ E] in
lemma encodes_lift (s : C(W,InteriorDisk (B D) D.g))
    (he : ∀ x : W, chart (B D) D.g (s x) = f x)
    {i : U ⊆ W} {L : Presentation D U m}
    (hr : FixedZeroPresentationSpec.Represents (totalLift (D := D) s) i L) :
    Encodes L f :=
  fun x => ⟨s (inclusion i x),(hr x).symm,he (inclusion i x)⟩

end Regularize

/-- Recover the closed marked zero manifold of a based map at its given stage. -/
theorem recovery : recoveryType := by
  intro X _ _ n A D f
  let a : C(V (dim D),Y D) :=
    ⟨fun x => f.val x,f.val.continuous.comp OnePoint.continuous_coe⟩
  have hc : IsCompact (hits a univ) := by
    rw [hits,univ_inter]
    exact compact_zeros D f
  obtain ⟨W,hw,hh,s,hs⟩ := lift_interior D a
  have hw' : hits a univ ⊆ W := fun x hx => hh x hx.2
  obtain ⟨U,i,m,L,hu,hsub,hl⟩ := FixedZeroPresentation.splitting D W _ hw hc hw'
    (totalLift (D := D) s)
  have hr : RegularOn L ∅ := ⟨contDiffOn_empty,contDiffOn_empty,fun _ hx => hx.elim⟩
  obtain ⟨O,M,ho,hm,J,_,hj,hfinal⟩ := regularize L (encodes_lift s hs hl)
    hu isClosed_univ hc hsub isOpen_empty hr isClosed_empty inter_subset_right
    isClosed_empty (empty_subset _)
  obtain ⟨K,hk,hout⟩ := hj.support
  obtain ⟨H,he,hi⟩ := compactify_paths OnePoint.isOpenEmbedding_coe f.val
    (ContinuousMap.id _) (ContinuousMap.id _) (fun _ => rfl) J hk hout
  have hb (t : Time) : H (t,OnePoint.infty) = (Y D).point :=
    (hi t _ (by rintro ⟨x,hx⟩; exact OnePoint.coe_ne_infty x hx)).trans f.property
  let g : Map D := ⟨⟨fun x => H (1,x),by fun_prop⟩,hb 1⟩
  have hp (x : V (dim D)) : Presents (asModel M ho hm) x (g.val x) := by
    change Presents _ _ (H (1,(x : S D)))
    rw [he]
    exact hfinal x (mem_univ _)
  obtain ⟨R,F,_⟩ := FixedZeroClosed.closed_exists D g _ hp (compact_zeros D g)
  refine ⟨g,R,H,⟨?_,fun _ => rfl,hb⟩,⟨F⟩⟩
  rintro (_|x)
  · exact (hb 0).trans f.property.symm
  · exact (he 0 x).trans (hj.initial x)

end Approximation

section Relative
open FixedZeroPresentationSpec (Retains)
variable {X : TopCat.{0}} {A : Oriented X} {n : ℕ} {D : Stage n A}
  {m : ℕ} {U O Z : Set (Ambient (dim D))} {i a b : ℝ} {F : Model D (V (dim D))}
  {L : Presentation D U m} {M : Presentation D O m}

section Collars

def strip {d : ℕ} (i a : ℝ) : Set (Ambient d) := {z | |z.1 - i| < a}

lemma open_strip {d : ℕ} (i a : ℝ) : IsOpen (strip (d := d) i a) :=
  isOpen_lt (by fun_prop) continuous_const

/-- Stabilizing by a constant split injection and pulling back through the
spatial projection preserve smoothness and the transverse range equation. -/
lemma strip_regular (hu : IsOpen U) (h : Retains L F i a) :
    RegularOn L (U ∩ strip i a) := by
  obtain ⟨e,p,hpe,h⟩ := h
  let W := U ∩ strip i a
  have hw : IsOpen W := hu.inter (open_strip i a)
  have hk : MapsTo Prod.snd W F.U := fun x hx => (h ⟨x,hx.1⟩ hx.2).choose
  have hs : EqOn L.s (e.toContinuousLinearMap ∘ F.s ∘ Prod.snd) W :=
    fun x hx => (h ⟨x,hx.1⟩ hx.2).choose_spec.1
  have hp (x : Ambient (dim D)) (hx : x ∈ W) (v) :
      L.P x v = e (F.P x.2 (p v)) :=
    ((h ⟨x,hx.1⟩ hx.2).choose_spec.2.2 v).1
  refine ⟨?_,?_,?_⟩
  · have h₁ := F.smoothP.comp contDiffOn_snd hk
    have h₂ := (contDiffOn_const (c := e.toContinuousLinearMap)).clm_comp
      (h₁.clm_comp (contDiffOn_const (c := p.toContinuousLinearMap)))
    apply h₂.congr
    exact fun x hx => ContinuousLinearMap.ext (hp x hx)
  · exact (e.toContinuousLinearMap.contDiff.comp_contDiffOn
      (F.smooth.comp contDiffOn_snd hk)).congr (fun x hx => hs hx)
  intro x hx hz
  have hsx : F.s x.2 = 0 := hpe.injective
    ((hs hx).symm.trans (hz.trans (map_zero e).symm))
  have eq : L.s =ᶠ[𝓝 x] e.toContinuousLinearMap ∘ F.s ∘ Prod.snd :=
    eventually_of_mem (hw.mem_nhds hx) hs
  have d := ((F.smooth.contDiffAt (F.op.mem_nhds (hk hx))).differentiableAt
    (by simp)).hasFDerivAt
  have de := HasFDerivAt.comp x (f := F.s ∘ Prod.snd) e.toContinuousLinearMap.hasFDerivAt
    (HasFDerivAt.comp x (f := Prod.snd) d hasFDerivAt_snd)
  have der (v : Ambient (dim D)) : fderiv ℝ L.s x v = e (fderiv ℝ F.s x.2 v.2) := by
    rw [eq.fderiv_eq,de.fderiv]
    rfl
  have sur := F.transverse x.2 (hk hx) hsx
  refine Subset.antisymm (range_subset_iff.mpr fun v => ?_) (range_subset_iff.mpr fun v => ?_)
  · obtain ⟨u,hu⟩ := (show fderiv ℝ F.s x.2 v.2 ∈ range (F.P x.2) by
      rw [← sur]; exact mem_range_self _)
    exact ⟨e u,by rw [hp x hx,hpe u,hu,der]⟩
  · obtain ⟨u,hu⟩ := (show F.P x.2 (p v) ∈ range (fderiv ℝ F.s x.2) by
      rw [sur]; exact mem_range_self _)
    exact ⟨(0,u),by rw [hp x hx,der]; exact congrArg e hu⟩

def endRegions {d : ℕ} (a : ℝ) : Set (Ambient d) := {z | |z.1 - 0| ≤ a ∨ |z.1 - 1| ≤ a}

lemma closed_endRegions {d : ℕ} (a : ℝ) : IsClosed (endRegions (d := d) a) :=
  (isClosed_le (show Continuous fun z : Ambient d => |z.1 - 0| by fun_prop) (continuous_const (y := a))).union
    (isClosed_le (show Continuous fun z : Ambient d => |z.1 - 1| by fun_prop) (continuous_const (y := a)))

lemma inner_endRegions {d : ℕ} (h : b < a) :
    endRegions (d := d) b ⊆ interior (endRegions a) := by
  have h1 : endRegions (d := d) b ⊆ strip 0 a ∪ strip 1 a :=
    fun _ hx => Or.imp (fun hi => lt_of_le_of_lt hi h) (fun hi => lt_of_le_of_lt hi h) hx
  have h2 : strip (d := d) 0 a ∪ strip 1 a ⊆ endRegions a :=
    fun _ hx => Or.imp le_of_lt le_of_lt hx
  exact h1.trans (interior_maximal h2 ((open_strip _ _).union (open_strip _ _)))

lemma preserved_product {t : Time} (h : Retains L F t.val a) (hp : Preserved L M (endRegions b))
    (ht : t = 0 ∨ t = 1) (hba : b ≤ a) (ho : IsOpen O) (hm : RegularOn M O) :
    ProductModel (asModel M ho hm) F t b := by
  obtain ⟨e,p,hpe,h⟩ := h
  refine ⟨e,p,hpe,?_⟩
  intro s hs x hx
  have hmem : (s.val,x) ∈ endRegions b := by
    rcases ht with rfl|rfl
    · exact Or.inl hs.le
    · exact Or.inr hs.le
  obtain ⟨j,hs',hp',hb,hd⟩ := hp ⟨_,hx⟩ hmem
  obtain ⟨k,hsk,hbk,hk⟩ := h ⟨_,j⟩ (hs.trans_le hba)
  refine ⟨k,hs'.trans hsk,hb.trans hbk,fun v => ?_⟩
  exact ⟨(DFunLike.congr_fun hp' v).trans (hk v).1,(hd v).trans (hk v).2⟩

lemma collar_regularize {f : C(Ambient (dim D),Y D)} {G : Model D (V (dim D))}
    (hf : Encodes L f) (hu : IsOpen U)
    (hz : IsClosed Z) (h : IsCompact (hits f Z)) (hs : hits f Z ⊆ U)
    (ha : 0 < a) (hF : Retains L F 0 a) (hG : Retains L G 1 a) :
    ∃ (M : Model D (Ambient (dim D))) (J : C(Time × Ambient (dim D),Y D)),
      CompactChange f J (endRegions (a/4)) ∧
      ProductModel M F 0 (a/4) ∧ ProductModel M G 1 (a/4) ∧
      ∀ x ∈ Z, Presents M x (J (1,x)) := by
  have r₀ := strip_regular hu hF
  have r₁ := strip_regular hu hG
  let N := (U ∩ strip 0 a) ∪ (U ∩ strip 1 a)
  have o₀ := hu.inter (open_strip 0 a)
  have o₁ := hu.inter (open_strip 1 a)
  have hr : RegularOn L N := by
    refine ⟨r₀.smoothP.union_of_isOpen r₁.smoothP o₀ o₁,
      r₀.smooth.union_of_isOpen r₁.smooth o₀ o₁,?_⟩
    rintro x (hx|hx)
    · exact r₀.transverse x hx
    · exact r₁.transverse x hx
  have hsub : U ∩ endRegions (a/2) ⊆ N := by
    rintro x ⟨hx,hx'|hx'⟩
    · exact .inl ⟨hx,lt_of_le_of_lt hx' (by linarith)⟩
    · exact .inr ⟨hx,lt_of_le_of_lt hx' (by linarith)⟩
  obtain ⟨O,M,ho,hm,J,hpres,hJ,hfinal⟩ := regularize L hf hu hz h hs (o₀.union o₁) hr
    (closed_endRegions _) hsub (closed_endRegions (a/4)) (inner_endRegions (by linarith))
  exact ⟨asModel M ho hm,J,hJ,preserved_product (t := 0) hF hpres (.inl rfl) (by linarith) ho hm,
    preserved_product (t := 1) hG hpres (.inr rfl) (by linarith) ho hm,hfinal⟩

end Collars

section Cylinder
variable {f g : Map D} {H : C(Time × S D,Y D)}

def slab {d : ℕ} : Set (Ambient d) := Prod.fst ⁻¹' Icc (0 : ℝ) 1

/-- Extend the based path constantly past both faces before differentiating. -/
def cylinderMap (H : C(Time × S D,Y D)) : C(Ambient (dim D),Y D) :=
  ⟨fun z => H (projIcc 0 1 zero_le_one z.1,z.2),by
    exact H.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
      (OnePoint.continuous_coe.comp continuous_snd))⟩

lemma on_slab (H : C(Time × S D,Y D)) (t : Time) (x : V (dim D)) :
    cylinderMap (D := D) H (t.val,x) = H (t,x) :=
  congrArg (fun s => H (s,x)) (projIcc_val zero_le_one t)

lemma hits_compact (h : BasedPath D f g H) : IsCompact (hits (cylinderMap (D := D) H) slab) := by
  have eq : hits (cylinderMap (D := D) H) slab =
      (fun p : Time × V (dim D) => (p.1.val,p.2)) '' {p | Hit D (H (p.1,p.2))} := by
    ext z
    constructor
    · intro hz
      let t : Time := ⟨z.1,hz.1⟩
      refine ⟨(t,z.2),?_,rfl⟩
      change Hit D (H (t,z.2))
      rw [← on_slab (D := D)]
      exact hz.2
    · rintro ⟨⟨t,x⟩,hx,rfl⟩
      refine ⟨t.property,?_⟩
      change Hit D (cylinderMap (D := D) H (t.val,x))
      rw [on_slab]
      exact hx
  rw [eq]
  exact (compact_trace D h).image (by fun_prop)

lemma on_ends (he : Ends H f g (1/4)) :
    (∀ z : Ambient (dim D), |z.1 - 0| ≤ 1/8 → cylinderMap (D := D) H z = f.val z.2) ∧
    (∀ z : Ambient (dim D), |z.1 - 1| ≤ 1/8 → cylinderMap (D := D) H z = g.val z.2) := by
  constructor
  · intro z hz
    apply (he (projIcc 0 1 zero_le_one z.1) z.2).1
    rw [coe_projIcc]
    exact max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _) (by linarith [(abs_le.mp hz).2]))
  · intro z hz
    apply (he (projIcc 0 1 zero_le_one z.1) z.2).2
    rw [coe_projIcc]
    have h : (3:ℝ)/4 < min 1 z.1 := lt_min (by norm_num) (by linarith [(abs_le.mp hz).1])
    linarith [le_max_right (0:ℝ) (min 1 z.1)]

def endDomain (F : Model D (V (dim D))) (i : ℝ) : Set (Ambient (dim D)) :=
  {z | 1/8 < |z.1 - i|} ∪ Prod.snd ⁻¹' F.U

lemma endDomain_open (F : Model D (V (dim D))) (i : ℝ) :
    IsOpen (endDomain F i) :=
  (isOpen_lt continuous_const (by fun_prop)).union (F.op.preimage continuous_snd)

variable {u : C(Ambient (dim D),Y D)}
lemma endDomain_hit (hF : ∀ x : V (dim D), Presents F x (f.val x))
    (he : ∀ z : Ambient (dim D), |z.1 - i| ≤ 1/8 → u z = f.val z.2) :
    hits u slab ⊆ endDomain F i := by
  intro z hz
  rcases lt_or_ge (1/8) |z.1 - i| with ht|ht
  · exact .inl ht
  have h : Hit D (u z) := hz.2
  rw [he z ht] at h
  exact .inr ((hF _).1 h)

lemma endDomain_matches (hF : ∀ x : V (dim D), Presents F x (f.val x))
    (he : ∀ z : Ambient (dim D), |z.1 - i| ≤ 1/8 → u z = f.val z.2)
    (s : C(U,InteriorDisk (B D) D.g))
    (hs : ∀ z : U, chart (B D) D.g (s z) = u z)
    (hu : U ⊆ endDomain F i) :
    FixedZeroPresentationSpec.Matches (totalLift (D := D) s) F i (1/8) := by
  intro z hz
  have hx : z.val.2 ∈ F.U := (hu z.property).resolve_left hz.not_gt
  obtain ⟨p,hp,hv,hy⟩ := (hF z.val.2).2 hx
  have eq : s z = ⟨p,hp⟩ :=
    (chart_open _ _).injective ((hs z).trans ((he z hz.le).trans hy.symm))
  refine ⟨hx,?_⟩
  change (s z).val.val = _
  rw [eq]
  exact hv

open P202.Cellular in
/-- On the clamped cylinder choose the lift domain so that every point
near an end is in the domain of that end's given model. -/
lemma cylinder_presentation [CWStructure X] [Finite (Σ k, Cell X k)]
    {R Q : FixedClosed n A} (F : Regular f R) (G : Regular g Q)
    (h : BasedPath D f g H) (he : Ends H f g (1/4)) :
    ∃ (U : Set (Ambient (dim D))) (m : ℕ) (L : Presentation D U m) (a : ℝ),
      Encodes L (cylinderMap (D := D) H) ∧ IsOpen U ∧ hits (cylinderMap (D := D) H) slab ⊆ U ∧
      0 < a ∧ a ≤ 1/8 ∧ Retains L F.L 0 a ∧ Retains L G.L 1 a := by
  let u := cylinderMap (D := D) H
  obtain ⟨W,hw,hh,s,hs⟩ := lift_interior D u
  obtain ⟨h0,h1⟩ := on_ends he
  let V₀ := W ∩ (endDomain F.L 0 ∩ endDomain G.L 1)
  have hv : IsOpen V₀ := hw.inter ((endDomain_open _ _).inter (endDomain_open _ _))
  have hk : hits u slab ⊆ V₀ := subset_inter (fun x hx => hh x hx.2)
    (subset_inter (endDomain_hit F.presents h0) (endDomain_hit G.presents h1))
  let l : C(V₀,InteriorDisk (B D) D.g) :=
    ⟨s ∘ inclusion inter_subset_left,s.continuous.comp (continuous_inclusion _)⟩
  have hl : ∀ z : V₀, chart (B D) D.g (l z) = u z := fun z => hs ⟨_,z.property.1⟩
  obtain ⟨U,j,m,L,a,ho,hk',hr,ha,ha',hf,hg⟩ := FixedZeroPresentation.relative D V₀ _
    hv (hits_compact h) hk (totalLift (D := D) l) F.L G.L (1/8) (by norm_num) (by norm_num)
    (endDomain_matches F.presents h0 l hl (fun _ hx => hx.2.1))
    (endDomain_matches G.presents h1 l hl (fun _ hx => hx.2.2))
  exact ⟨U,m,L,a,encodes_lift l hl hr,ho,hk',ha,ha',hf,hg⟩

end Cylinder

section Return
variable {f g : Map D} {H : C(Time × S D,Y D)}

def sliceAt (K : C(Time × Time × S D,Y D)) (s : Time) : C(Time × S D,Y D) :=
  ⟨fun z => K (s,z),by fun_prop⟩

lemma smaller_ends (he : Ends H f g a) (hle : b ≤ a) : Ends H f g b :=
  fun t x => ⟨fun h => (he t x).1 (h.trans_le hle),fun h => (he t x).2 (h.trans_le hle)⟩

/-- Restrict the ambient homotopy back to the slab and extend over its line
at infinity. The compact support is uniform in both parameters. -/
lemma back_to_sphere (h : BasedPath D f g H) (he : Ends H f g (1/4))
    {J : C(Time × Ambient (dim D),Y D)} (ha : 0 < a) (ha' : a ≤ 1/4)
    (hj : CompactChange (cylinderMap (D := D) H) J (endRegions a)) :
    ∃ K : C(Time × Time × S D,Y D), (∀ z, K (0,z) = H z) ∧
      (∀ s, BasedPath D f g (sliceAt (D := D) K s)) ∧
      (∀ s, Ends (sliceAt (D := D) K s) f g a) ∧
      ∀ t : Time, ∀ x : V (dim D), K (1,t,x) = J (1,t.val,x) := by
  let i : Time × V (dim D) → Time × S D := Prod.map id OnePoint.some
  have hi : IsOpenEmbedding i := IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
  let j : C(Time × V (dim D),Ambient (dim D)) := ⟨fun z => (z.1.val,z.2),by fun_prop⟩
  let r : C(Ambient (dim D),Time × V (dim D)) :=
    ⟨fun z => (projIcc 0 1 zero_le_one z.1,z.2),
      (continuous_projIcc.comp continuous_fst).prodMk continuous_snd⟩
  have hr : Function.LeftInverse r j := fun z => Prod.ext (projIcc_val zero_le_one z.1) rfl
  obtain ⟨B₀,hb,hout⟩ := hj.support
  obtain ⟨K,hk,hi'⟩ := compactify_paths hi H j r hr J hb
    (fun t z hz => (hout t (j z) hz).trans (on_slab (D := D) H z.1 z.2))
  have inf (s t : Time) : K (s,t,OnePoint.infty) = H (t,OnePoint.infty) := by
    apply hi'
    rintro ⟨z,hz⟩
    exact OnePoint.coe_ne_infty z.2 (congrArg Prod.snd hz)
  have fixed (s t : Time) (x : S D) (ht : t.val < a ∨ 1-t.val < a) : K (s,t,x) = H (t,x) := by
    cases x with
    | none => exact inf s t
    | some x =>
      have hm : (t.val,x) ∈ endRegions a := by
        rcases ht with ht|ht
        · left
          rw [sub_zero,abs_of_nonneg t.property.1]
          exact ht.le
        · right
          rw [abs_of_nonpos (sub_nonpos.mpr t.property.2)]
          linarith
      exact (hk s (t,x)).trans ((hj.fixed _ _ hm).trans (on_slab (D := D) H t x))
  refine ⟨K,?_,?_,?_,fun t x => hk 1 (t,x)⟩
  · rintro ⟨t,_|x⟩
    · exact inf 0 t
    · exact (hk 0 (t,x)).trans ((hj.initial _).trans (on_slab (D := D) H t x))
  · intro s
    exact ⟨fun x => (fixed s 0 x (.inl ha)).trans (h.1 x),
      fun x => (fixed s 1 x (.inr (by simpa using ha))).trans (h.2.1 x),
      fun t => (inf s t).trans (h.2.2 t)⟩
  · intro s t x
    exact ⟨fun ht => (fixed s t x (.inl ht)).trans ((he t x).1 (ht.trans_le ha')),
      fun ht => (fixed s t x (.inr ht)).trans ((he t x).2 (ht.trans_le ha'))⟩

end Return

/-- Concatenate the collar reparametrization with the compactly supported
change. Record the same fixed part for every slice of the concatenation. -/
lemma join_collars {f g : Map D} {H : C(Time × S D,Y D)}
    {B₀ K : C(Time × Time × S D,Y D)}
    (h0 : ∀ z, B₀ (0,z) = H z)
    (hb : ∀ s, BasedPath D f g (sliceAt (D := D) B₀ s))
    (hfix : ∀ b : ℝ, 0 < b → Ends H f g b →
      ∀ s, Ends (sliceAt (D := D) B₀ s) f g (min (1/4) b))
    (hmid : ∀ z, K (0,z) = B₀ (1,z))
    (hk : ∀ s, BasedPath D f g (sliceAt (D := D) K s))
    (hends : ∀ s, Ends (sliceAt (D := D) K s) f g a) (ha : a ≤ 1/4) :
    ∃ J : C(Time × Time × S D,Y D), (∀ z, J (0,z) = H z) ∧
      (∀ s, BasedPath D f g (sliceAt (D := D) J s)) ∧
      (∀ b : ℝ, 0 < b → Ends H f g b →
        ∀ s, Ends (sliceAt (D := D) J s) f g (min a b)) ∧
      sliceAt (D := D) J 1 = sliceAt (D := D) K 1 := by
  let P (J : C(Time × S D,Y D)) := BasedPath D f g J ∧
    ∀ b : ℝ, 0 < b → Ends H f g b → Ends J f g (min a b)
  let H₁ := sliceAt (D := D) B₀ 1
  let H₂ := sliceAt (D := D) K 1
  let B' : H.HomotopyWith H₁ P := ⟨⟨B₀,h0,fun _ => rfl⟩, fun s =>
    ⟨hb s, fun b h he => smaller_ends (hfix b h he s) (min_le_min ha le_rfl)⟩⟩
  let K' : H₁.HomotopyWith H₂ P := ⟨⟨K,hmid,fun _ => rfl⟩, fun s =>
    ⟨hk s, fun b _ _ => smaller_ends (hends s) (min_le_left _ _)⟩⟩
  let J := B'.trans K'
  exact ⟨J.toContinuousMap,J.map_zero_left,fun s => (J.prop s).1,fun b h he s => (J.prop s).2 b h he,
    ContinuousMap.ext J.map_one_left⟩

set_option maxHeartbeats 700000 in
/-- The transverse cylinder realizes a fixed-target normal bordism with both
prescribed normal comparisons, through a homotopy of based paths. -/
theorem relative : relativeType := by
  intro X _ _ n A D f g R Q F G H h
  obtain ⟨B₀,h0,hb,hfix,he⟩ := collar_path D h
  let H₁ := sliceAt (D := D) B₀ 1
  have h₁ : BasedPath D f g H₁ := hb 1
  have he₁ : Ends H₁ f g (1/4) := he
  obtain ⟨U,m,L,a,hL,hu,hs,ha,ha',hF,hG⟩ := cylinder_presentation F G h₁ he₁
  have hz : IsClosed (slab (d := dim D)) := isClosed_Icc.preimage continuous_fst
  obtain ⟨M,J,hJ,hprod,hprod',hp⟩ :=
    collar_regularize hL hu hz (hits_compact h₁) hs ha hF hG
  have apos : 0 < a/4 := by linarith
  have asmall : a/4 ≤ 1/4 := by linarith
  obtain ⟨K,hk₀,hk,hend,hfin⟩ := back_to_sphere h₁ he₁ apos asmall hJ
  let H₂ := sliceAt (D := D) K 1
  have h₂ : BasedPath D f g H₂ := hk 1
  have e₂ : Ends H₂ f g (a/4) := hend 1
  have presents (t : Time) (x : V (dim D)) : Presents M (t.val,x) (H₂ (t,x)) := by
    change Presents M (t.val,x) (K (1,t,x))
    rw [hfin]
    exact hp (t.val,x) t.property
  obtain ⟨w,hside,hreal⟩ := FixedZeroTrace.trace D f g R Q F G H₂ _ M h₂ e₂ apos
    presents hprod hprod' ((compact_trace D h₂).image (by fun_prop))
  obtain ⟨P,hP₀,hP,hPe,hP₁⟩ := join_collars h0 hb hfix hk₀ hk hend asmall
  refine ⟨w,M,a/4,P,hside,apos,hprod,hprod',hP₀,hP,hPe,?_⟩
  change Ends (sliceAt (D := D) P 1) f g (a/4) ∧ Realizes M (sliceAt (D := D) P 1) w.T
  rw [hP₁]
  exact ⟨e₂,hreal⟩

end Relative
end IndexGeometry.TOP08.FixedZero
