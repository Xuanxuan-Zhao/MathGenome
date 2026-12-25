import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ProjectiveTangent
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomIso
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Fundamental
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ZeroLocus_RelativeCap
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ZeroLocus_NormalGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ZeroLocus_Duality
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CompactDuality
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EulerBundle
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.RealProjectiveRing
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleOperations
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.MetricSplittings
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.LineBundles

noncomputable section

open Bundle CategoryTheory Filter Set Topology
open SmoothManifolds.ModelData (Euclidean ModelChart)
open SmoothManifolds.ProjectiveData SmoothManifolds.Projective
open SmoothManifolds.SphereTorusData (Sphere squareSum)
open SmoothManifolds.FrameData (VectorSmoothAt)
open SmoothManifolds.BundleOperations
open SmoothManifolds.BundleOperationsData (BundleSpace PullbackBundle TensorBundle TangentRealization DirectSumBundle)
open SmoothManifolds.ProductData (ProductCoordinates productAtlas productChart)
open SmoothManifolds.AtlasData (maximalExtension)
open private product_projections_smooth product_chart_mem from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential
open SmoothManifolds.BundleData (SmoothVectorBundle bundleChart)
open SmoothManifolds.MapData (IsSmoothMap)
open SmoothManifolds.DifferentialData (IsDifferential)
open JointGeometry.ZeroLocus.Specs (IsTransverse tangentTransport)
open SmoothManifolds.AtlasData (SmoothManifold)
open JointGeometry.ZeroLocus.Specs (graph)
open Geo0702.ThomData.Spec (ofSmoothBundle RealBundleAtlas bundlePair liftedSimplex fiberSimplex simplexClass)
open Geo0702.Cohomology.Spec (Absolute Relative relativePullback relativeEval forgetRelative)
open JointGeometry.ThomIso.Specs (F₂ Normalized mem_punctured)
open JointGeometry.ZeroLocus.Specs (zeros zeroPair sectionPairMap)
open P202Specs.ComplexProjectiveRing (positiveSimplexCoordinates)
open private positiveCoordinates_continuous positiveCoordinates_ne_zero from
  MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.ThomData
open scoped InnerProductSpace TensorProduct

namespace JointGeometry.ProjectiveTangent
open JointGeometry.ProjectiveTangent.Specs

private abbrev vector {n : ℕ} (x : Sphere n) : Ambient n := WithLp.toLp 2 x.val

private theorem vector_ne_zero {n : ℕ} (x : Sphere n) : vector x ≠ 0 := by
  intro hx
  have h : x.val = 0 := WithLp.toLp_injective 2 hx
  have hsq := x.property
  simp [h, squareSum] at hsq

private abbrev spanGenerator {n : ℕ} (x : Sphere n) : Line (projectiveProjection x) :=
  ⟨vector x, Submodule.mem_span_singleton_self _⟩

private theorem line_mem_smul {n : ℕ} (x : Sphere n) (u : Line (projectiveProjection x)) :
    ∃ c : ℝ, c • vector x = u.val :=
  Submodule.mem_span_singleton.mp u.property

private def coordinateMap {n : ℕ} (i : Fin (n + 1)) (p : RP n) :
    Line p →ₗ[ℝ] Euclidean 1 where
  toFun u _ := u.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coordinateMap_bijective {n : ℕ} (i : Fin (n + 1)) (p : RP n)
    (hp : p ∈ projectiveLocus i) : Function.Bijective (coordinateMap i p) := by
  induction p using Quotient.inductionOn with | _ x =>
  change projectiveProjection x ∈ projectiveLocus i at hp
  have hxi := (projection_mem_locus i x).mp hp
  constructor
  · intro u w huw
    obtain ⟨c, hc⟩ := line_mem_smul x u
    obtain ⟨d, hd⟩ := line_mem_smul x w
    have he := congrFun huw 0
    change u.val i = w.val i at he
    rw [← hc, ← hd] at he
    have eq : c * x.val i = d * x.val i := he
    have cd := (mul_right_cancel₀ hxi) eq
    exact Subtype.ext (hc.symm.trans (cd ▸ hd))
  · intro y
    refine ⟨(y 0 / x.val i) • spanGenerator x, ?_⟩
    funext j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    change y 0 / x.val i * x.val i = y 0
    exact div_mul_cancel₀ _ hxi

private def lineCoordinates {n : ℕ} (i : Fin (n + 1)) (p : RP n)
    (hp : p ∈ projectiveLocus i) : Line p ≃ₗ[ℝ] Euclidean 1 :=
  LinearEquiv.ofBijective (coordinateMap i p) (coordinateMap_bijective i p hp)

private def transitionScalar {n : ℕ} (i j : Fin (n + 1)) (p : RP n) : ℝ :=
  insertOne i (projectiveRatios i p) j

private theorem coordinate_change {n : ℕ} (i j : Fin (n + 1)) (p : RP n)
    (hi : p ∈ projectiveLocus i) (u : Line p) :
    u.val j = transitionScalar i j p * u.val i := by
  induction p using Quotient.inductionOn with | _ x =>
  change projectiveProjection x ∈ projectiveLocus i at hi
  have hxi := (projection_mem_locus i x).mp hi
  obtain ⟨c, hc⟩ := line_mem_smul x u
  rw [← hc]
  change (c • vector x) j = insertOne i (projectiveRatios i (projectiveProjection x)) j *
    (c • vector x) i
  rw [insertOne_ratios i x hxi]
  change c * x.val j = x.val j / x.val i * (c * x.val i)
  field_simp

private theorem transitionScalar_smooth {n : ℕ} (i j : Fin (n + 1)) (p : RP n)
    (hp : p ∈ projectiveLocus i) :
    VectorSmoothAt (projectiveManifold n).smoothStructure.val (transitionScalar i j) p := by
  let d := projectiveChart i
  have hd : d ∈ (projectiveManifold n).smoothStructure.val := ratioChart_mem i
  have hpd : p ∈ d.source := hp
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun y => insertOne i y j) :=
    (contDiff_apply ℝ (fun _ : Fin (n + 1) => ℝ) j).comp (contDiff_insertOne i)
  refine ⟨hF.continuous.continuousAt.comp ?_, ?_⟩
  · exact continuous_subtype_val.continuousAt.comp
      (d.continuousOn_toFun.continuousAt (d.open_source.mem_nhds hpd))
  · intro c hc hpc
    let e := c.symm.trans d
    have hs : ∀ q ∈ c.source ∩ d.source, c q ∈ e.source := by
      intro q hq
      rw [OpenPartialHomeomorph.trans_source]
      exact ⟨c.map_source hq.1, by simpa only [mem_preimage, OpenPartialHomeomorph.left_inv _ hq.1] using hq.2⟩
    obtain ⟨U, hU, hpU, G, hG, hEq⟩ :=
      ((projectiveManifold n).smoothStructure.property.1.2 c hc d hd).1
        (c p) (hs p ⟨hpc, hpd⟩)
    refine ⟨U, hU, hpU, fun y => insertOne i (G y) j, hF.comp_contDiffOn hG, ?_⟩
    have hevent : ∀ᶠ q in 𝓝 p, q ∈ c.source ∩ d.source :=
      (c.open_source.inter d.open_source).mem_nhds ⟨hpc, hpd⟩
    have hpre : ∀ᶠ q in 𝓝 p, (c q).val ∈ U :=
      (continuous_subtype_val.continuousAt.comp
        (c.continuousOn_toFun.continuousAt (c.open_source.mem_nhds hpc)))
          (hU.mem_nhds hpU)
    filter_upwards [hevent, hpre] with q hq hqU
    have heq := hEq (c q) (hs q hq) hqU
    change G (c q).val = (d (c.symm (c q))).val at heq
    rw [c.left_inv hq.1] at heq
    exact congrArg (fun y => insertOne i y j) heq

private def linePresentation (n : ℕ) :
    CoordinatePresentation (projectiveManifold n) 1 (Fin (n + 1)) Line where
  domain := projectiveLocus
  isOpen_domain := isOpen_locus
  covers := locus_cover
  coord := lineCoordinates
  transition i j p := transitionScalar i j p • ContinuousLinearMap.id ℝ (Euclidean 1)
  transition_eq i j p hi hj y := by
    let u := (lineCoordinates i p hi).symm y
    have hu : ∀ k : Fin 1, u.val i = y k := by
      intro k
      exact congrFun ((lineCoordinates i p hi).apply_symm_apply y) k
    funext k
    change transitionScalar i j p * y k = u.val j
    rw [← hu k, coordinate_change i j p hi u]
  smooth i j p hi _ :=
    (transitionScalar_smooth i j p hi).postcomp
      (contDiff_id.smul contDiff_const)

theorem tautological : Specs.tautologicalType := by
  intro n
  obtain ⟨L, hd, hc⟩ := (linePresentation n).exists_bundle
  letI := L.topology
  obtain ⟨D⟩ := exists_dual L.bundle
  letI := D.space.topology
  obtain ⟨t, ht, _⟩ := JointGeometry.ThomIso.thomClass_existsUnique (ofSmoothBundle D.space.bundle)
  exact ⟨⟨L, hd, fun i p hp u => congrFun (hc i p hp u) 0, D, t, ht⟩⟩

/-- Compactness uses the antipodal quotient topology of the ratio-chart space. -/
theorem projective_closed (n : ℕ) : JointGeometry.Smooth.IsClosedManifold (projectiveManifold n) :=
  ⟨(P202.Cohomology.RealProjectiveRing.smoothProjectiveHomeomorph n).compactSpace,
   SmoothManifolds.intrinsicBoundary_euclidean (projectiveManifold n)⟩

theorem orthogonalPairs_isClosed {a b : ℕ} (h : a ≤ b) : IsClosed (orthogonalPairs h) := by
  have hq := (projection_isOpenQuotientMap a).prodMap (projection_isOpenQuotientMap b)
  apply hq.isQuotientMap.isCoinducing.isClosed_preimage.mp
  have he : (Prod.map (@projectiveProjection a) (@projectiveProjection b)) ⁻¹' orthogonalPairs h =
      {p : Sphere a × Sphere b | ⟪pad h (vector p.1), vector p.2⟫_ℝ = 0} := by
    ext p
    change (∀ (u : Line (projectiveProjection p.1)) (v : Line (projectiveProjection p.2)),
      ⟪pad h u.val, v.val⟫_ℝ = 0) ↔ ⟪pad h (vector p.1), vector p.2⟫_ℝ = 0
    constructor
    · exact fun hz => hz (spanGenerator p.1) (spanGenerator p.2)
    · intro hz u v
      obtain ⟨c, hc⟩ := line_mem_smul p.1 u
      obtain ⟨d, hd⟩ := line_mem_smul p.2 v
      rw [← hc, ← hd, map_smul, real_inner_smul_left, inner_smul_right, hz]
      simp
  rw [he]
  apply isClosed_eq _ continuous_const
  have hvec (n : ℕ) : Continuous (vector (n := n)) :=
    (PiLp.continuous_toLp 2 _).comp continuous_subtype_val
  exact ((pad h).continuous.comp ((hvec a).comp continuous_fst)).inner
    ((hvec b).comp continuous_snd)

theorem orthogonalPairs_isCompact {a b : ℕ} (h : a ≤ b) :
    IsCompact (orthogonalPairs h) := by
  letI := (projective_closed a).1
  letI := (projective_closed b).1
  exact (orthogonalPairs_isClosed h).isCompact

private def tensorDualEquiv {a b : ℕ} (p : RP a × RP b) :
    TensorLine p ≃ₗ[ℝ] Module.Dual ℝ (Line p.1 ⊗[ℝ] Line p.2) :=
  TensorProduct.dualDistribEquiv ℝ _ _

/-- The section of the tensor of dual lines induced by the ambient inner product. -/
def innerProductSection {a b : ℕ} (h : a ≤ b) (p : RP a × RP b) : TensorLine p :=
  (tensorDualEquiv p).symm (TensorProduct.lift
    ((innerₗ (F := Ambient b)).compl₁₂
      ((pad h).toLinearMap.comp (lineSubmodule p.1).subtype) (lineSubmodule p.2).subtype))

@[simp]
theorem evaluate_innerProductSection {a b : ℕ} (h : a ≤ b) (p : RP a × RP b)
    (u : Line p.1) (v : Line p.2) :
    evaluateTensor (innerProductSection h p) u v = ⟪pad h u.val, v.val⟫_ℝ := by
  change TensorProduct.dualDistrib ℝ _ _ _ _ = _
  rw [← TensorProduct.toLinearMap_dualDistribEquiv]
  change tensorDualEquiv p (innerProductSection h p) (u ⊗ₜ[ℝ] v) = _
  rw [innerProductSection, LinearEquiv.apply_symm_apply]
  rfl

theorem zeros_innerProductSection {a b : ℕ} (h : a ≤ b) :
    JointGeometry.ZeroLocus.Specs.zeros (innerProductSection h) = orthogonalPairs h := by
  ext p
  change innerProductSection h p = 0 ↔ _
  constructor
  · intro hp u v
    rw [← evaluate_innerProductSection h p u v, hp]
    simp [evaluateTensor]
  · intro hp
    apply (tensorDualEquiv p).injective
    apply TensorProduct.ext'
    intro u v
    rw [map_zero, LinearMap.zero_apply]
    rw [tensorDualEquiv, ← LinearEquiv.coe_coe, TensorProduct.toLinearMap_dualDistribEquiv]
    exact (evaluate_innerProductSection h p u v).trans (hp u v)

/-- A section obtained by restricting an ambient coordinate to the line. -/
def coordinateSection {n : ℕ} (j : Fin (n + 1)) (p : RP n) : Dual p where
  toFun u := u.val j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem coordinateSection_in_chart {n : ℕ} (A : Tautological n)
    (i j : Fin (n + 1)) (p : RP n) (hi : p ∈ projectiveLocus i) :
    letI := A.line.topology
    letI := A.dual.space.topology
    ((A.dual.space.bundle.trivialization i) ⟨p, coordinateSection j p⟩).2 0 =
      transitionScalar i j p := by
  letI := A.line.topology
  letI := A.dual.space.topology
  let e := A.line.bundle.trivialization i
  have hib : p ∈ A.line.bundle.baseSet i := (A.domain i).symm ▸ hi
  have hie : p ∈ e.baseSet := (A.line.bundle.trivialization_baseSet i).symm ▸ hib
  rw [A.dual.coordinates i p hib]
  let u : Line p := e.symm p (Pi.single 0 1)
  have h₁ : u.val i = 1 := by
    rw [← A.coordinate i p hi u]
    change (e ⟨p, e.symm p (Pi.single 0 1)⟩).2 0 = 1
    rw [e.apply_mk_symm hie]
    simp
  change u.val j = _
  rw [coordinate_change i j p hi u, h₁, mul_one]

private theorem smooth_section_of_coordinates
    {n r : ℕ} {a : SmoothManifolds.ModelKind} {M : Type} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type} {E : M → Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (s : ∀ p, E p)
    (hs : ∀ p, ∃ i, p ∈ B.baseSet i ∧ VectorSmoothAt S.smoothStructure.val
      (fun q => ((B.trivialization i) (graph s q)).2) p) :
    IsSmoothMap S B.totalManifold (graph s) := by
  intro p
  obtain ⟨i, hi, hs⟩ := hs p
  let e := B.trivialization i
  have hie : p ∈ e.baseSet := (B.trivialization_baseSet i).symm ▸ hi
  have hmem : ∀ᶠ y in 𝓝 p, y ∈ e.baseSet := e.open_baseSet.mem_nhds hie
  obtain ⟨c, hc, hpc⟩ := S.smoothStructure.property.1.1 p
  have hcont : ContinuousAt (graph (r := r) s) p := by
    have hpair : ContinuousAt (fun y => (y, (e (graph s y)).2)) p :=
      continuousAt_id.prodMk hs.1
    have ht : (p, (e (graph s p)).2) ∈ e.target := e.mem_target.mpr hie
    have hecont := e.toOpenPartialHomeomorph.continuousAt_symm ht
    apply (hecont.comp (f := fun y => (y, (e (graph s y)).2)) (x := p) hpair).congr_of_eventuallyEq
    filter_upwards [hmem] with y hy
    have hye : (y, (e (graph s y)).2) = e (graph s y) :=
      Prod.ext (e.coe_fst' (x := graph s y) hy).symm rfl
    rw [Function.comp_apply, hye]
    exact (e.toOpenPartialHomeomorph.left_inv (e.mem_source.mpr hy)).symm
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    S.smoothStructure.property.1 B.totalManifold.smoothStructure.property.1 (graph s) p).mpr
  refine ⟨hcont, c, hc, bundleChart B.coordinates e c, B.chart_mem i c hc, hpc,
    (SmoothManifolds.BundleData.mem_bundleChart_source _ _ _ _).mpr ⟨hie, hpc⟩, ?_⟩
  obtain ⟨W, hW, hpW, F, hF, heF⟩ := hs.2 c hc hpc
  refine ⟨W, hW, hpW, fun z => B.coordinates.linearEquiv (z, F z),
    B.coordinates.linearEquiv.contDiff.contDiffOn.comp
      (contDiffOn_id.prodMk hF) (mapsTo_univ _ _), ?_⟩
  filter_upwards [heF, hmem] with y hy hyi
  change B.coordinates.linearEquiv ((c y).val, F (c y).val) = _
  rw [SmoothManifolds.BundleData.bundleChart_val B.coordinates e c (graph s y) hyi]
  exact congrArg (fun v => B.coordinates.linearEquiv ((c y).val, v)) hy

theorem coordinateSection_smooth {n : ℕ} (A : Tautological n) (j : Fin (n + 1)) :
    letI := A.line.topology
    letI := A.dual.space.topology
    IsSmoothMap (projectiveManifold n) A.dual.space.bundle.totalManifold
      (graph (coordinateSection j)) := by
  letI := A.line.topology
  letI := A.dual.space.topology
  apply smooth_section_of_coordinates A.dual.space.bundle
  intro p
  obtain ⟨i, hi⟩ := locus_cover p
  refine ⟨i, ?_, ?_⟩
  · rwa [A.dual.baseSet, A.domain]
  · have hs := (transitionScalar_smooth i j p hi).postcomp
      (f := transitionScalar i j)
      (h := fun v : ℝ => fun _ : Fin 1 => v) (contDiff_pi.mpr (fun _ => contDiff_id))
    apply hs.congr
    filter_upwards [(isOpen_locus i).mem_nhds hi] with q hq
    funext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    exact (coordinateSection_in_chart A i j q hq).symm

private theorem sectionPullback_ne_zero_of_slice
    {M : Type} [TopologicalSpace M] {r : ℕ} {ι : Type} {E : M → Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : RealBundleAtlas r ι E) (s : ∀ p, E p) (hs : Continuous (graph (r := r) s))
    (t : Relative F₂ (bundlePair B) r) (ht : Normalized B t)
    (i : ι) (g : C(Euclidean r, M))
    (hg : ∀ v, g v ∈ B.baseSet i)
    (hc : ∀ v, ((B.trivialization i) (graph s (g v))).2 = v) :
    relativePullback F₂ (sectionPairMap B s hs) r t ≠ 0 := by
  let P := liftedSimplex.{0} r
  let z : P.space → Euclidean r := fun x : ULift.{0} _ => positiveSimplexCoordinates r x.down
  have hz : Continuous z := (positiveCoordinates_continuous r).comp continuous_uliftDown
  let e := B.trivialization i
  let y : unitInterval × P.space → Euclidean r := fun p => (1 - p.1.val) • z p.2
  have hy : Continuous y :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul (hz.comp continuous_snd)
  let c : unitInterval × P.space → e.baseSet := fun p => ⟨g (y p), hg _⟩
  have hcont : Continuous c := (g.continuous.comp hy).subtype_mk _
  let H : unitInterval × P.space → (bundlePair B).space :=
    fun p => ((e.preimageHomeomorph Subset.rfl).symm (c p, z p.2)).val
  have hH : Continuous H := by
    change Continuous (Subtype.val ∘ (e.preimageHomeomorph Subset.rfl).symm ∘
      (fun p : unitInterval × P.space => (c p, z p.2)))
    exact continuous_subtype_val.comp
      ((e.preimageHomeomorph Subset.rfl).symm.continuous.comp (hcont.prodMk (hz.comp continuous_snd)))
  have hHval (p : unitInterval × P.space) :
      H p = ⟨g (y p), e.symm (g (y p)) (z p.2)⟩ := by
    change ((e.preimageHomeomorph Subset.rfl).symm (c p, z p.2)).val = _
    rw [Trivialization.preimageHomeomorph_symm_apply, e.mk_symm (c p).property]
  have hH0 (x : P.space) : H (0,x) = graph s (g (z x)) := by
    rw [hHval]
    have h0 : y (0,x) = z x := by simp [y]
    rw [h0]
    have heq := congrArg (e.symm (g (z x))) (hc (z x)).symm
    change e.symm (g (z x)) (z x) = e.symm (g (z x)) (e ⟨g (z x), s (g (z x))⟩).2 at heq
    rw [e.symm_apply_apply_mk (hg _)] at heq
    exact congrArg (fun v => (⟨g (z x), v⟩ : TotalSpace (Euclidean r) E)) heq
  have hHnz (p : unitInterval × P.space) (hp : p.2 ∈ P.subspace) :
      H p ∈ (bundlePair B).subspace := by
    apply (mem_punctured B _).2
    rw [hHval]
    letI := B.linear i
    change e.symm (g (y p)) (z p.2) ≠ 0
    rw [← e.linearEquivAt_symm_apply (R := ℝ) _ (hg _)]
    exact ((e.linearEquivAt ℝ _ (hg _)).symm.map_ne_zero_iff).2
      (positiveCoordinates_ne_zero ⟨p.2.down, hp⟩)
  let d : P ⟶ zeroPair s :=
    ⟨TopCat.ofHom ⟨fun x => g (z x), g.continuous.comp hz⟩, by
      intro x hx
      have hh := hHnz (0,x) hx
      rw [hH0 x] at hh
      exact (mem_punctured B (graph s (g (z x)))).1 hh⟩
  let b : Module.Basis (Fin r) ℝ (E (g 0)) :=
    Module.Basis.ofEquivFun (B.fiberCoordinates i (g 0) (hg 0))
  have hhom : P202Specs.PrismHomotopy.PairHomotopy
      (d ≫ sectionPairMap B s hs) (fiberSimplex B (g 0) b) := by
    refine ⟨{ toFun := H, continuous_toFun := hH, map_zero_left := hH0, map_one_left := ?_ },
      fun t x => hHnz (t,x.val) x.property⟩
    intro x
    rw [hHval]
    have h₁ : y (1,x) = 0 := by simp [y]
    rw [h₁]
    rfl
  have he := JointGeometry.ZeroLocus.RelativeCap.sectionPullback_evaluates_one
    B s hs t ht (⟨g 0, by
      change s (g 0) = 0
      letI := B.linear i
      apply (e.linearEquivAt ℝ (g 0) (hg 0)).injective
      exact (hc 0).trans (map_zero _).symm⟩ : zeros s) b d hhom
  intro h
  let μ : P202Specs.RelativeSingularChains.relativeHomology F₂ F₂ (zeroPair s) (r : ℤ) :=
    ((P202Specs.RelativeSingularChains.relativeHomologyFunctor F₂ F₂ (r : ℤ)).map d)
      (simplexClass F₂ r)
  change relativeEval F₂ (zeroPair s) (r : ℤ)
    (relativePullback F₂ (sectionPairMap B s hs) (r : ℤ) t) μ = 1 at he
  rw [h, map_zero, LinearMap.zero_apply] at he
  exact zero_ne_one he

theorem classOne_ne_zero (n : ℕ) (A : Tautological (n + 1)) : classOne A ≠ 0 := by
  letI := A.line.topology
  letI := A.dual.space.topology
  let D := ofSmoothBundle A.dual.space.bundle
  let i : Fin (n + 2) := 0
  let j : Fin (n + 2) := i.succAbove 0
  let s := coordinateSection j
  have hs : Continuous (graph (r := 1) s) :=
    continuous_iff_continuousAt.mpr fun p => (coordinateSection_smooth A j p).1
  have hnot : (zeros s)ᶜ = projectiveLocus j := by
    ext p
    induction p using Quotient.inductionOn with | _ x =>
    change (coordinateSection j (projectiveProjection x) ≠ 0) ↔
      projectiveProjection x ∈ projectiveLocus j
    rw [projection_mem_locus]
    constructor
    · intro hz hx
      apply hz
      ext u
      obtain ⟨r, hr⟩ := line_mem_smul x u
      change u.val j = 0
      rw [← hr]
      change r * x.val j = 0
      rw [hx, mul_zero]
    · intro hx hz
      apply hx
      exact congrArg (fun f : Dual (projectiveProjection x) => f (spanGenerator x)) hz
  haveI : ContractibleSpace (zeroPair s).sub := by
    change ContractibleSpace (↑((zeros s)ᶜ))
    rw [hnot]
    exact ((projectiveChart j).toHomeomorphSourceTarget.trans
      ((Homeomorph.Set.univ _).trans (Homeomorph.Set.univ (Euclidean (n + 1))))).contractibleSpace
  let g : C(Euclidean 1, RP (n + 1)) :=
    ⟨fun v => projectiveInverse i (Pi.single 0 (v 0)),
      (continuous_inverse i).comp (continuous_pi fun k => by
        by_cases hk : k = 0
        · subst k; simpa only [Pi.single_eq_same] using (continuous_apply (0 : Fin 1))
        · simp only [Pi.single_eq_of_ne hk]; exact continuous_const)⟩
  have hg (v : Euclidean 1) : g v ∈ D.baseSet i := by
    change g v ∈ (A.dual.space.bundle.trivialization i).baseSet
    rw [A.dual.space.bundle.trivialization_baseSet, A.dual.baseSet, A.domain]
    exact inverse_mem_locus i _
  have hc (v : Euclidean 1) : ((D.trivialization i) (graph s (g v))).2 = v := by
    have hi : g v ∈ projectiveLocus i := inverse_mem_locus i _
    funext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    change ((A.dual.space.bundle.trivialization i) ⟨g v, coordinateSection j (g v)⟩).2 0 = _
    rw [coordinateSection_in_chart A i j (g v) hi]
    change insertOne i (projectiveRatios i (projectiveInverse i (Pi.single 0 (v 0)))) (i.succAbove 0) = _
    rw [ratios_inverse]
    simp [insertOne]
  have hn := sectionPullback_ne_zero_of_slice D s hs A.thom A.normalized i g hg hc
  intro h
  apply hn
  apply P202.Cohomology.RealProjectiveRing.HyperplaneOrdinary.forget_one_injective_of_contractible
    F₂ F₂ (zeroPair s)
  change forgetRelative F₂ (zeroPair s) 1 (relativePullback F₂ (sectionPairMap D s hs) 1 A.thom) =
    forgetRelative F₂ (zeroPair s) 1 0
  have he := JointGeometry.ZeroLocus.RelativeCap.forgetSectionPullback D s hs A.thom
  exact he.trans (h.trans ((forgetRelative F₂ (zeroPair s) 1).map_zero).symm)

open P202Specs.RealProjectiveRing (cupPower kronecker)
open P202Specs.CompactOrientation (absoluteToSupported HasLocalValues)
open P202Specs.RelativeFundamentalClass (absoluteLocalValues)
open P202Specs.LocalOrientation (localPair)
open _root_.Specs.JointGeometry.GEO13_Fundamental (closedClassValue)

private theorem topClass_evaluates_one (n : ℕ)
    (hS : JointGeometry.Smooth.IsClosedManifold (projectiveManifold n))
    (u : P202Specs.CupProduct.H F₂ (TopCat.of (RP n)) n) (hu : u ≠ 0) :
    kronecker (TopCat.of (RP n)) n u (closedClassValue (projectiveManifold n) hS) = 1 := by
  let μ := closedClassValue (projectiveManifold n) hS
  let o := absoluteLocalValues F₂ n μ
  let p : RP n := projectiveInverse 0 0
  have hgen := (JointGeometry.Fundamental.closedClass_spec (projectiveManifold n) hS).1 p
  obtain ⟨v, _, hv⟩ :=
    P202.Cohomology.RealProjectiveRing.normalizedRelativeClass (localPair (RP n) p) (n : ℤ) (o p) hgen
  have ho : HasLocalValues F₂ o Set.univ (absoluteToSupported F₂ (RP n) n μ) := fun _ _ => rfl
  have hval : kronecker (TopCat.of (RP n)) n (forgetRelative F₂ (localPair (RP n) p) n v) μ = 1 :=
    P202.Cohomology.RealProjectiveRing.localEvaluation_one F₂ n p o μ ho v hv
  have hn : forgetRelative F₂ (localPair (RP n) p) n v ≠ 0 := by
    intro hz
    rw [hz] at hval
    change kronecker (TopCat.of (RP n)) n (0 : P202Specs.CupProduct.H F₂ (TopCat.of (RP n)) n) μ = 1 at hval
    let K := kronecker (TopCat.of (RP n)) n
    have hzero : K 0 μ = 0 := DFunLike.congr_fun K.map_zero μ
    exact zero_ne_one (hzero.symm.trans hval)
  let e := P202.Cohomology.RealProjectiveRing.smoothCohomologyCoordinate n n le_rfl
  have heq := P202.Cohomology.RealProjectiveRing.modTwoGeneratorUnique _
    u (forgetRelative F₂ (localPair (RP n) p) n v)
    (P202.Cohomology.RealProjectiveRing.generatorOfNonzero e u hu)
    (P202.Cohomology.RealProjectiveRing.generatorOfNonzero e _ hn)
  rw [heq]
  exact hval

theorem topPower : Specs.topPowerType := by
  intro n A hS
  let C := JointGeometry.CohomologyRing.Specs.naturalRing.ring (TopCat.of (RP n))
  apply topClass_evaluates_one n hS
  change cupPower C (classOne A) n ≠ 0
  cases n with
  | zero =>
    letI := C.gradedRing
    let e := P202.Cohomology.RealProjectiveRing.smoothCohomologyCoordinate 0 0 le_rfl
    let w := e.symm (1 : F₂)
    have hw : w ≠ 0 := e.symm.map_ne_zero_iff.mpr one_ne_zero
    intro hz
    have hone : (1 : P202Specs.CupProduct.HStar F₂ (TopCat.of (RP 0))) = 0 := by
      change DirectSum.of _ 0 (cupPower C (classOne A) 0) = 0
      rw [hz, map_zero]
    have hnonzero : DirectSum.of _ 0 w ≠ 0 := by
      intro h
      apply hw
      exact (DirectSum.of_injective 0) (h.trans (map_zero _).symm)
    exact hnonzero (by
      calc
        DirectSum.of _ 0 w = 1 * DirectSum.of _ 0 w := (one_mul _).symm
        _ = 0 := by rw [hone, zero_mul])
  | succ n =>
    exact P202.Cohomology.RealProjectiveRing.smoothProjective_topPower_ne_zero
      JointGeometry.CohomologyRing.Specs.naturalRelativeProduct n C (classOne A)
      (classOne_ne_zero n A)

private def affineRatios {n : ℕ} (i : Fin (n + 1)) (v : Ambient n) : Euclidean n :=
  fun j => v (i.succAbove j) / v i

private theorem insertOne_affineRatios {n : ℕ} (i : Fin (n + 1)) (v : Ambient n)
    (hi : v i ≠ 0) (j : Fin (n + 1)) :
    insertOne i (affineRatios i v) j = v j / v i := by
  obtain rfl | ⟨k, rfl⟩ := i.eq_self_or_eq_succAbove j
  · simp [insertOne, hi]
  · simp [insertOne, affineRatios]

private def ratioDifferential {n : ℕ} (i : Fin (n + 1)) (v : Ambient n) :
    Ambient n →ₗ[ℝ] Euclidean n where
  toFun w j := (w (i.succAbove j) * v i - v (i.succAbove j) * w i) / (v i)^2
  map_add' u w := by ext j; simp only [PiLp.add_apply, Pi.add_apply]; ring
  map_smul' r w := by ext j; simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

set_option backward.isDefEq.respectTransparency false in
private theorem ratios_hasDerivAt {n : ℕ} (i : Fin (n + 1))
    (v w : Ambient n) (hi : v i ≠ 0) :
    HasDerivAt (fun t : ℝ => affineRatios i (v + t • w)) (ratioDifferential i v w) 0 := by
  apply hasDerivAt_pi.mpr
  intro j
  have H (k : Fin (n + 1)) : HasDerivAt (fun t : ℝ => v k + t * w k) (w k) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (w k)).const_add (v k))
  change HasDerivAt (fun t : ℝ => (v (i.succAbove j) + t * w (i.succAbove j)) /
    (v i + t * w i)) ((w (i.succAbove j) * v i - v (i.succAbove j) * w i) / (v i)^2) 0
  have hdiv := (H (i.succAbove j)).div (H i) (by simpa using hi)
  simp only [zero_mul, add_zero, mul_comm (w i) (v (i.succAbove j))] at hdiv
  exact hdiv

private theorem ratioDifferential_bijective {n : ℕ} (x : Sphere n) (i : Fin (n + 1))
    (hi : x.val i ≠ 0) :
    Function.Bijective (fun w : Perp (projectiveProjection x) =>
      ratioDifferential i (vector x) w.val) := by
  let v := vector x
  let L := lineSubmodule (projectiveProjection x)
  let D := ratioDifferential i v
  let T := D.comp Lᗮ.subtype
  have hDv : D v = 0 := by
    funext j
    change (v (i.succAbove j) * v i - v (i.succAbove j) * v i) / (v i)^2 = 0
    rw [sub_self, zero_div]
  have hzero (w : L) : D w.val = 0 := by
    obtain ⟨c, hc⟩ := line_mem_smul x w
    rw [← hc, map_smul]
    change c • D v = 0
    rw [hDv, smul_zero]
  have hker (w : Ambient n) (hw : D w = 0) : w ∈ L := by
    apply Submodule.mem_span_singleton.mpr
    refine ⟨w i / v i, ?_⟩
    ext j
    obtain rfl | ⟨k, rfl⟩ := i.eq_self_or_eq_succAbove j
    · exact div_mul_cancel₀ _ hi
    · have hk := congrFun hw k
      change (w (i.succAbove k) * v i - v (i.succAbove k) * w i) / (v i)^2 = 0 at hk
      have he := sub_eq_zero.mp ((div_eq_zero_iff.mp hk).resolve_right (pow_ne_zero _ hi))
      change w i / v i * v (i.succAbove k) = w (i.succAbove k)
      rw [div_mul_eq_mul_div, div_eq_iff hi]
      exact (mul_comm _ _).trans he.symm
  change Function.Bijective T
  constructor
  · apply LinearMap.ker_eq_bot.mp
    refine le_antisymm (fun w hw => ?_) bot_le
    have hwL : w.val ∈ L := hker w.val hw
    have hbot := (Submodule.disjoint_def.mp L.isCompl_orthogonal.disjoint) w.val hwL w.property
    simpa only [Submodule.mem_bot] using (Subtype.ext hbot : w = 0)
  · intro y
    let z : Ambient n := WithLp.toLp 2 (i.insertNth 0 (v i • y))
    let e := L.prodEquivOfIsCompl Lᗮ L.isCompl_orthogonal
    refine ⟨(e.symm z).2, ?_⟩
    have he : ((e.symm z).1 : Ambient n) + ((e.symm z).2 : Ambient n) = z :=
      e.apply_symm_apply z
    change D ((e.symm z).2).val = _
    have ht := congrArg D he
    rw [map_add, hzero, zero_add] at ht
    rw [ht]
    funext j
    have hz : z.ofLp = @Fin.insertNth n (fun _ : Fin (n + 1) => ℝ) i 0 (v i • y) := rfl
    change (z (i.succAbove j) * v i - v (i.succAbove j) * z i) / (v i)^2 = y j
    change (z.ofLp (i.succAbove j) * v i - v (i.succAbove j) * z.ofLp i) / (v i)^2 = y j
    rw [hz, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
    simp only [Pi.smul_apply, smul_eq_mul, mul_zero, sub_zero]
    field_simp [show v i ≠ 0 from hi]

open SmoothManifolds.TangentBundleData (TangentBundleStructure)
open SmoothManifolds.TangentData (TangentSpace)

private theorem ratioDifferential_transition {n : ℕ} (i j : Fin (n + 1))
    (v w : Ambient n) (hi : v i ≠ 0) (hj : v j ≠ 0) :
    ratioDifferential j v w =
      fderiv ℝ (projectiveTransition i j) (affineRatios i v) (ratioDifferential i v w) := by
  have hmem : affineRatios i v ∈ projectiveOverlap i j := by
    change insertOne i (affineRatios i v) j ≠ 0
    rw [insertOne_affineRatios i v hi]
    exact div_ne_zero hj hi
  have hdiff := ((contDiffOn_transition i j).contDiffAt
    ((isOpen_overlap i j).mem_nhds hmem)).differentiableAt (by simp)
  let c := fun t : ℝ => v + t • w
  have hc (k : Fin (n + 1)) : Continuous (fun t => c t k) := by
    change Continuous (fun t : ℝ => v k + t * w k)
    fun_prop
  have hne (k : Fin (n + 1)) (hk : v k ≠ 0) : ∀ᶠ t in 𝓝 0, c t k ≠ 0 :=
    (isOpen_ne_fun (hc k) continuous_const).mem_nhds (by simpa [c] using hk)
  have heq : (fun t => affineRatios j (c t)) =ᶠ[𝓝 0]
      (fun t => projectiveTransition i j (affineRatios i (c t))) := by
    filter_upwards [hne i hi, hne j hj] with t hti htj
    funext k
    change c t (j.succAbove k) / c t j =
      insertOne i (affineRatios i (c t)) (j.succAbove k) / insertOne i (affineRatios i (c t)) j
    rw [insertOne_affineRatios _ _ hti, insertOne_affineRatios _ _ hti]
    exact (div_div_div_cancel_right₀ hti _ _).symm
  have hD := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ratios_hasDerivAt i v w hi) (by simp [c])
  exact (ratios_hasDerivAt j v w hj).unique (hD.congr_of_eventuallyEq heq)

private def homRatioCoordinates {n : ℕ} (x : Sphere n) (i : Fin (n + 1)) (hi : x.val i ≠ 0) :
    (Line (projectiveProjection x) →ₗ[ℝ] Perp (projectiveProjection x)) ≃ₗ[ℝ] Euclidean n := by
  let e : ℝ ≃ₗ[ℝ] Line (projectiveProjection x) :=
    LinearEquiv.toSpanNonzeroSingleton ℝ (Ambient n) (vector x) (vector_ne_zero x)
  let ev := (LinearEquiv.arrowCongr e.symm (LinearEquiv.refl ℝ (Perp (projectiveProjection x)))).trans
    (LinearMap.ringLmapEquivSelf ℝ ℝ (Perp (projectiveProjection x)))
  exact ev.trans (LinearEquiv.ofBijective
    ((ratioDifferential i (vector x)).comp (lineSubmodule (projectiveProjection x))ᗮ.subtype)
    (ratioDifferential_bijective x i hi))

private theorem homRatioCoordinates_apply {n : ℕ} (x : Sphere n) (i : Fin (n + 1))
    (hi : x.val i ≠ 0) (w : Line (projectiveProjection x) →ₗ[ℝ] Perp (projectiveProjection x)) :
    homRatioCoordinates x i hi w = ratioDifferential i (vector x) (w (spanGenerator x)).val := by
  change ratioDifferential i (vector x) (w
    (LinearEquiv.toSpanNonzeroSingleton ℝ (Ambient n) (vector x) (vector_ne_zero x) 1)).val = _
  rw [LinearEquiv.toSpanNonzeroSingleton_one]
  rfl

private theorem homRatioCoordinates_compatible {n : ℕ}
    (TB : TangentBundleStructure (projectiveManifold n))
    (x : Sphere n) (i j : Fin (n + 1))
    (hi : projectiveProjection x ∈ (projectiveChart i).source)
    (hj : projectiveProjection x ∈ (projectiveChart j).source)
    (d : TangentSpace (projectiveManifold n) (projectiveProjection x)) :
    let K := TB.fiberCoordinates
    let w := (homRatioCoordinates x i ((projection_mem_locus i x).mp hi)).symm
      (K.equiv (projectiveChart i) (ratioChart_mem i) (projectiveProjection x) hi d)
    ratioDifferential j (vector x) (w (spanGenerator x)).val =
      K.equiv (projectiveChart j) (ratioChart_mem j) (projectiveProjection x) hj d := by
  intro K w
  let p := projectiveProjection x
  have hev : (fun q => projectiveTransition i j ((projectiveChart i) q).val) =ᶠ[𝓝 p]
      (fun q => ((projectiveChart j) q).val) := by
    filter_upwards [((isOpen_locus i).inter (isOpen_locus j)).mem_nhds ⟨hi, hj⟩] with q hq
    exact (transition_ratios i j q hq.1).symm
  have hJac := SmoothManifolds.TangentBundle.transition_jacobian (projectiveManifold n) K
    (projectiveChart i) (projectiveChart j) (ratioChart_mem i) (ratioChart_mem j) p hi hj
    (projectiveOverlap i j) (projectiveTransition i j) (isOpen_overlap i j)
    (overlap_ratios i j p hi hj) (contDiffOn_transition i j) hev d
  rw [ratioDifferential_transition i j _ _ ((projection_mem_locus i x).mp hi)
    ((projection_mem_locus j x).mp hj), ← homRatioCoordinates_apply x i ((projection_mem_locus i x).mp hi)]
  change _ = _
  rw [show homRatioCoordinates x i ((projection_mem_locus i x).mp hi) w =
    K.equiv (projectiveChart i) (ratioChart_mem i) p hi d from LinearEquiv.apply_symm_apply _ _, hJac]
  rfl

private theorem ratioDifferential_neg {n : ℕ} (i : Fin (n + 1)) (v w : Ambient n) :
    ratioDifferential i (-v) (-w) = ratioDifferential i v w := by
  funext j
  change (-w (i.succAbove j) * -v i - -v (i.succAbove j) * -w i) / (-v i)^2 = _
  simp only [neg_mul_neg, neg_sq]
  rfl

private def representativeVector {n : ℕ} {p : RP n} (x : Sphere n)
    (hx : projectiveProjection x = p) : Line p :=
  ⟨vector x, hx ▸ (spanGenerator x).property⟩

private theorem graphIdentification_at {n : ℕ}
    (TB : TangentBundleStructure (projectiveManifold n)) (p : RP n) :
    ∃ g : TangentSpace (projectiveManifold n) p ≃ₗ[ℝ] (Line p →ₗ[ℝ] Perp p),
      ∀ (x : Sphere n) (hx : projectiveProjection x = p) (i : Fin (n + 1))
        (hi : p ∈ (projectiveChart i).source) (d : TangentSpace (projectiveManifold n) p),
        ratioDifferential i (vector x) (g d (representativeVector x hx)).val =
          TB.fiberCoordinates.equiv (projectiveChart i) (ratioChart_mem i) p hi d := by
  induction p using Quotient.inductionOn with | _ v =>
  change ∃ g : TangentSpace (projectiveManifold n) (projectiveProjection v) ≃ₗ[ℝ]
      (Line (projectiveProjection v) →ₗ[ℝ] Perp (projectiveProjection v)), _
  obtain ⟨j, hj⟩ := locus_cover (projectiveProjection v)
  let e := TB.fiberCoordinates.equiv (projectiveChart j) (ratioChart_mem j) (projectiveProjection v) hj
  let f := homRatioCoordinates v j ((projection_mem_locus j v).mp hj)
  refine ⟨e.trans f.symm, ?_⟩
  intro x hx i hi d
  have hf := homRatioCoordinates_compatible TB v j i hj hi d
  rcases (projection_fiber x v).mp hx with rfl | rfl
  · exact hf
  · have hrep : representativeVector (antipode v) hx = -spanGenerator v := Subtype.ext rfl
    rw [hrep]
    change ratioDifferential i (vector (antipode v)) (((e.trans f.symm) d) (-spanGenerator v)).val = _
    simp only [map_neg, Submodule.coe_neg]
    change -ratioDifferential i (-vector v) ((e.trans f.symm) d (spanGenerator v)).val =
      TB.fiberCoordinates.equiv (projectiveChart i) (ratioChart_mem i) (projectiveProjection v) hi d
    simpa only [map_neg] using
      (ratioDifferential_neg i (vector v) ((e.trans f.symm) d (spanGenerator v)).val).trans hf

theorem exists_graphIdentification (n : ℕ)
    (TB : TangentBundleStructure (projectiveManifold n)) :
    ∃ g : ∀ p : RP n, TangentSpace (projectiveManifold n) p ≃ₗ[ℝ] (Line p →ₗ[ℝ] Perp p),
      IsGraphIdentification TB g := by
  choose g hg using graphIdentification_at TB
  refine ⟨g, ?_⟩
  intro x i hi d
  have hd := ratios_hasDerivAt i (vector x)
    (g (projectiveProjection x) d (spanGenerator x)).val ((projection_mem_locus i x).mp hi)
  have he := hg (projectiveProjection x) x rfl i hi d
  change ratioDifferential i (vector x) ((g (projectiveProjection x) d) (spanGenerator x)).val = _ at he
  change HasDerivAt (fun t : ℝ => affineRatios i (vector x + t •
    ((g (projectiveProjection x) d) (spanGenerator x)).val)) _ 0
  rw [← he]
  exact hd

private def scalarLineEnd {n : ℕ} (p : RP n) : Euclidean 1 →ₗ[ℝ] (Line p →ₗ[ℝ] Line p) where
  toFun r := r 0 • LinearMap.id
  map_add' r s := add_smul _ _ _
  map_smul' r s := mul_smul _ _ _

private theorem scalarLineEnd_bijective {n : ℕ} (p : RP n) :
    Function.Bijective (scalarLineEnd p) := by
  induction p using Quotient.inductionOn with | _ x =>
  change Function.Bijective (scalarLineEnd (projectiveProjection x))
  let u := spanGenerator x
  have hne : u ≠ 0 := fun h => vector_ne_zero x (congrArg Subtype.val h)
  constructor
  · intro r s hrs
    have hm : r 0 • u = s 0 • u :=
      congrArg (fun f : Line (projectiveProjection x) →ₗ[ℝ] Line (projectiveProjection x) => f u) hrs
    have hr : r 0 = s 0 := (smul_left_injective ℝ hne) hm
    funext k
    have hk : k = 0 := Subsingleton.elim _ _
    simpa only [hk] using hr
  · intro f
    obtain ⟨c, hc⟩ := line_mem_smul x (f u)
    have hcu : c • u = f u := Subtype.ext hc
    refine ⟨fun _ => c, ?_⟩
    apply LinearMap.ext
    intro w
    obtain ⟨b, hb⟩ := line_mem_smul x w
    have hbu : b • u = w := Subtype.ext hb
    change c • w = f w
    rw [← hbu, smul_comm c b, hcu, map_smul]

/-- Split the target of Hom(λ, ℝⁿ⁺¹) into the line and its orthogonal complement.
The distinguished scalar summand acts as multiplication on λ itself. -/
def stabilizedFiber {n : ℕ} (p : RP n) :
    ((Line p →ₗ[ℝ] Perp p) × Euclidean 1) ≃ₗ[ℝ] (Fin (n + 1) → Dual p) := by
  let scalar := LinearEquiv.ofBijective (scalarLineEnd p) (scalarLineEnd_bijective p)
  let L := lineSubmodule p
  let f := L.prodEquivOfIsCompl Lᗮ L.isCompl_orthogonal
  let join : (((Line p →ₗ[ℝ] Line p) × (Line p →ₗ[ℝ] Perp p))) ≃ₗ[ℝ]
      (Line p →ₗ[ℝ] (Line p × Perp p)) := LinearMap.prodEquiv ℝ
  let coord : (Line p →ₗ[ℝ] Ambient n) ≃ₗ[ℝ] (Fin (n + 1) → Dual p) :=
    { toFun := fun g j => (EuclideanSpace.proj j).toLinearMap.comp g
      invFun := fun a =>
        { toFun := fun u => WithLp.toLp 2 (fun j => a j u)
          map_add' := fun u v => by ext j; exact (a j).map_add u v
          map_smul' := fun r u => by ext j; exact (a j).map_smul r u }
      left_inv := fun g => by ext u j; rfl
      right_inv := fun a => by funext j; ext u; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (LinearEquiv.prodComm ℝ _ _).trans
    ((scalar.prodCongr (LinearEquiv.refl ℝ _)).trans
      (join.trans ((LinearEquiv.arrowCongr (LinearEquiv.refl ℝ _) f).trans coord)))

theorem stabilizedFiber_apply {n : ℕ} (p : RP n)
    (f : Line p →ₗ[ℝ] Perp p) (r : Euclidean 1) (j : Fin (n + 1)) (u : Line p) :
    stabilizedFiber p (f, r) j u = (f u).val j + r 0 * u.val j := by
  change r 0 * u.val j + (f u).val j = _
  exact add_comm _ _

/-- In a ratio chart on the second projective factor, varying its representative
toward the padded first vector gives the indicated transverse derivative. -/
theorem orthogonalityRatio_hasDerivAt {a b : ℕ} (h : a ≤ b) (u : Ambient a) (v : Ambient b)
    (j : Fin (b + 1)) (hj : v j ≠ 0) (huv : ⟪pad h u, v⟫_ℝ = 0) :
    HasDerivAt (fun t : ℝ => ⟪pad h u, (WithLp.toLp 2
      (insertOne j (affineRatios j (v + t • pad h u))) : Ambient b)⟫_ℝ)
      (‖pad h u‖ ^ 2 / v j) 0 := by
  let w := pad h u
  have hfun : HasDerivAt (fun t : ℝ => t * ‖w‖ ^ 2 / (v j + t * w j))
      (‖w‖ ^ 2 / v j) 0 := by
    have d₁ := (hasDerivAt_id (0 : ℝ)).mul_const (‖w‖ ^ 2)
    have d₂ := ((hasDerivAt_id (0 : ℝ)).mul_const (w j)).const_add (v j)
    have hd := d₁.div d₂ (by simpa using hj)
    simp only [id_eq, zero_mul, add_zero, mul_zero, sub_zero] at hd
    convert hd using 1
    field_simp
  apply hfun.congr_of_eventuallyEq
  have hc : Continuous (fun t : ℝ => v j + t * w j) := by fun_prop
  filter_upwards [(isOpen_ne_fun hc continuous_const).mem_nhds
    (show v j + (0 : ℝ) * w j ≠ 0 by simpa using hj)] with t ht
  have hev : (WithLp.toLp 2 (insertOne j (affineRatios j (v + t • w))) : Ambient b) =
      ((v j + t * w j)⁻¹) • (v + t • w) := by
    ext k
    have ht' : (v + t • w) j ≠ 0 := ht
    change insertOne j (affineRatios j (v + t • w)) k =
      (v j + t * w j)⁻¹ * (v + t • w) k
    rw [insertOne_affineRatios j _ ht']
    exact div_eq_inv_mul _ _
  change ⟪w, (WithLp.toLp 2 (insertOne j (affineRatios j (v + t • w))) : Ambient b)⟫_ℝ = _
  rw [hev, real_inner_smul_right, inner_add_right, real_inner_smul_right, huv, zero_add,
    real_inner_self_eq_norm_sq, div_eq_inv_mul]

private def lineFrame {n : ℕ} (A : Tautological n) (i : Fin (n + 1)) (p : RP n) :
    Line p :=
  letI := A.line.topology
  (A.line.bundle.trivialization i).symm p (Pi.single 0 1)

private theorem lineFrame_val {n : ℕ} (A : Tautological n) (i : Fin (n + 1)) (p : RP n)
    (hp : p ∈ projectiveLocus i) :
    (lineFrame A i p).val = WithLp.toLp 2 (insertOne i (projectiveRatios i p)) := by
  letI := A.line.topology
  let e := A.line.bundle.trivialization i
  have hie : p ∈ e.baseSet := by rwa [A.line.bundle.trivialization_baseSet, A.domain]
  have h₁ : (lineFrame A i p).val i = 1 := by
    rw [← A.coordinate i p hp]
    change (e ⟨p, e.symm p (Pi.single 0 1)⟩).2 0 = 1
    rw [e.apply_mk_symm hie]
    simp
  ext j
  change (lineFrame A i p).val j = transitionScalar i j p
  rw [coordinate_change i j p hp, h₁, mul_one]

private theorem frameVector_smooth {n : ℕ} (i : Fin (n + 1)) (p : RP n)
    (hp : p ∈ projectiveLocus i) :
    VectorSmoothAt (projectiveManifold n).smoothStructure.val
      (fun q => (WithLp.toLp 2 (insertOne i (projectiveRatios i q)) : Ambient n)) p := by
  have h := SmoothManifolds.FrameData.VectorSmoothAt.pi (fun j => transitionScalar_smooth i j p hp)
  exact h.postcomp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).symm.contDiff

private theorem innerProductSection_coordinates {a b : ℕ} (h : a ≤ b)
    (A : Tautological a) (B : Tautological b)
    (P : SmoothManifold (a + b) .euclidean (RP a × RP b)) :
    letI := A.line.topology
    letI := A.dual.space.topology
    letI := B.line.topology
    letI := B.dual.space.topology
    ∀ (L : PullbackBundle A.dual.space.bundle P Prod.fst)
      (M : PullbackBundle B.dual.space.bundle P Prod.snd),
      letI := L.space.topology
      letI := M.space.topology
      ∀ (N : TensorBundle L.space.bundle M.space.bundle),
        letI := N.space.topology
        ∀ (i : Fin (a + 1)) (j : Fin (b + 1)) (q : RP a × RP b),
        q.1 ∈ projectiveLocus i → q.2 ∈ projectiveLocus j →
        ((N.space.bundle.trivialization (i,j)) (graph (innerProductSection h) q)).2 =
          (fun _ => ⟪pad h (WithLp.toLp 2 (insertOne i (projectiveRatios i q.1))),
            WithLp.toLp 2 (insertOne j (projectiveRatios j q.2))⟫_ℝ) := by
  intro L M N i j q hi hj
  letI := A.line.topology
  letI := A.dual.space.topology
  letI := B.line.topology
  letI := B.dual.space.topology
  letI := L.space.topology
  letI := M.space.topology
  letI := N.space.topology
  have hqN : q ∈ N.space.bundle.baseSet (i,j) := by
    rw [N.baseSet, Set.mem_inter_iff, L.baseSet, M.baseSet, Set.mem_preimage, Set.mem_preimage,
      A.dual.baseSet, B.dual.baseSet, A.domain, B.domain]
    exact ⟨hi, hj⟩
  funext k
  have hk : k = finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) := by
    apply Fin.ext
    have hk := k.isLt
    change k.val = 0
    omega
  subst k
  let f := N.space.bundle.fiberCoordinates (i, j) q hqN
  let u := lineFrame A i q.1
  let v := lineFrame B j q.2
  have heq (z : TensorLine q) :
      f z (finProdFinEquiv ((0 : Fin 1),(0 : Fin 1))) = evaluateTensor z u v := by
    induction z using TensorProduct.induction_on with
    | zero => simp [evaluateTensor]
    | tmul ℓ m =>
      change ((N.space.bundle.trivialization (i, j)) ⟨q, ℓ ⊗ₜ[ℝ] m⟩).2
        (finProdFinEquiv ((0 : Fin 1),(0 : Fin 1))) = _
      have hAi : q.1 ∈ A.line.bundle.baseSet i := (A.domain i).symm ▸ hi
      have hBj : q.2 ∈ B.line.bundle.baseSet j := (B.domain j).symm ▸ hj
      have hAi' : q.1 ∈ A.dual.space.bundle.baseSet i := (A.dual.baseSet i).symm ▸ hAi
      have hBj' : q.2 ∈ B.dual.space.bundle.baseSet j := (B.dual.baseSet j).symm ▸ hBj
      rw [N.coordinates (i,j) q hqN, L.coordinates i q hAi', M.coordinates j q hBj',
        A.dual.coordinates i q.1 hAi, B.dual.coordinates j q.2 hBj]
      change ℓ u * m v = TensorProduct.dualDistrib ℝ _ _ (ℓ ⊗ₜ[ℝ] m) (u ⊗ₜ[ℝ] v)
      rw [TensorProduct.dualDistrib_apply]
    | add s t hs ht =>
      simpa only [evaluateTensor, map_add, Pi.add_apply, LinearMap.add_apply] using congrArg₂ (· + ·) hs ht
  change f (innerProductSection h q) (finProdFinEquiv ((0 : Fin 1),(0 : Fin 1))) = _
  rw [heq, evaluate_innerProductSection, lineFrame_val A i q.1 hi, lineFrame_val B j q.2 hj]
/-- In the tensor of dual-line frames the inner-product section is the inner
product of the two normalized homogeneous coordinate representatives. -/
theorem innerProductSection_smooth {a b : ℕ} (h : a ≤ b)
    (A : Tautological a) (B : Tautological b)
    (C : ProductCoordinates a .euclidean b .euclidean .euclidean)
    (P : SmoothManifold (a + b) .euclidean (RP a × RP b))
    (hP : P.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (productAtlas C (projectiveManifold a).smoothStructure.val (projectiveManifold b).smoothStructure.val)) :
    letI := A.line.topology
    letI := A.dual.space.topology
    letI := B.line.topology
    letI := B.dual.space.topology
    ∀ (L : PullbackBundle A.dual.space.bundle P Prod.fst)
      (M : PullbackBundle B.dual.space.bundle P Prod.snd),
      letI := L.space.topology
      letI := M.space.topology
      ∀ (N : TensorBundle L.space.bundle M.space.bundle),
        letI := N.space.topology
        IsSmoothMap P N.space.bundle.totalManifold (graph (innerProductSection h)) := by
  intro L M N
  letI := A.line.topology
  letI := A.dual.space.topology
  letI := B.line.topology
  letI := B.dual.space.topology
  letI := L.space.topology
  letI := M.space.topology
  letI := N.space.topology
  have hproj := product_projections_smooth (projectiveManifold a) (projectiveManifold b) C P hP
  apply smooth_section_of_coordinates N.space.bundle
  intro p
  obtain ⟨i, hi⟩ := locus_cover p.1
  obtain ⟨j, hj⟩ := locus_cover p.2
  have hdom (i : Fin (a + 1)) (j : Fin (b + 1)) (p : RP a × RP b) :
      p ∈ N.space.bundle.baseSet (i, j) ↔ p.1 ∈ projectiveLocus i ∧ p.2 ∈ projectiveLocus j := by
    rw [N.baseSet, Set.mem_inter_iff, L.baseSet, M.baseSet, Set.mem_preimage, Set.mem_preimage,
      A.dual.baseSet, B.dual.baseSet, A.domain, B.domain]
  refine ⟨(i, j), (hdom i j p).mpr ⟨hi, hj⟩, ?_⟩
  have ha := (frameVector_smooth i p.1 hi).comp
    (projectiveManifold a).smoothStructure.property.1.1 (hproj.1 p)
  have hb := (frameVector_smooth j p.2 hj).comp
    (projectiveManifold b).smoothStructure.property.1.1 (hproj.2 p)
  have hinner := ((ha.postcomp (h := (pad h : Ambient a → Ambient b))
    (pad h).toContinuousLinearMap.contDiff).prod hb).postcomp
    (h := fun x : Ambient b × Ambient b => ⟪x.1, x.2⟫_ℝ) contDiff_inner
  have hv := hinner.postcomp
    (h := fun x : ℝ => fun _ : Fin (1 * 1) => x) (contDiff_pi.mpr (fun _ => contDiff_id))
  apply hv.congr
  have hnear : ∀ᶠ q : RP a × RP b in 𝓝 p, q.1 ∈ projectiveLocus i ∧ q.2 ∈ projectiveLocus j :=
    ((isOpen_locus i).prod (isOpen_locus j)).mem_nhds ⟨hi, hj⟩
  filter_upwards [hnear] with q hq
  exact (innerProductSection_coordinates h A B P L M N i j q hq.1 hq.2).symm


/-- A smooth section is transverse when its fiber component has onto derivative
in a bundle chart about each zero. -/
private theorem transverse_of_coordinate_submersion {n r : ℕ} {a : SmoothManifolds.ModelKind}
    {M : Type} [TopologicalSpace M] {S : SmoothManifold n a M} {ι : Type} {E : M → Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (s : ∀ p, E p)
    (hs : IsSmoothMap S B.totalManifold (graph s))
    (hsub : ∀ p : zeros s, ∃ (i : ι) (_hi : p.val ∈ B.baseSet i)
      (c : ModelChart n a M) (_hc : c ∈ S.smoothStructure.val) (_hp : p.val ∈ c.source)
      (F : Euclidean n → Euclidean r), ContDiff ℝ (⊤ : ℕ∞) F ∧
      (fun q : M => F (c q).val) =ᶠ[𝓝 p.val] (fun q => ((B.trivialization i) (graph s q)).2) ∧
      Function.Surjective (fderiv ℝ F (c p.val).val)) :
    IsTransverse B s := by
  intro p h K L hK hL
  obtain ⟨i, hi, c, hc, hp, F, hF, heq, hsurj⟩ := hsub p
  obtain ⟨T⟩ := SmoothManifolds.TangentBundle.exists_bundle S
  obtain ⟨U⟩ := SmoothManifolds.TangentBundle.exists_bundle B.totalManifold
  let e := B.trivialization i
  let C := B.coordinates.linearEquiv
  let d := bundleChart B.coordinates e c
  have hd := B.chart_mem i c hc
  have hei : p.val ∈ e.baseSet := (B.trivialization_baseSet i).symm ▸ hi
  have hpK : graph s p.val ∈ d.source :=
    (SmoothManifolds.BundleData.mem_bundleChart_source _ _ _ _).mpr ⟨hei, hp⟩
  have hpL : graph (fun q => (0 : E q)) p.val ∈ d.source := h ▸ hpK
  let A := T.fiberCoordinates.equiv c hc p.val hp
  let J := U.fiberCoordinates.equiv d hd (graph s p.val) hpK
  let J₀ := U.fiberCoordinates.equiv d hd (graph (fun q => (0 : E q)) p.val) hpL
  let K₀ := (tangentTransport B.totalManifold h.symm).toLinearMap.comp L
  have htrans (v) : J (tangentTransport B.totalManifold h.symm v) = J₀ v := by
    have aux {x y : TotalSpace (Euclidean r) E} (hxy : x = y) (hx : x ∈ d.source)
        (hy : y ∈ d.source) (v : TangentSpace B.totalManifold x) :
        U.fiberCoordinates.equiv d hd y hy (tangentTransport B.totalManifold hxy v) =
          U.fiberCoordinates.equiv d hd x hx v := by
      subst y
      rfl
    exact aux h.symm hpL hpK v
  have hnear := e.open_baseSet.mem_nhds hei
  have heK : (fun q : M => C ((c q).val, F (c q).val)) =ᶠ[𝓝 p.val]
      (fun q => (d (graph s q)).val) := by
    filter_upwards [heq, hnear] with q hq hqe
    rw [SmoothManifolds.BundleData.bundleChart_val _ _ _ _ hqe, hq]
  have heL : (fun q : M => C ((c q).val, 0)) =ᶠ[𝓝 p.val]
      (fun q => (d (graph (fun q => (0 : E q)) q)).val) := by
    filter_upwards [hnear] with q hqe
    rw [SmoothManifolds.BundleData.bundleChart_val _ _ _ _ hqe]
    have hqb : q ∈ B.baseSet i := B.trivialization_baseSet i ▸ hqe
    have hz := (B.fiberCoordinates i q hqb).map_zero
    exact congrArg (fun t => C ((c q).val, t)) hz.symm
  have hjK := SmoothManifolds.differential_jacobian S B.totalManifold (graph s) hs p.val K hK
    c d hc hd hp hpK A J (T.fiberCoordinates.isCoordinates c hc p.val hp)
    (U.fiberCoordinates.isCoordinates d hd (graph s p.val) hpK) univ
    (fun z => C (z, F z)) isOpen_univ (mem_univ _)
    (C.contDiff.comp (contDiff_id.prodMk hF)).contDiffOn heK
  have hjL := SmoothManifolds.differential_jacobian S B.totalManifold
    (graph (fun q => (0 : E q))) B.zero_smooth p.val L hL
    c d hc hd hp hpL A J₀ (T.fiberCoordinates.isCoordinates c hc p.val hp)
    (U.fiberCoordinates.isCoordinates d hd _ hpL) univ
    (fun z => C (z, 0)) isOpen_univ (mem_univ _)
    (C.contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffOn heL
  let D := fderiv ℝ F (c p.val).val
  let eq := J.trans C.toLinearEquiv.symm
  have hKD (v) : eq (K v) = (A v, D (A v)) := by
    have hder := C.toContinuousLinearMap.hasFDerivAt.comp (c p.val).val
      ((hasFDerivAt_id (c p.val).val).prodMk
        ((hF.differentiable (by simp) _).hasFDerivAt))
    have hD : fderiv ℝ (fun z => C (z, F z)) (c p.val).val = _ := hder.fderiv
    change C.symm (J (K v)) = _
    rw [hjK v, hD]
    exact C.symm_apply_apply _
  have hLD (v) : eq (K₀ v) = (A v, 0) := by
    have hder := C.toContinuousLinearMap.hasFDerivAt.comp (c p.val).val
      ((hasFDerivAt_id (c p.val).val).prodMk (hasFDerivAt_const (0 : Euclidean r) (c p.val).val))
    have hD : fderiv ℝ (fun z => C (z, 0)) (c p.val).val = _ := hder.fderiv
    change C.symm (J (tangentTransport B.totalManifold h.symm (L v))) = _
    rw [htrans, hjL v, hD]
    exact C.symm_apply_apply _
  apply top_unique
  intro y _
  obtain ⟨z, hz⟩ := hsurj (eq y).2
  refine Submodule.mem_sup.mpr
    ⟨K (A.symm z), ⟨_, rfl⟩, K₀ (A.symm ((eq y).1 - z)), ⟨_, rfl⟩, ?_⟩
  apply eq.injective
  rw [map_add, hKD, hLD, A.apply_symm_apply, A.apply_symm_apply]
  exact Prod.ext (by change z + ((eq y).1 - z) = _; abel) (by simpa using hz)

theorem innerProductSection_transverse {a b : ℕ} (h : a ≤ b)
    (A : Tautological a) (B : Tautological b)
    (C : ProductCoordinates a .euclidean b .euclidean .euclidean)
    (P : SmoothManifold (a + b) .euclidean (RP a × RP b))
    (hP : P.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (productAtlas C (projectiveManifold a).smoothStructure.val (projectiveManifold b).smoothStructure.val)) :
    letI := A.line.topology
    letI := A.dual.space.topology
    letI := B.line.topology
    letI := B.dual.space.topology
    ∀ (L : PullbackBundle A.dual.space.bundle P Prod.fst)
      (M : PullbackBundle B.dual.space.bundle P Prod.snd),
      letI := L.space.topology
      letI := M.space.topology
      ∀ (N : TensorBundle L.space.bundle M.space.bundle),
        letI := N.space.topology
        IsTransverse N.space.bundle (innerProductSection h) := by
  intro L M N
  letI := A.line.topology
  letI := A.dual.space.topology
  letI := B.line.topology
  letI := B.dual.space.topology
  letI := L.space.topology
  letI := M.space.topology
  letI := N.space.topology
  apply transverse_of_coordinate_submersion N.space.bundle _
    (innerProductSection_smooth h A B C P hP L M N)
  intro p
  obtain ⟨i, hi⟩ := locus_cover p.val.1
  obtain ⟨j, hj⟩ := locus_cover p.val.2
  have hqN : p.val ∈ N.space.bundle.baseSet (i,j) := by
    rw [N.baseSet, Set.mem_inter_iff, L.baseSet, M.baseSet, Set.mem_preimage, Set.mem_preimage,
      A.dual.baseSet, B.dual.baseSet, A.domain, B.domain]
    exact ⟨hi, hj⟩
  let c := productChart C (projectiveChart i) (projectiveChart j)
  have hcm := product_chart_mem (projectiveManifold a) (projectiveManifold b) C P hP
    (projectiveChart i) (projectiveChart j) (ratioChart_mem i) (ratioChart_mem j)
  have hcp : p.val ∈ c.source := by
    change p.val ∈ (productChart C (projectiveChart i) (projectiveChart j)).source
    rw [SmoothManifolds.productChart_source]
    exact ⟨hi, hj⟩
  let ψ {n : ℕ} (k : Fin (n + 1)) (u : Euclidean n) : Ambient n := WithLp.toLp 2 (insertOne k u)
  have hψ {n : ℕ} (k : Fin (n + 1)) : ContDiff ℝ (⊤ : ℕ∞) (ψ k) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).symm.contDiff.comp (contDiff_insertOne k)
  let F₀ (z : Euclidean (a+b)) : ℝ :=
    ⟪pad h (ψ i (C.linearEquiv.symm z).1), ψ j (C.linearEquiv.symm z).2⟫_ℝ
  have hF₀ : ContDiff ℝ (⊤ : ℕ∞) F₀ :=
    contDiff_inner.comp
      (((pad h).toContinuousLinearMap.contDiff.comp ((hψ i).comp C.linearEquiv.symm.contDiff.fst)).prodMk
        ((hψ j).comp C.linearEquiv.symm.contDiff.snd))
  let F (z : Euclidean (a+b)) : Euclidean (1 * 1) := fun _ => F₀ z
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_pi.mpr fun _ => hF₀
  have hchart (q : RP a × RP b) :
      (c q).val = C.linearEquiv (projectiveRatios i q.1, projectiveRatios j q.2) :=
    SmoothManifolds.productChart_val C _ _ q
  refine ⟨(i,j), hqN, c, hcm, hcp, F, hF, ?_, ?_⟩
  · have hnear : ∀ᶠ q : RP a × RP b in 𝓝 p.val, q.1 ∈ projectiveLocus i ∧ q.2 ∈ projectiveLocus j :=
      ((isOpen_locus i).prod (isOpen_locus j)).mem_nhds ⟨hi, hj⟩
    filter_upwards [hnear] with q hq
    rw [hchart]
    simpa only [F, F₀, C.linearEquiv.symm_apply_apply] using
      (innerProductSection_coordinates h A B P L M N i j q hq.1 hq.2).symm
  · let u := ψ i (projectiveRatios i p.val.1)
    let v := ψ j (projectiveRatios j p.val.2)
    let w := pad h u
    have hui : u i = 1 := by simp [u, ψ, insertOne]
    have hvj : v j = 1 := by simp [v, ψ, insertOne]
    have hz : ⟪w, v⟫_ℝ = 0 := by
      have hp : p.val ∈ orthogonalPairs h := by
        rw [← zeros_innerProductSection h]
        exact p.property
      have hpair := hp (lineFrame A i p.val.1) (lineFrame B j p.val.2)
      rw [lineFrame_val A i p.val.1 hi, lineFrame_val B j p.val.2 hj] at hpair
      exact hpair
    have hv : affineRatios j v = projectiveRatios j p.val.2 := by
      funext k
      change insertOne j (projectiveRatios j p.val.2) (j.succAbove k) / v j = _
      simp [hvj, insertOne]
    let g (t : ℝ) := C.linearEquiv (projectiveRatios i p.val.1, affineRatios j (v + t • w))
    have hg : g 0 = (c p.val).val := by
      rw [hchart]
      simp [g, hv]
    let d := C.linearEquiv (0, ratioDifferential j v w)
    have hgd : HasDerivAt g d 0 := C.linearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_const (0 : ℝ) (projectiveRatios i p.val.1)).prodMk
        (ratios_hasDerivAt j v w (by simp [hvj])))
    have hd := ((hF₀.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt_of_eq 0 hgd hg.symm
    have hslope := orthogonalityRatio_hasDerivAt h u v j (by simp [hvj]) hz
    have hdeq : (fderiv ℝ F₀ (c p.val).val) d = ‖w‖ ^ 2 := by
      have hsame : HasDerivAt (F₀ ∘ g) (‖w‖ ^ 2) 0 := by
        simpa only [Function.comp_def, F₀, g, C.linearEquiv.symm_apply_apply, hvj, div_one] using hslope
      exact hd.unique hsame
    have hDn : (fderiv ℝ F (c p.val).val) d 0 = ‖w‖ ^ 2 := by
      let l : ℝ →L[ℝ] Euclidean (1*1) := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ ℝ)
      have hD : fderiv ℝ F (c p.val).val = l.comp (fderiv ℝ F₀ (c p.val).val) :=
        (l.hasFDerivAt.comp _ ((hF₀.differentiable (by simp) _).hasFDerivAt)).fderiv
      rw [hD]
      exact hdeq
    have hw : ‖w‖ ^ 2 ≠ 0 := by
      apply pow_ne_zero
      apply norm_ne_zero_iff.mpr
      intro hzero
      have hu0 : u = 0 := (pad h).injective (hzero.trans ((pad h).map_zero).symm)
      exact (one_ne_zero : (1 : ℝ) ≠ 0) (hui.symm.trans (congrArg (fun f : Ambient a => f i) hu0))
    intro y
    refine ⟨(y 0 / ‖w‖ ^ 2) • d, ?_⟩
    funext k
    have hk : k.val = 0 := by have := k.isLt; omega
    have hk' : k = (⟨0, by decide⟩ : Fin (1*1)) := Fin.ext hk
    subst k
    rw [map_smul]
    change y 0 / ‖w‖ ^ 2 * (fderiv ℝ F (c p.val).val) d 0 = y 0
    rw [hDn, div_mul_cancel₀ _ hw]

open JointGeometry.Smooth (IsClosedManifold IsSmoothEmbedding)
open JointGeometry.ZeroLocus.Specs (NormalIdentification)

/-- The orthogonal-pair locus carries the inherited compact smooth hypersurface
structure and the smooth normal identification with the tensor of dual lines. -/
theorem orthogonalHypersurfaceGeometry {a b : ℕ} (h : a ≤ b)
    (A : Tautological a) (B : Tautological b) :
    letI := A.line.topology
    letI := A.dual.space.topology
    letI := B.line.topology
    letI := B.dual.space.topology
    ∃ (C : ProductCoordinates a .euclidean b .euclidean .euclidean)
      (P : SmoothManifold (a + b) .euclidean (RP a × RP b))
      (hP : IsClosedManifold P)
      (L : PullbackBundle A.dual.space.bundle P Prod.fst)
      (M : PullbackBundle B.dual.space.bundle P Prod.snd),
      letI := L.space.topology
      letI := M.space.topology
      ∃ N : TensorBundle L.space.bundle M.space.bundle,
        letI := N.space.topology
        P.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
          (productAtlas C (projectiveManifold a).smoothStructure.val
            (projectiveManifold b).smoothStructure.val) ∧
        IsSmoothMap P N.space.bundle.totalManifold (graph (innerProductSection h)) ∧
        IsTransverse N.space.bundle (innerProductSection h) ∧
        ∃ (T : SmoothManifold (a + b - 1) .euclidean (zeros (innerProductSection h)))
          (hT : IsClosedManifold T), IsSmoothEmbedding T P Subtype.val ∧
          NormalIdentification N.space.bundle (innerProductSection h) T := by
  letI := A.line.topology
  letI := A.dual.space.topology
  letI := B.line.topology
  letI := B.dual.space.topology
  obtain ⟨C⟩ := SmoothManifolds.exists_euclidean_productCoordinates a b
  obtain ⟨P, _, hP⟩ := SmoothManifolds.exists_product_smoothManifold
    (projectiveManifold a) (projectiveManifold b) C
  haveI : CompactSpace (RP a) := (projective_closed a).1
  haveI : CompactSpace (RP b) := (projective_closed b).1
  have hPcl : IsClosedManifold P := ⟨inferInstance, SmoothManifolds.intrinsicBoundary_euclidean P⟩
  have hproj := product_projections_smooth (projectiveManifold a) (projectiveManifold b) C P hP
  obtain ⟨L⟩ := exists_pullback A.dual.space.bundle P Prod.fst hproj.1
  obtain ⟨M⟩ := exists_pullback B.dual.space.bundle P Prod.snd hproj.2
  letI := L.space.topology
  letI := M.space.topology
  obtain ⟨N⟩ := exists_tensor L.space.bundle M.space.bundle
  letI := N.space.topology
  have hs := innerProductSection_smooth h A B C P hP L M N
  have ht := innerProductSection_transverse h A B C P hP L M N
  obtain ⟨T, hTc, hTe, hTN⟩ :=
    (JointGeometry.ZeroLocus_NormalGeometry.transverseZeroManifold P N.space.bundle
      (innerProductSection h) hPcl hs ht).2
  exact ⟨C, P, hPcl, L, M, N, hP, hs, ht, T, hTc, hTe, hTN⟩

private theorem exists_trivialLine (n : ℕ) :
    ∃ U : BundleSpace (projectiveManifold n) 1 Unit (fun _ => Euclidean 1),
      letI := U.topology
      U.bundle.baseSet () = univ ∧
      ∀ p u, ((U.bundle.trivialization ()) ⟨p, u⟩).2 = u := by
  let C : CoordinatePresentation (projectiveManifold n) 1 Unit (fun _ => Euclidean 1) :=
    { domain := fun _ => univ
      isOpen_domain := fun _ => isOpen_univ
      covers := fun p => ⟨(), mem_univ p⟩
      coord := fun _ _ _ => LinearEquiv.refl ℝ _
      transition := fun _ _ _ => ContinuousLinearMap.id ℝ _
      transition_eq := fun _ _ _ _ _ _ => rfl
      smooth := fun _ _ p _ _ => SmoothManifolds.FrameData.VectorSmoothAt.const _ _ p }
  obtain ⟨U, hU, hcoord⟩ := C.exists_bundle
  exact ⟨U, hU (), fun p u => hcoord () p (mem_univ p) u⟩

private def repeatedCoordinates {n : ℕ} {p : RP n} (e : Dual p ≃ₗ[ℝ] Euclidean 1) :
    (Fin (n + 1) → Dual p) ≃ₗ[ℝ] Euclidean (n + 1) where
  toFun v j := e (v j) 0
  invFun v j := e.symm (fun _ => v j)
  left_inv v := by
    funext j
    apply e.injective
    rw [LinearEquiv.apply_symm_apply]
    funext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    rfl
  right_inv v := by funext j; exact congrFun (e.apply_symm_apply _) 0
  map_add' v w := by funext j; exact congrFun (e.map_add (v j) (w j)) 0
  map_smul' r v := by funext j; exact congrFun (e.map_smul r (v j)) 0

private theorem exists_repeatedDual {n : ℕ} (A : Tautological n) :
    letI := A.line.topology
    letI := A.dual.space.topology
    ∃ W : BundleSpace (projectiveManifold n) (n + 1) (Fin (n + 1)) (fun p => Fin (n + 1) → Dual p),
      letI := W.topology
      (∀ i, W.bundle.baseSet i = projectiveLocus i) ∧
      ∀ (i) (p : RP n), p ∈ projectiveLocus i →
        ∀ (w : Fin (n + 1) → Dual p) (j : Fin (n + 1)),
          ((W.bundle.trivialization i) ⟨p, w⟩).2 j =
            ((A.dual.space.bundle.trivialization i) ⟨p, w j⟩).2 0 := by
  letI := A.line.topology
  letI := A.dual.space.topology
  let D := bundlePresentation A.dual.space.bundle
  let scalar (i j : Fin (n + 1)) (p : RP n) := D.transition i j p (fun _ => 1) 0
  let C : CoordinatePresentation (projectiveManifold n) (n + 1) (Fin (n + 1))
      (fun p => Fin (n + 1) → Dual p) :=
    { domain := D.domain
      isOpen_domain := D.isOpen_domain
      covers := D.covers
      coord := fun i p hi => repeatedCoordinates (D.coord i p hi)
      transition := fun i j p => scalar i j p • ContinuousLinearMap.id ℝ _
      transition_eq := by
        intro i j p hi hj v
        funext k
        change scalar i j p * v k = D.coord j p hj
          ((D.coord i p hi).symm (fun _ => v k)) 0
        rw [← D.transition_eq i j p hi hj]
        have hv : (fun _ : Fin 1 => v k) = v k • (fun _ : Fin 1 => (1 : ℝ)) := by
          funext x
          simp
        rw [hv, map_smul]
        exact mul_comm _ _
      smooth := by
        intro i j p hi hj
        have h := (D.smooth i j p hi hj).clm_apply
          (SmoothManifolds.FrameData.VectorSmoothAt.const _ (fun _ : Fin 1 => (1 : ℝ)) p)
        have ht := h.postcomp (contDiff_apply ℝ (fun _ : Fin 1 => ℝ) 0)
        exact ht.postcomp (contDiff_id.smul contDiff_const) }
  obtain ⟨W, hW, hcoord⟩ := C.exists_bundle
  refine ⟨W, fun i => (hW i).trans ((A.dual.baseSet i).trans (A.domain i)), ?_⟩
  intro i p hp w j
  have hp' : p ∈ C.domain i := by
    change p ∈ A.dual.space.bundle.baseSet i
    rwa [A.dual.baseSet, A.domain]
  rw [hcoord i p hp' w]
  rfl

private theorem graphCoordinate_normalized {n : ℕ} (A : Tautological n)
    (TB : TangentBundleStructure (projectiveManifold n))
    (g : ∀ p : RP n, TangentSpace (projectiveManifold n) p ≃ₗ[ℝ] (Line p →ₗ[ℝ] Perp p))
    (hg : IsGraphIdentification TB g) (i : Fin (n + 1)) (p : RP n)
    (hi : p ∈ (projectiveChart i).source) (d : TangentSpace (projectiveManifold n) p) (j : Fin n) :
    let u := lineFrame A i p
    let v := (g p d u).val
    TB.fiberCoordinates.equiv (projectiveChart i) (ratioChart_mem i) p hi d j =
      v (i.succAbove j) - u.val (i.succAbove j) * v i := by
  induction p using Quotient.inductionOn with | _ x =>
  change projectiveProjection x ∈ (projectiveChart i).source at hi
  let p := projectiveProjection x
  let u := lineFrame A i p
  let e := TB.fiberCoordinates.equiv (projectiveChart i) (ratioChart_mem i) p hi
  let v := (g p d (spanGenerator x)).val
  have hxi := (projection_mem_locus i x).mp hi
  have hu : u = (x.val i)⁻¹ • spanGenerator x := by
    apply (coordinateMap_bijective i p hi).injective
    funext k
    change (lineFrame A i p).val i = (x.val i)⁻¹ * x.val i
    rw [lineFrame_val A i p hi]
    change insertOne i (projectiveRatios i p) i = _
    simp [insertOne, hxi]
  have hder : e d = ratioDifferential i (vector x) v :=
    (hg x i hi d).unique (ratios_hasDerivAt i (vector x) v hxi)
  change e d j = (g p d u).val (i.succAbove j) - u.val (i.succAbove j) * (g p d u).val i
  rw [hder, hu, map_smul]
  change (v (i.succAbove j) * x.val i - x.val (i.succAbove j) * v i) / (x.val i)^2 =
    (x.val i)⁻¹ * v (i.succAbove j) -
      ((x.val i)⁻¹ * x.val (i.succAbove j)) * ((x.val i)⁻¹ * v i)
  field_simp
  <;> ring

private def stabilizedTangentFiber {n : ℕ} (g : ∀ p : RP n,
    TangentSpace (projectiveManifold n) p ≃ₗ[ℝ] (Line p →ₗ[ℝ] Perp p)) (p : RP n) :
    (TangentSpace (projectiveManifold n) p × Euclidean 1) ≃ₗ[ℝ] (Fin (n + 1) → Dual p) :=
  ((g p).prodCongr (LinearEquiv.refl ℝ _)).trans (stabilizedFiber p)

/-- In the normalized projective frame the inverse stable chart takes the
ratio differential and the component parallel to the homogeneous vector. -/
private theorem stabilizedTangent_inverse_chart {n : ℕ} (A : Tautological n)
    (TB : TangentBundleStructure (projectiveManifold n))
    (g : ∀ p : RP n, TangentSpace (projectiveManifold n) p ≃ₗ[ℝ] (Line p →ₗ[ℝ] Perp p))
    (hg : IsGraphIdentification TB g) (i : Fin (n + 1)) (p : RP n)
    (hi : p ∈ (projectiveChart i).source) (w : Fin (n + 1) → Dual p) :
    let u := lineFrame A i p
    let z : Ambient n := WithLp.toLp 2 (fun j => w j u)
    let E := TB.fiberCoordinates.equiv (projectiveChart i) (ratioChart_mem i) p hi
    let x := (stabilizedTangentFiber g p).symm w
    (E x.1, x.2) =
      (fun j => z (i.succAbove j) - u.val (i.succAbove j) * z i,
        fun _ => ⟪u.val, z⟫_ℝ / ‖u.val‖ ^ 2) := by
  intro u z E x
  let v := (g p x.1 u).val
  have he (j : Fin (n+1)) : z j = v j + x.2 0 * u.val j := by
    have ht := congrArg (fun y : Fin (n + 1) → Dual p => y j u)
      ((stabilizedTangentFiber g p).apply_symm_apply w)
    exact ht.symm.trans (stabilizedFiber_apply p (g p x.1) x.2 j u)
  have hzi : z = v + x.2 0 • u.val := by ext k; exact he k
  have hui : u.val i = 1 := by
    change (lineFrame A i p).val i = _
    rw [lineFrame_val A i p hi]
    simp [insertOne]
  have hu0 : ‖u.val‖ ^ 2 ≠ 0 := pow_ne_zero _
    (norm_ne_zero_iff.mpr (fun hz => (one_ne_zero : (1 : ℝ) ≠ 0)
      (hui.symm.trans (congrArg (fun a : Ambient n => a i) hz))))
  have hv : ⟪u.val, v⟫_ℝ = 0 := (Submodule.mem_orthogonal (lineSubmodule p) v).mp
    (g p x.1 u).property u.val u.property
  apply Prod.ext
  · funext j
    change E x.1 j = z (i.succAbove j) - u.val (i.succAbove j) * z i
    rw [graphCoordinate_normalized A TB g hg i p hi x.1 j, he (i.succAbove j), he i, hui]
    ring
  · funext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    change x.2 0 = ⟪u.val, z⟫_ℝ / ‖u.val‖ ^ 2
    rw [hzi, inner_add_right, hv, zero_add, real_inner_smul_right, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ hu0]

set_option maxHeartbeats 1000000 in
theorem tangent : Specs.tangentType := by
  intro n A
  obtain ⟨TB⟩ := SmoothManifolds.TangentBundle.exists_bundle (projectiveManifold n)
  obtain ⟨R⟩ := exists_tangentRealization (projectiveManifold n) TB
  obtain ⟨g, hg⟩ := exists_graphIdentification n TB
  obtain ⟨U, hu, hucoord⟩ := exists_trivialLine n
  letI := U.topology
  letI := R.space.topology
  obtain ⟨S⟩ := exists_directSum R.space.bundle U.bundle
  letI := A.line.topology
  letI := A.dual.space.topology
  obtain ⟨W, hW, hWcoord⟩ := exists_repeatedDual A
  letI := W.topology
  letI := S.space.topology
  let E := stabilizedTangentFiber g
  have hsinv : IsSmoothMap W.bundle.totalManifold S.space.bundle.totalManifold
      (fun q => ⟨q.proj, (E q.proj).symm q.snd⟩) := by
    intro q
    obtain ⟨i, hi⟩ := locus_cover q.proj
    let j : SmoothManifolds.BundleOperationsData.TangentIndex (projectiveManifold n) :=
      ⟨projectiveChart i, ratioChart_mem i⟩
    have hsdom (p : RP n) (hp : p ∈ projectiveLocus i) : p ∈ S.space.bundle.baseSet (j,()) := by
      rw [S.baseSet, R.baseSet, hu]
      exact ⟨hp, mem_univ _⟩
    have hbase := W.bundle.projection_smooth q
    have ha := (frameVector_smooth i q.proj hi).comp
      (projectiveManifold n).smoothStructure.property.1.1 hbase
    have hz₀ := SmoothManifolds.Frames.trivializationCoordinates_smoothAt W.bundle i q
      ((hW i).symm ▸ hi)
    have hz := hz₀.postcomp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n+1) => ℝ)).symm.contDiff
    let V : Set (Ambient n × Ambient n) := {y | ‖y.1‖ ^ 2 ≠ 0}
    have hVo : IsOpen V := isOpen_ne_fun (continuous_fst.norm.pow _) continuous_const
    have hvq : (WithLp.toLp 2 (insertOne i (projectiveRatios i q.proj)),
        WithLp.toLp 2 ((W.bundle.trivialization i) q).2) ∈ V := by
      apply pow_ne_zero
      apply norm_ne_zero_iff.mpr
      intro hzero
      have hzi := congrArg (fun v : Ambient n => v i) hzero
      change insertOne i (projectiveRatios i q.proj) i = 0 at hzi
      simpa [insertOne] using hzi
    let G (y : Ambient n × Ambient n) : Euclidean (n+1) :=
      sumCoordinates n 1
        (fun k => y.2 (i.succAbove k) - y.1 (i.succAbove k) * y.2 i,
          fun _ => ⟪y.1, y.2⟫_ℝ / ‖y.1‖ ^ 2)
    have hG : ContDiffOn ℝ (⊤ : ℕ∞) G V := by
      have hproj (k : Fin (n+1)) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Ambient n => x k) :=
        (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
      have h₁ : ContDiff ℝ (⊤ : ℕ∞) (fun (y : Ambient n × Ambient n) (k : Fin n) =>
          y.2 (i.succAbove k) - y.1 (i.succAbove k) * y.2 i) := by
        apply contDiff_pi.mpr
        intro k
        exact ((hproj (i.succAbove k)).comp contDiff_snd).sub
          (((hproj (i.succAbove k)).comp contDiff_fst).mul
            ((hproj i).comp contDiff_snd))
      have hn : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Ambient n × Ambient n => ⟪y.1, y.2⟫_ℝ) V :=
        contDiff_inner.contDiffOn
      have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fun y : Ambient n × Ambient n => ‖y.1‖ ^ 2) V :=
        ((contDiff_norm_sq ℝ : ContDiff ℝ (⊤ : ℕ∞) (fun x : Ambient n => ‖x‖ ^ 2)).comp
          (contDiff_fst : ContDiff ℝ (⊤ : ℕ∞) (Prod.fst : Ambient n × Ambient n → Ambient n))).contDiffOn
      have h₂ : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun (y : Ambient n × Ambient n) (_ : Fin 1) => ⟪y.1, y.2⟫_ℝ / ‖y.1‖ ^ 2) V :=
        contDiffOn_pi.mpr (fun _ => hn.div hd (fun _ hy => hy))
      exact (sumCoordinates n 1).toContinuousLinearEquiv.contDiff.contDiffOn.comp
        (h₁.contDiffOn.prodMk h₂) (fun _ _ => mem_univ _)
    have hvec := (ha.prod hz).postcompOn hVo hvq hG
    apply SmoothManifolds.Frames.smoothAt_from_trivialization S.space.bundle
      W.bundle.totalManifold.smoothStructure.property.1 (j,()) (hsdom q.proj hi)
      hbase hvec (fun _ => rfl)
    filter_upwards [hbase.1.preimage_mem_nhds ((isOpen_locus i).mem_nhds hi)] with y hy
    let p := y.proj
    let x := (E p).symm y.snd
    let w := lineFrame A i p
    let Q := TB.fiberCoordinates.equiv (projectiveChart i) (ratioChart_mem i) p hy
    have hw : w.val = WithLp.toLp 2 (insertOne i (projectiveRatios i p)) := lineFrame_val A i p hy
    have hcoord :
        ((W.bundle.trivialization i) y).2 = fun k => y.snd k w := by
      funext k
      change ((W.bundle.trivialization i) ⟨p, y.snd⟩).2 k = _
      rw [hWcoord i p hy]
      exact A.dual.coordinates i p ((A.domain i).symm ▸ hy) (y.snd k) 0
    have hsum : ((S.space.bundle.trivialization (j,())) ⟨p,x⟩).2 =
        sumCoordinates n 1 (Q x.1, x.2) := by
      funext k
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · rw [S.coordinates_left (j,()) p (hsdom p hy), sumCoordinates_left,
          R.coordinates j p hy]
      · rw [S.coordinates_right (j,()) p (hsdom p hy), sumCoordinates_right, hucoord]
    change ((S.space.bundle.trivialization (j,())) ⟨p,x⟩).2 =
      G (WithLp.toLp 2 (insertOne i (projectiveRatios i p)),
        WithLp.toLp 2 ((W.bundle.trivialization i) y).2)
    rw [hsum, hcoord, ← hw]
    exact congrArg (sumCoordinates n 1) (stabilizedTangent_inverse_chart A TB g hg i p hy y.snd)
  have hs : IsSmoothMap S.space.bundle.totalManifold W.bundle.totalManifold
      (fun q => ⟨q.proj, E q.proj q.snd⟩) :=
    SmoothManifolds.MetricSplittings.inverse_smooth W.bundle S.space.bundle
      (fun p => (E p).symm) hsinv
  exact ⟨TB, R, g, hg, U, S, W, E, hu, hucoord, hW, hWcoord,
    fun p d r j u => stabilizedFiber_apply p (g p d) r j u, hs, hsinv⟩

section EulerNaturality

open Geo0702.Thom.Spec (BundleMap)
open Geo0702.ThomData.Spec (eulerClass zeroSection)
open P202Specs.RelativeSingularChains (relativeHomologyFunctor)
open P202Specs.CohomologyPairs (ordinaryCohomologyFunctor)
open Geo0702.Cohomology.Spec (pullback)
open private fiberSimplex_comp relativeEvaluation_pullback from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Topology.Thom
open private forget_natural_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ThomFoundation

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {r : ℕ} {I J : Type} {E : X → Type} {F : Y → Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [∀ p, AddCommGroup (F p)] [∀ p, Module ℝ (F p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    [TopologicalSpace (TotalSpace (Euclidean r) F)]
    {B : RealBundleAtlas r I E} {D : RealBundleAtlas r J F} {f : TopCat.of X ⟶ TopCat.of Y}

set_option backward.isDefEq.respectTransparency false in
/-- Fiberwise linear pullback preserves the normalization over F₂ and pulls
back the Euler class along the underlying map. -/
theorem modTwoEuler_pullback (G : BundleMap B D f)
    (t : Relative F₂ (bundlePair D) (r : ℤ)) (ht : Normalized D t) :
    Normalized B (relativePullback F₂ G.pairMap (r : ℤ) t) ∧
    eulerClass F₂ B (relativePullback F₂ G.pairMap (r : ℤ) t) =
      pullback F₂ f (r : ℤ) (eulerClass F₂ D t) := by
  constructor
  · intro p b _
    change relativeEval F₂ (bundlePair B) (r : ℤ) (relativePullback F₂ G.pairMap (r : ℤ) t)
      ((relativeHomologyFunctor F₂ F₂ (r : ℤ)).map (fiberSimplex B p b) (simplexClass F₂ r)) = 1
    rw [relativeEvaluation_pullback F₂ G.pairMap r, ← ModuleCat.comp_apply,
      ← (relativeHomologyFunctor F₂ F₂ (r : ℤ)).map_comp, fiberSimplex_comp]
    exact ht _ _ trivial
  · have hzero : zeroSection B ≫ G.pairMap.map = f ≫ zeroSection D := by
      apply TopCat.ext
      intro p
      change (⟨f p, G.fiber p 0⟩ : TotalSpace (Euclidean r) F) = ⟨f p, 0⟩
      rw [map_zero]
    have hcomp {U V W : TopCat} (a : U ⟶ V) (b : V ⟶ W)
        (x : Absolute F₂ W (r : ℤ)) :
        pullback F₂ a (r : ℤ) (pullback F₂ b (r : ℤ) x) =
          pullback F₂ (a ≫ b) (r : ℤ) x := by
      simp only [pullback, CategoryTheory.op_comp, Functor.map_comp]
      rfl
    rw [eulerClass, eulerClass, forget_natural_apply, hcomp, hcomp, hzero]

end EulerNaturality

/-- The remaining comparison is the ordinary Euler class of the actual
tensor bundle on the product. -/
def TensorEulerComparison : Prop :=
  ∀ {a b : ℕ} (_ : 2 ≤ a) (_ : a ≤ b)
    (A : Tautological a) (B : Tautological b)
    (P : SmoothManifold (a+b) .euclidean (RP a × RP b)),
    letI := A.line.topology
    letI := A.dual.space.topology
    letI := B.line.topology
    letI := B.dual.space.topology
    ∀ (L : PullbackBundle A.dual.space.bundle P Prod.fst)
      (M : PullbackBundle B.dual.space.bundle P Prod.snd),
      letI := L.space.topology
      letI := M.space.topology
      ∀ N : TensorBundle L.space.bundle M.space.bundle,
        letI := N.space.topology
        ∀ t : Relative F₂ (bundlePair (ofSmoothBundle N.space.bundle)) 1,
          Normalized (ofSmoothBundle N.space.bundle) t →
          Geo0702.ThomData.Spec.eulerClass F₂ (ofSmoothBundle N.space.bundle) t = pulledClass A B

theorem orthogonalHypersurface_of_euler (he : TensorEulerComparison) :
    Specs.orthogonalHypersurfaceType := by
  intro a b ha h A B
  letI := A.line.topology
  letI := A.dual.space.topology
  letI := B.line.topology
  letI := B.dual.space.topology
  obtain ⟨C, P, hPcl, L, M, N, hP, hs, ht, T, hTc, hTe, hTN⟩ :=
    orthogonalHypersurfaceGeometry h A B
  letI := L.space.topology
  letI := M.space.topology
  letI := N.space.topology
  let s := innerProductSection h
  let G := ofSmoothBundle N.space.bundle
  obtain ⟨D, hD⟩ := JointGeometry.CompactDuality.capDuality P hPcl
  obtain ⟨t, hthom, _⟩ := JointGeometry.ThomIso.thomClass_existsUnique G
  have hclass := he ha h A B P L M N t hthom
  refine ⟨C, P, hPcl, L, M, N, s, hP, evaluate_innerProductSection h, zeros_innerProductSection h,
    hs, ht, T, hTc, hTe, hTN, D, hD, ?_⟩
  have hd := (JointGeometry.ZeroLocus.Duality.zeroLocusEulerDuality P N.space.bundle s hPcl
    hs ht T hTc hTe t hthom D hD).1 (by omega : 1 ≤ a + b)
  exact (congrArg (D 1) hclass).symm.trans hd

section TensorEuler

open _root_.Specs.Geo0702.Spin.Lines (RealMetricLine tensor)
open JointGeometry.EulerBundle.Specs (lineAtlas)
open Geo0702.Thom.Spec (BundleMap)
open Geo0702.ThomData.Spec (eulerClass)
open Geo0702.Cohomology.Spec (pullback)

set_option backward.isDefEq.respectTransparency false in
/-- Compute the tensor Euler class once the two metric line presentations and
their tensor are identified with the corresponding smooth bundles. -/
theorem tensorEuler_of_metric_presentations
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {I J K I' J' : Type} {E : X → Type} {F : Y → Type} {G : Z → Type}
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ y, AddCommGroup (F y)] [∀ y, Module ℝ (F y)]
    [∀ z, AddCommGroup (G z)] [∀ z, Module ℝ (G z)]
    [TopologicalSpace (TotalSpace (Euclidean 1) E)]
    [TopologicalSpace (TotalSpace (Euclidean 1) F)]
    [TopologicalSpace (TotalSpace (Euclidean 1) G)]
    (A : RealBundleAtlas 1 I E) (B : RealBundleAtlas 1 J F) (D : RealBundleAtlas 1 K G)
    (L : RealMetricLine Z I') (M : RealMetricLine Z J')
    (f : TopCat.of Z ⟶ TopCat.of X) (g : TopCat.of Z ⟶ TopCat.of Y)
    (fL : BundleMap (lineAtlas L) A f) (gM : BundleMap (lineAtlas M) B g)
    (hD : BundleMap (lineAtlas (tensor L M)) D (𝟙 (TopCat.of Z)))
    (a : Relative F₂ (bundlePair A) 1) (b : Relative F₂ (bundlePair B) 1)
    (d : Relative F₂ (bundlePair D) 1)
    (ha : Normalized A a) (hb : Normalized B b) (hd : Normalized D d) :
    eulerClass F₂ D d = pullback F₂ f 1 (eulerClass F₂ A a) +
      pullback F₂ g 1 (eulerClass F₂ B b) := by
  obtain ⟨ha', hA⟩ := modTwoEuler_pullback fL a ha
  obtain ⟨hb', hB⟩ := modTwoEuler_pullback gM b hb
  obtain ⟨hd', hE⟩ := modTwoEuler_pullback hD d hd
  have hsum := JointGeometry.EulerBundle.tensorEuler L M _ _ _ ha' hb' hd'
  change eulerClass F₂ (lineAtlas (tensor L M)) _ =
    eulerClass F₂ (lineAtlas L) _ + eulerClass F₂ (lineAtlas M) _ at hsum
  rw [hE, hA, hB] at hsum
  have hi (x : Absolute F₂ (TopCat.of Z) 1) : pullback F₂ (𝟙 (TopCat.of Z)) 1 x = x := by
    simp [pullback]
    rfl
  exact (hi _).symm.trans hsum

open _root_.Specs.Geo0702.Spin.Lines (Sign)

private def realUnitSign (r : ℝ) : Sign :=
  if h : r = 0 then 1 else
    ⟨r / |r|, by
      rw [Metric.mem_sphere, Real.dist_eq, sub_zero, abs_div, abs_abs, div_self (abs_ne_zero.mpr h)]⟩

private theorem realUnitSign_coe {r : ℝ} (h : r ≠ 0) :
    (realUnitSign r : ℝ) = r / |r| := by simp [realUnitSign, h]

private theorem realUnitSign_mul {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    realUnitSign r * realUnitSign s = realUnitSign (r*s) := by
  apply Subtype.ext
  change (realUnitSign r : ℝ) * (realUnitSign s : ℝ) = (realUnitSign (r*s) : ℝ)
  rw [realUnitSign_coe hr, realUnitSign_coe hs, realUnitSign_coe (mul_ne_zero hr hs), abs_mul,
    div_mul_div_comm]

private theorem transitionScalar_nonzero {n : ℕ} (i j : Fin (n + 1)) (p : RP n)
    (hi : p ∈ projectiveLocus i) (hj : p ∈ projectiveLocus j) :
    transitionScalar i j p ≠ 0 :=
  overlap_ratios i j p hi hj

private theorem transitionScalar_mul {n : ℕ} (i j k : Fin (n + 1)) (p : RP n)
    (hi : p ∈ projectiveLocus i) (hj : p ∈ projectiveLocus j) :
    transitionScalar i j p * transitionScalar j k p = transitionScalar i k p := by
  induction p using Quotient.inductionOn with | _ x =>
  change projectiveProjection x ∈ projectiveLocus i at hi
  change projectiveProjection x ∈ projectiveLocus j at hj
  have hx := (projection_mem_locus i x).mp hi
  have hy := (projection_mem_locus j x).mp hj
  change insertOne i (projectiveRatios i (projectiveProjection x)) j *
     insertOne j (projectiveRatios j (projectiveProjection x)) k =
       insertOne i (projectiveRatios i (projectiveProjection x)) k
  rw [insertOne_ratios i x hx, insertOne_ratios j x hy, insertOne_ratios i x hx]
  field_simp

/-- The unit-frame transition on the dual line is the sign of the ratio of
the two nonzero homogeneous coordinates. -/
def projectiveMetricLine (n : ℕ) : RealMetricLine (RP n) (Fin (n + 1)) where
  baseSet := projectiveLocus
  isOpen_baseSet := isOpen_locus
  covers := locus_cover
  g i j p := realUnitSign (transitionScalar i j p)
  continuousOn_g i j := by
    have hcont : ContinuousOn (transitionScalar i j) (projectiveLocus i ∩ projectiveLocus j) :=
      fun p hp => ((transitionScalar_smooth i j p hp.1).1).continuousWithinAt
    apply IsInducing.subtypeVal.continuousOn_iff.mpr
    have hc := hcont.div hcont.abs (fun p hp => abs_ne_zero.mpr (transitionScalar_nonzero i j p hp.1 hp.2))
    exact hc.congr (fun p hp => realUnitSign_coe (transitionScalar_nonzero i j p hp.1 hp.2))
  self i p _ := by
    have h : transitionScalar i i p = 1 := by simp [transitionScalar, insertOne]
    rw [h]
    apply Subtype.ext
    exact (realUnitSign_coe one_ne_zero).trans (by norm_num)
  comp i j k p hi hj hk := by
    rw [realUnitSign_mul (transitionScalar_nonzero i j p hi hj)
      (transitionScalar_nonzero j k p hj hk), transitionScalar_mul i j k p hi hj]

open _root_.Specs.Geo0702.Spin.Lines (lineCore lineVectorCore)
open JointGeometry.EulerBundle.Specs (LineFiber lineChart lineTotalEquiv lineCoordinates)

private theorem lineAtlas_coordinate {Z : Type} [TopologicalSpace Z] {I : Type}
    (T : RealMetricLine Z I) (i : I) (p : Z) (v : LineFiber T p) :
    (((lineAtlas T).trivialization i) ⟨p,v⟩).2 0 =
      (T.g i ((lineVectorCore T).indexAt p) p : ℝ) * (show ULift ℝ from v).down := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Local frame coordinates define a bundle map from the metric presentation
when their scaled changes of coordinates agree on overlaps. -/
def bundleMap_from_metric_frames {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {I : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [TopologicalSpace (TotalSpace (Euclidean 1) E)]
    (B : RealBundleAtlas 1 I E) (T : RealMetricLine Z I) (f : TopCat.of Z ⟶ TopCat.of X)
    (scale : I → Z → ℝ)
    (hbase : ∀ i p, p ∈ T.baseSet i → f p ∈ B.baseSet i)
    (hscale : ∀ i p, p ∈ T.baseSet i → scale i p ≠ 0)
    (hc : ∀ i, ContinuousOn (scale i) (T.baseSet i))
    (hchange : ∀ i j p (hi : p ∈ T.baseSet i) (hj : p ∈ T.baseSet j) (r : ℝ),
      B.fiberCoordinates j (f p) (hbase j p hj)
        ((B.fiberCoordinates i (f p) (hbase i p hi)).symm (fun _ => scale i p * r)) =
          fun _ => scale j p * ((T.g j i p : ℝ) * r)) :
    BundleMap (lineAtlas T) B f := by
  let k (p : Z) := (lineVectorCore T).indexAt p
  have hk (p : Z) : p ∈ T.baseSet (k p) := (lineVectorCore T).mem_baseSet_at p
  let F (p : Z) : LineFiber T p ≃ₗ[ℝ] E (f p) :=
    ((ULift.moduleEquiv : ULift ℝ ≃ₗ[ℝ] ℝ).trans
      (LinearEquiv.smulOfNeZero ℝ ℝ (scale (k p) p) (hscale (k p) p (hk p)))).trans
      (JointGeometry.EulerBundle.Specs.lineCoordinates.trans ((B.fiberCoordinates (k p) (f p) (hbase _ _ (hk p))).symm))
  refine ⟨F, ?_⟩
  have hF (i : I) (p : Z) (hi : p ∈ T.baseSet i) (v : LineFiber T p) :
      F p v = (B.trivialization i).symm (f p) (fun _ =>
        scale i p * (((lineAtlas T).trivialization i) ⟨p,v⟩).2 0) := by
    let e := B.fiberCoordinates i (f p) (hbase i p hi)
    apply e.injective
    change e (F p v) = e (e.symm _)
    rw [LinearEquiv.apply_symm_apply, lineAtlas_coordinate]
    exact hchange (k p) i p (hk p) hi (show ULift ℝ from v).down
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨i, hi⟩ := T.covers q.proj
  let e := (lineAtlas T).trivialization i
  have hei : q.proj ∈ e.baseSet := hi
  have hcont : ContinuousAt e q := e.toOpenPartialHomeomorph.continuousAt (e.mem_source.mpr hei)
  have hnear : ∀ᶠ y in 𝓝 q, y ∈ e.source :=
    e.toOpenPartialHomeomorph.open_source.mem_nhds (e.mem_source.mpr hei)
  have hproj : ContinuousAt (TotalSpace.proj (F := Euclidean 1) (E := LineFiber T)) q :=
    hcont.fst.congr_of_eventuallyEq (by
      filter_upwards [hnear] with y hy
      exact (e.coe_fst hy).symm)
  have hnear' : ∀ᶠ y in 𝓝 q, y.proj ∈ T.baseSet i :=
    hproj.preimage_mem_nhds ((T.isOpen_baseSet i).mem_nhds hi)
  have hf : ContinuousAt (fun y : (bundlePair (lineAtlas T)).space => f y.proj) q :=
    f.hom.continuous.continuousAt.comp hproj
  have hr : ContinuousAt (fun y : (bundlePair (lineAtlas T)).space => (e y).2 0) q :=
    (continuous_apply 0).continuousAt.comp hcont.snd
  have hd : ContinuousAt (fun y : (bundlePair (lineAtlas T)).space => scale i y.proj) q :=
    ((hc i).continuousAt ((T.isOpen_baseSet i).mem_nhds hi)).comp hproj
  let ycoord (y : (bundlePair (lineAtlas T)).space) : Euclidean 1 :=
    fun _ => scale i y.proj * (e y).2 0
  have hy : ContinuousAt ycoord q :=
    continuousAt_pi.mpr (fun _ => hd.mul hr)
  let b := B.trivialization i
  have hb : ContinuousAt b.toOpenPartialHomeomorph.symm (f q.proj, ycoord q) :=
    b.toOpenPartialHomeomorph.continuousAt_symm (b.mem_target.mpr (hbase i q.proj hi))
  apply (hb.comp (f := fun y => (f y.proj, ycoord y)) (x := q) (hf.prodMk hy)).congr_of_eventuallyEq
  filter_upwards [hnear'] with y hyi
  change (⟨f y.proj,F y.proj y.snd⟩ : TotalSpace (Euclidean 1) E) =
    b.toOpenPartialHomeomorph.symm (f y.proj, ycoord y)
  exact (congrArg (fun v => (⟨f y.proj, v⟩ : TotalSpace (Euclidean 1) E))
    (hF i y.proj hyi y.snd)).trans (b.mk_symm (hbase i y.proj hyi) (ycoord y))

private def projectiveFrameNorm {n : ℕ} (i : Fin (n + 1)) (p : RP n) : ℝ :=
  ‖(WithLp.toLp 2 (insertOne i (projectiveRatios i p)) : Ambient n)‖

private theorem projectiveFrameNorm_ne_zero {n : ℕ} (i : Fin (n + 1)) (p : RP n) :
    projectiveFrameNorm i p ≠ 0 := by
  apply norm_ne_zero_iff.mpr
  intro h
  have hi := congrArg (fun v : Ambient n => v i) h
  change insertOne i (projectiveRatios i p) i = 0 at hi
  simp [insertOne] at hi

private theorem projectiveFrameNorm_continuousOn {n : ℕ} (i : Fin (n + 1)) :
    ContinuousOn (projectiveFrameNorm i) (projectiveLocus i) :=
  fun p hp => ((frameVector_smooth i p hp).1.norm).continuousWithinAt

private theorem lineFrame_change {n : ℕ} (A : Tautological n) (p : RP n)
    (i j : Fin (n + 1)) (hi : p ∈ projectiveLocus i) (hj : p ∈ projectiveLocus j) :
    lineFrame A j p = transitionScalar j i p • lineFrame A i p := by
  apply (coordinateMap_bijective i p hi).injective
  funext k
  change (lineFrame A j p).val i = transitionScalar j i p * (lineFrame A i p).val i
  rw [lineFrame_val A j p hj, lineFrame_val A i p hi]
  change transitionScalar j i p = transitionScalar j i p * insertOne i (projectiveRatios i p) i
  simp [insertOne]

private theorem scaledDualFrame_change {n : ℕ} (A : Tautological n) (p : RP n)
    (i j : Fin (n + 1)) (hi : p ∈ projectiveLocus i) (hj : p ∈ projectiveLocus j)
    (u : Dual p) (r : ℝ) (hr : u (lineFrame A i p) = projectiveFrameNorm i p * r) :
    u (lineFrame A j p) = projectiveFrameNorm j p * (((projectiveMetricLine n).g j i p : ℝ) * r) := by
  let c := transitionScalar j i p
  have hc : c ≠ 0 := transitionScalar_nonzero j i p hj hi
  have hnorm : projectiveFrameNorm j p = |c| * projectiveFrameNorm i p := by
    unfold projectiveFrameNorm
    rw [← lineFrame_val A j p hj, ← lineFrame_val A i p hi, lineFrame_change A p i j hi hj,
      Submodule.coe_smul_of_tower, norm_smul, Real.norm_eq_abs]
  rw [lineFrame_change A p i j hi hj, map_smul, smul_eq_mul, hr, hnorm]
  change c * (projectiveFrameNorm i p * r) =
    |c| * projectiveFrameNorm i p * ((realUnitSign c : ℝ) * r)
  rw [realUnitSign_coe hc]
  field_simp
  <;> ring

private theorem dualAtlas_eval {n : ℕ} (A : Tautological n) (p : RP n)
    (i : Fin (n + 1)) (hi : p ∈ projectiveLocus i) (u : Dual p) :
    letI := A.line.topology
    letI := A.dual.space.topology
    ((A.dual.space.bundle.trivialization i) ⟨p,u⟩).2 0 = u (lineFrame A i p) := by
  letI := A.line.topology
  letI := A.dual.space.topology
  exact A.dual.coordinates i p ((A.domain i).symm ▸ hi) u 0

open _root_.Specs.Geo0702.Spin.LineBundles (pull)

def projectiveMetricPull {n : ℕ} {Z : Type} [TopologicalSpace Z]
    (f : TopCat.of Z ⟶ TopCat.of (RP n)) : RealMetricLine Z (Fin (n + 1)) :=
  pull (projectiveMetricLine n) f f.hom.continuous

set_option backward.isDefEq.respectTransparency false in
def projectiveMetricMap {n : ℕ} {Z : Type} [TopologicalSpace Z]
    (A : Tautological n) (f : TopCat.of Z ⟶ TopCat.of (RP n)) :
    letI := A.line.topology
    letI := A.dual.space.topology
    BundleMap (lineAtlas (projectiveMetricPull f)) (ofSmoothBundle A.dual.space.bundle) f := by
  letI := A.line.topology
  letI := A.dual.space.topology
  let D := ofSmoothBundle A.dual.space.bundle
  have hbase (i : Fin (n + 1)) (p : Z) (hp : p ∈ (projectiveMetricPull f).baseSet i) :
      f p ∈ D.baseSet i := by
    change f p ∈ (A.dual.space.bundle.trivialization i).baseSet
    rwa [A.dual.space.bundle.trivialization_baseSet, A.dual.baseSet, A.domain]
  refine bundleMap_from_metric_frames D (projectiveMetricPull f) f
    (fun i p => projectiveFrameNorm i (f p)) hbase
    (fun i p _ => projectiveFrameNorm_ne_zero i (f p)) (fun i =>
      (projectiveFrameNorm_continuousOn i).comp f.hom.continuous.continuousOn (fun _ hp => hp)) ?_
  intro i j p hi hj r
  let ei := D.fiberCoordinates i (f p) (hbase i p hi)
  let ej := D.fiberCoordinates j (f p) (hbase j p hj)
  let u := ei.symm (fun _ => projectiveFrameNorm i (f p) * r)
  have heq : u (lineFrame A i (f p)) = projectiveFrameNorm i (f p) * r :=
    (dualAtlas_eval A (f p) i hi u).symm.trans (congrFun (ei.apply_symm_apply _) 0)
  funext k
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  change ej u 0 = _
  exact (dualAtlas_eval A (f p) j hj u).trans (scaledDualFrame_change A (f p) i j hi hj u r heq)

private theorem frameNorm_sign_change {n : ℕ} (A : Tautological n) (p : RP n)
    (i j : Fin (n + 1)) (hi : p ∈ projectiveLocus i) (hj : p ∈ projectiveLocus j) :
    transitionScalar j i p * projectiveFrameNorm i p =
      projectiveFrameNorm j p * ((projectiveMetricLine n).g j i p : ℝ) := by
  let c := transitionScalar j i p
  have hc : c ≠ 0 := transitionScalar_nonzero j i p hj hi
  have hnorm : projectiveFrameNorm j p = |c| * projectiveFrameNorm i p := by
    unfold projectiveFrameNorm
    rw [← lineFrame_val A j p hj, ← lineFrame_val A i p hi, lineFrame_change A p i j hi hj,
      Submodule.coe_smul_of_tower, norm_smul, Real.norm_eq_abs]
  rw [hnorm]
  change c * projectiveFrameNorm i p = |c| * projectiveFrameNorm i p * (realUnitSign c : ℝ)
  rw [realUnitSign_coe hc]
  field_simp
  <;> ring

set_option backward.isDefEq.respectTransparency false in
theorem tensorEuler_comparison : TensorEulerComparison := by
  intro a b _ _ A B P L M N t ht
  letI := A.line.topology
  letI := A.dual.space.topology
  letI := B.line.topology
  letI := B.dual.space.topology
  letI := L.space.topology
  letI := M.space.topology
  letI := N.space.topology
  let f : TopCat.of (RP a × RP b) ⟶ TopCat.of (RP a) := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  let g : TopCat.of (RP a × RP b) ⟶ TopCat.of (RP b) := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  let X := projectiveMetricPull f
  let Y := projectiveMetricPull g
  let T := tensor X Y
  let D := ofSmoothBundle N.space.bundle
  have hbase (i : Fin (a + 1) × Fin (b + 1)) (p : RP a × RP b) (hp : p ∈ T.baseSet i) :
      p ∈ N.space.bundle.baseSet i := by
    rw [N.baseSet, Set.mem_inter_iff, L.baseSet, M.baseSet, Set.mem_preimage, Set.mem_preimage,
      A.dual.baseSet, B.dual.baseSet, A.domain, B.domain]
    exact hp
  let scale (i : Fin (a + 1) × Fin (b + 1)) (p : RP a × RP b) :=
    projectiveFrameNorm i.1 p.1 * projectiveFrameNorm i.2 p.2
  have hDbase (i : Fin (a + 1) × Fin (b + 1)) (p : RP a × RP b) (hp : p ∈ T.baseSet i) :
      p ∈ D.baseSet i := by
    change p ∈ (N.space.bundle.trivialization i).baseSet
    rw [N.space.bundle.trivialization_baseSet]
    exact hbase i p hp
  have heval (i : Fin (a + 1) × Fin (b + 1)) (p : RP a × RP b) (hp : p ∈ T.baseSet i)
      (z : TensorLine p) :
      D.fiberCoordinates i p (hDbase i p hp)
        z (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) =
          evaluateTensor z (lineFrame A i.1 p.1) (lineFrame B i.2 p.2) := by
    let c := D.fiberCoordinates i p (hDbase i p hp)
    let u := lineFrame A i.1 p.1
    let v := lineFrame B i.2 p.2
    change c z (finProdFinEquiv ((0 : Fin 1), (0 : Fin 1))) = evaluateTensor z u v
    induction z using TensorProduct.induction_on with
    | zero => simp [evaluateTensor]
    | tmul ℓ m =>
      change ((N.space.bundle.trivialization i) ⟨p, ℓ ⊗ₜ[ℝ] m⟩).2
        (finProdFinEquiv ((0 : Fin 1),(0 : Fin 1))) = _
      have hAi : p.1 ∈ A.line.bundle.baseSet i.1 := (A.domain i.1).symm ▸ hp.1
      have hBj : p.2 ∈ B.line.bundle.baseSet i.2 := (B.domain i.2).symm ▸ hp.2
      have hAi' : p.1 ∈ A.dual.space.bundle.baseSet i.1 := (A.dual.baseSet i.1).symm ▸ hAi
      have hBj' : p.2 ∈ B.dual.space.bundle.baseSet i.2 := (B.dual.baseSet i.2).symm ▸ hBj
      rw [N.coordinates i p (hbase i p hp), L.coordinates i.1 p hAi', M.coordinates i.2 p hBj',
        A.dual.coordinates i.1 p.1 hAi, B.dual.coordinates i.2 p.2 hBj]
      change ℓ u * m v = TensorProduct.dualDistrib ℝ _ _ (ℓ ⊗ₜ[ℝ] m) (u ⊗ₜ[ℝ] v)
      rw [TensorProduct.dualDistrib_apply]
    | add s t hs ht =>
      simpa only [evaluateTensor, map_add, Pi.add_apply, LinearMap.add_apply] using congrArg₂ (· + ·) hs ht
  have hcont (i : Fin (a + 1) × Fin (b + 1)) : ContinuousOn (scale i) (T.baseSet i) :=
    ((projectiveFrameNorm_continuousOn i.1).comp continuous_fst.continuousOn (fun _ hp => hp.1)).mul
      ((projectiveFrameNorm_continuousOn i.2).comp continuous_snd.continuousOn (fun _ hp => hp.2))
  let Ψ : BundleMap (lineAtlas T) D (𝟙 _) := bundleMap_from_metric_frames D T (𝟙 _) scale
    (fun i p hp => hDbase i p hp)
    (fun i p _ => mul_ne_zero (projectiveFrameNorm_ne_zero i.1 p.1)
      (projectiveFrameNorm_ne_zero i.2 p.2)) hcont (by
      intro i j p hi hj r
      let ei := D.fiberCoordinates i p (hDbase i p hi)
      let ej := D.fiberCoordinates j p (hDbase j p hj)
      let z := ei.symm (fun _ => scale i p * r)
      let k₀ : Fin (1*1) := finProdFinEquiv ((0 : Fin 1),(0 : Fin 1))
      have hz : evaluateTensor z (lineFrame A i.1 p.1) (lineFrame B i.2 p.2) = scale i p * r :=
        (heval i p hi z).symm.trans (congrFun (ei.apply_symm_apply _) k₀)
      funext k
      have hk : k = k₀ := by
        apply Fin.ext
        have := k.isLt
        change k.val = 0
        omega
      subst k
      change ej z k₀ = _
      rw [heval j p hj z, lineFrame_change A p.1 i.1 j.1 hi.1 hj.1,
        lineFrame_change B p.2 i.2 j.2 hi.2 hj.2]
      let a' := transitionScalar j.1 i.1 p.1
      let b' := transitionScalar j.2 i.2 p.2
      have hmul : evaluateTensor z (a' • lineFrame A i.1 p.1) (b' • lineFrame B i.2 p.2) =
          a' * b' * evaluateTensor z (lineFrame A i.1 p.1) (lineFrame B i.2 p.2) := by
        simp only [evaluateTensor, TensorProduct.smul_tmul_smul, map_smul, smul_eq_mul]
      rw [hmul, hz]
      change a' * b' * ((projectiveFrameNorm i.1 p.1 * projectiveFrameNorm i.2 p.2) * r) =
        (projectiveFrameNorm j.1 p.1 * projectiveFrameNorm j.2 p.2) *
          ((((projectiveMetricLine a).g j.1 i.1 p.1 : ℝ) *
            ((projectiveMetricLine b).g j.2 i.2 p.2 : ℝ)) * r)
      calc
        _ = (a' * projectiveFrameNorm i.1 p.1) * (b' * projectiveFrameNorm i.2 p.2) * r := by ring
        _ = _ := by
          rw [frameNorm_sign_change A p.1 i.1 j.1 hi.1 hj.1, frameNorm_sign_change B p.2 i.2 j.2 hi.2 hj.2]
          ring)
  exact tensorEuler_of_metric_presentations (ofSmoothBundle A.dual.space.bundle)
    (ofSmoothBundle B.dual.space.bundle) D X Y f g
    (projectiveMetricMap A f) (projectiveMetricMap B g) Ψ A.thom B.thom t A.normalized B.normalized ht

theorem orthogonalHypersurface : Specs.orthogonalHypersurfaceType :=
  orthogonalHypersurface_of_euler tensorEuler_comparison

end TensorEuler

end JointGeometry.ProjectiveTangent
