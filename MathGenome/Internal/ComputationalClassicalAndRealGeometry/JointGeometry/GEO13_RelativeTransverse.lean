import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeTransverseFixed
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EmbeddedEuclideanTangent
import Batteries.Tactic.OpenPrivate

open Set
open scoped Matrix.Norms.Elementwise
open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.FrameData
open Specs.Geo06.RegularLevelSubmanifolds (atlasBoundary boundaryAtlas)
open Specs.Geo06.TransverseInverseImage (TransverseAt)

namespace JointGeometry.RelativeTransverse

open UniversalBundle RelativeSmoothing
open private smoothConstant from MathGenome.Internal.SmoothManifoldCalculus.Geo06.ProductTangentSpaces

/-- The squared cutoff supplies transversality at weight zero. At positive
weight the parameter directions supply transversality on the product and its face. -/
theorem relativeTransverse_withBoundary :
  ∀ (n N m : ℕ) (a : ModelKind) (M : Type) [TopologicalSpace M] [CompactSpace M]
    (S : SmoothManifold m a M) (B : BundleModels n N)
    (f : C(M, FiniteThom n (Fin N))) (V F : Set M)
    (hV : IsOpen V) (_hF : IsClosed F)
    (SV : SmoothManifold m a V),
    SV.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas S.smoothStructure.val V hV) →
    f ⁻¹' zeroSection n N ⊆ V →
    ∀ (hopen : ∀ x ∈ V, f x ≠ basepoint onSphere),
    let fV : V → OpenDisk n N := fun x => ⟨f x.val, hopen x.val x.property⟩
    IsSmoothMap SV B.total fV →
    ∀ (hface : IsContDiffAtlas ⊤ (boundaryAtlas SV.smoothStructure.val)),
    (∀ (x : V) (_hxF : x.val ∈ F) (hx : fV x ∈ openZero n N),
      TransverseAt SV.smoothStructure.property.1.1
        B.total.smoothStructure.property.1.1 B.zero.smoothStructure.property.1.1 fV x hx) →
    (∀ (x : atlasBoundary SV.smoothStructure.val) (_hxF : x.val.val ∈ F)
        (hx : fV x.val ∈ openZero n N),
      TransverseAt hface.1
        B.total.smoothStructure.property.1.1 B.zero.smoothStructure.property.1.1
        (fun q => fV q.val) x hx) →
    ∀ ε > (0 : ℝ),
    ∃ (g : C(M, FiniteThom n (Fin N))) (h : f.HomotopyRel g (Vᶜ ∪ F)),
      (∀ t : unitInterval, ∀ x : M,
        dist (coordinates (h (t, x))) (coordinates (f x)) < ε) ∧
      (∀ t : unitInterval, ∀ x : V, h (t, x.val) ≠ basepoint onSphere) ∧
      (∀ t : unitInterval, (fun x => h (t, x)) ⁻¹' zeroSection n N ⊆ V) ∧
      ∃ (gV : V → OpenDisk n N), (∀ x, (gV x).val = g x.val) ∧
        ∃ hg : IsSmoothMap SV B.total gV,
          (∀ x (hx : gV x ∈ openZero n N),
            TransverseAt SV.smoothStructure.property.1.1
              B.total.smoothStructure.property.1.1 B.zero.smoothStructure.property.1.1 gV x hx) ∧
          (∀ (x : atlasBoundary SV.smoothStructure.val) (hx : gV x.val ∈ openZero n N),
            TransverseAt hface.1
              B.total.smoothStructure.property.1.1 B.zero.smoothStructure.property.1.1
              (fun q => gV q.val) x hx) ∧
          CompactPreimage SV B.total B.zero gV hg := by
  intro n N m a M _ _ S B f V F hV hF SV hSV hzeros hopen
  dsimp only
  intro hfV hface hfixed hfixedFace ε hε
  let fV : V → OpenDisk n N := fun x => ⟨f x.val, hopen x.val x.property⟩
  obtain ⟨b, _χ, hb, _hχ, _hsquare, hsupport, hzero⟩ :=
    exists_fixedCutoff S B f hV hF SV hSV hzeros hopen hfV hface hfixed hfixedFace
  obtain ⟨E, A, c, hE, ha, hc, hcoord⟩ := exists_parameterChart N
  obtain ⟨q, Q, hQ⟩ := Geo06.ParametricTransversality.family_product_exists SV A
    (SmoothManifolds.intrinsicBoundary_euclidean A)
  have hQb : IsContDiffAtlas ⊤ (boundaryAtlas Q.smoothStructure.val) :=
    (Geo06.RegularLevelSubmanifolds.finite_boundary_atlas ⊤ le_top
      _ Q.smoothStructure.property.1).1
  obtain ⟨R, _, hRatlas, hR⟩ := SmoothManifolds.exists_openSubset_smoothManifold S V hV
  have hincl : IsSmoothMap SV S Subtype.val := by
    change ManifoldContDiff ⊤ SV.smoothStructure.val S.smoothStructure.val Subtype.val
    change ManifoldContDiff ⊤ R.smoothStructure.val S.smoothStructure.val Subtype.val at hR
    rwa [← hRatlas.trans hSV.symm]
  have hbV : VectorSmooth SV.smoothStructure.val (fun x : V => (b x.val : ℝ)) := by
    intro x
    have hx := (SmoothManifolds.scalarContDiffAt_iff ⊤ _ _ x.val).mp (hb x.val)
    exact VectorSmoothAt.comp (g := (Subtype.val : V → M)) S.smoothStructure.property.1.1
      hx (hincl x)
  let Φ (z : ParameterDisk N × V) := perturbOpenDisk (fV z.2)
    (intervalProduct 1 (b z.2.val)) z.1
  have hG : IsSmoothMap Q B.total (fun z => Φ (z.2, z.1)) :=
    smooth_productPerturbation B SV E A hE ha Q hQ fV hfV (fun x => b x.val) hbV
  obtain ⟨hfullZero, hfaceZero⟩ := hzero A Q hQ hQb hG
  obtain ⟨hfullPos, hfacePos⟩ := positive_product_family_transverse B E A c hE hc hcoord
    SV Q hQ hQb fV (fun x => b x.val) hG
  have hfull (z : V × ParameterDisk N) (hz : Φ (z.2, z.1) ∈ openZero n N) :
      TransverseAt Q.smoothStructure.property.1.1 B.total.smoothStructure.property.1.1
        B.zero.smoothStructure.property.1.1 (fun y => Φ (y.2, y.1)) z hz := by
    rcases eq_or_lt_of_le (b z.1.val).property.1 with h | h
    · exact hfullZero z hz h.symm
    · exact hfullPos z hz h
  have hborder (z : atlasBoundary Q.smoothStructure.val)
      (hz : Φ (z.val.2, z.val.1) ∈ openZero n N) :
      TransverseAt hQb.1 B.total.smoothStructure.property.1.1 B.zero.smoothStructure.property.1.1
        (fun y => Φ (y.val.2, y.val.1)) z hz := by
    rcases eq_or_lt_of_le (b z.val.1.val).property.1 with h | h
    · exact hfaceZero z hz h.symm
    · exact hfacePos z hz h
  obtain ⟨W, hW, hWzero, hsmall⟩ := exists_small_relativeFamily f hopen b hV
    (hsupport.trans sdiff_subset) hε
  obtain ⟨p, hpW, hslice, hsliceFace⟩ := exists_goodParameter SV A B.total Q B.zero Φ
    (SmoothManifolds.intrinsicBoundary_euclidean A) B.total_boundary B.zero_boundary hQ
    B.zero_embedding hG hface hQb hfull hborder hW ⟨_, hWzero⟩
  obtain ⟨g, H, hformula, hrestrict, havoid, hconfined⟩ :=
    exists_perturbation_homotopy f hV hzeros hopen b hsupport p
  let gV : V → OpenDisk n N := fun x => Φ (p, x)
  have hgV (x : V) : (gV x).val = g x.val := (hrestrict x).symm
  have hinsert : IsSmoothMap SV Q (fun x => (x, p)) :=
    (hQ.1.1.2.2 SV _).mpr ⟨SmoothManifolds.manifoldContDiff_id ⊤ _
      SV.smoothStructure.property.1, smoothConstant SV A p⟩
  have hg : IsSmoothMap SV B.total gV := fun x =>
    SmoothManifolds.manifoldContDiffAt_comp Q.smoothStructure.property.1.1
      (hinsert x) (hG (x, p))
  have hcompact := isCompact_localZero g
    (by simpa only [ContinuousMap.HomotopyWith.apply_one] using hconfined 1) gV hgV
  obtain ⟨_, P, hP, hboundary, hdim, hquot⟩ := compact_transverse_preimage SV B.total B.zero
    gV hg B.zero_embedding B.total_boundary B.zero_boundary hface hslice hsliceFace hcompact
  refine ⟨g, H, ?_, havoid, hconfined, gV, hgV, hg, hslice, hsliceFace, hcompact, P, hP,
    hboundary, hdim, transverse_normal_bundle SV B.total B.zero gV hg B.zero_embedding
      B.total_boundary P hP hquot⟩
  intro t x
  rw [hformula]
  exact hsmall p hpW t x

theorem relativeTransverse : relativeTransverseType := by
  intro n N m a M _ _ S B f V F hV hF SV hSV hzeros hopen
  dsimp only
  intro hfV hface hfixed hfixedFace ε hε
  obtain ⟨g, H, hsmall, havoid, hconfined, gV, hgV, hg, _, _, hpre⟩ :=
    relativeTransverse_withBoundary n N m a M S B f V F hV hF SV hSV hzeros hopen
      hfV hface hfixed hfixedFace ε hε
  exact ⟨g, H, hsmall, havoid, hconfined, gV, hgV, hg, hpre⟩

section BundleCoordinates

open Filter Topology Matrix Bundle
open scoped ContDiff Module Matrix.Norms.Elementwise
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.MapClassData SmoothManifolds.TangentData
open SmoothManifolds.DifferentialData SmoothManifolds.EmbeddedData
open SmoothManifolds.BundleOperationsData SmoothManifolds.TangentBundleData
open SmoothManifolds.ConstantRankData
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.EmbeddedEuclideanTangent (EuclideanProductBundle)

open private flatten contDiff_flatten from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeTransverseGeometry
open private atlasChart_compatible from MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDerivations
open private zero_inclusion_rank from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RelativeTransverseParameter
open private smooth_factor_through_inclusion from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.VerticalBundle
open private inclusion_smooth morphism_isEmbedding from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.EmbeddedEuclideanTangent

set_option linter.style.haveILetI false

/-- Smoothness into the open bundle is equivalent to smoothness of its
projector and vector coordinates in the given source atlas. -/
theorem smooth_openDisk_iff_coordinates {n N m : ℕ} {a : ModelKind}
    {X : Type} [TopologicalSpace X] (S : SmoothManifold m a X) (B : BundleModels n N)
    (f : X → OpenDisk n N) :
    IsSmoothMap S B.total f ↔
      VectorSmooth S.smoothStructure.val (fun x => coordinates (f x).val) := by
  constructor
  · intro hf x
    have h := B.coordinates_embedding.1 (f x)
    have hv : VectorSmoothAt B.total.smoothStructure.val flatCoordinates (f x) :=
      ⟨h.1, fun c hc hx => h.2 c hc _ B.ambient_chart hx (mem_univ _)⟩
    simpa only [Function.comp_def, unflatten_flatCoordinates] using
      ((hv.postcomp contDiff_unflatten).comp B.total.smoothStructure.property.1.1 (hf x))
  · intro hf
    have hv : VectorSmooth S.smoothStructure.val (flatCoordinates ∘ f) :=
      fun x => (hf x).postcomp contDiff_flatten
    apply SmoothManifolds.TransversePreimage.smooth_factor_of_immersion S B.total B.ambient
      flatCoordinates B.coordinates_embedding.1 B.coordinates_embedding.2.2.1 f
    · exact isEmbedding_flatCoordinates.isInducing.continuous_iff.mpr
        (continuous_iff_continuousAt.mpr fun x => (hv x).1)
    · exact SmoothManifolds.RelativeManifoldApproximation.smoothEuclidean_isSmoothMap
        S B.ambient B.ambient_chart _ hv

/-- The underlying plane of a point in the zero section of the finite Thom stage. -/
noncomputable def zeroProjector {n N : ℕ} (z : openZero n N) : Grassmannian n N :=
  (Classical.choose (show z.val.val ∈ zeroSection n N from z.property)).val.val.1

private theorem zeroProjector_coordinates {n N : ℕ} (z : openZero n N) :
    (zeroProjector z).val = (coordinates z.val.val).2.1 := by
  let hz : z.val.val ∈ zeroSection n N := z.property
  let d := Classical.choose hz
  obtain ⟨hd, he⟩ := Classical.choose_spec hz
  change d.val.val.2 = 0 at hd
  change diskClass onSphere d = z.val.val at he
  change d.val.val.1.val = _
  rw [← he]
  simp [coordinates, diskClass, diskCoordinates, hd, squaredLength]

private theorem zeroProjector_diskRepresentative {n N : ℕ} (z : openZero n N) :
    zeroProjector z = (diskRepresentative z.val).val.val.1 := by
  have hv := (mem_openZero_iff_vector_zero z.val).mp z.property
  apply Subtype.ext
  rw [zeroProjector_coordinates, ← diskRepresentative_class z.val]
  change (diskCoordinates (diskRepresentative z.val)).2.1 = _
  simp [diskCoordinates, hv, squaredLength]

private def zeroDiskOfProjector {n N : ℕ} (p : Grassmannian n N) : Disk n (Fin N) :=
  ⟨zeroVector p, by simp [zeroVector, squaredLength]⟩

private def zeroOfProjector {n N : ℕ} (p : Grassmannian n N) : openZero n N :=
  ⟨⟨diskClass onSphere (zeroDiskOfProjector p), fun he =>
      basepoint_not_mem_zeroSection n N ⟨zeroDiskOfProjector p, rfl, he⟩⟩,
    ⟨zeroDiskOfProjector p, rfl, rfl⟩⟩

private theorem zeroProjector_zeroOfProjector {n N : ℕ} (p : Grassmannian n N) :
    zeroProjector (zeroOfProjector p) = p := by
  apply Subtype.ext
  rw [zeroProjector_coordinates]
  change (diskCoordinates (zeroDiskOfProjector p)).2.1 = _
  simp [zeroDiskOfProjector, diskCoordinates, zeroVector, squaredLength]

private theorem zeroOfProjector_zeroProjector {n N : ℕ} (z : openZero n N) :
    zeroOfProjector (zeroProjector z) = z := by
  let hz : z.val.val ∈ zeroSection n N := z.property
  let d := Classical.choose hz
  obtain ⟨hd, he⟩ := Classical.choose_spec hz
  change d.val.val.2 = 0 at hd
  change diskClass onSphere d = z.val.val at he
  apply Subtype.ext
  apply Subtype.ext
  change diskClass onSphere (zeroDiskOfProjector d.val.val.1) = z.val.val
  rw [← he]
  congr 1
  exact Subtype.ext (Subtype.ext (Prod.ext rfl hd.symm))

private noncomputable def zeroProjectorHomeomorph (n N : ℕ) :
    openZero n N ≃ₜ Grassmannian n N where
  toFun := zeroProjector
  invFun := zeroOfProjector
  left_inv := zeroOfProjector_zeroProjector
  right_inv := zeroProjector_zeroOfProjector
  continuous_toFun := by
    apply Continuous.subtype_mk
    change Continuous (fun z : openZero n N => (zeroProjector z).val)
    simp only [zeroProjector_coordinates]
    exact continuous_fst.comp (continuous_snd.comp ((continuousCoordinates n N).comp
      (continuous_subtype_val.comp continuous_subtype_val)))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    change Continuous (diskClass onSphere ∘ (zeroDiskOfProjector (n := n) (N := N)))
    exact (continuous_quot_mk.comp continuous_inr).comp
      ((continuous_id.prodMk continuous_const).subtype_mk _ |>.subtype_mk _)

private theorem normal_coordinate_range {n N : ℕ} (B : BundleModels n N)
    (E : SmoothManifold N .euclidean (Euclidean N))
    (hE : euclideanChart N ∈ E.smoothStructure.val)
    (h : IsSmoothMap B.total E scaledVector) (z : openZero n N)
    (C : TangentSpace E (scaledVector z.val) ≃ₗ[ℝ] Euclidean N)
    (hC : IsChartCoordinates E (scaledVector z.val) (euclideanChart N) C) :
    ((C.toLinearMap).comp (differentialValue B.total E scaledVector h z.val)).range =
      plane (zeroProjector z) := by
  obtain ⟨E', A, c, hE', ha, hc, hcoord⟩ := exists_parameterChart N
  let f := fun p : ParameterDisk N => perturbOpenDisk z.val 1 p
  have hf : IsSmoothMap A B.total f := by
    apply smooth_perturbOpenDisk A B
    · exact smoothConstant A B.total z.val
    · exact fun p => VectorSmoothAt.const _ _ p
    · intro p
      exact ⟨(ha p).1, fun e he hp => (ha p).2 e he _ hE' hp (mem_univ _)⟩
  let p := zeroParameter N
  have hp : f p = z.val := perturbOpenDisk_zero_parameter z.val 1
  obtain ⟨hF, hcomp⟩ := Geo06.TangentDifferential.differential_comp_eq
    A B.total E f scaledVector hf h p
  let d := diskRepresentative z.val
  let w : Euclidean N → Euclidean N := fun v =>
    fiberDisplacement d.val.val.2 (d.val.val.1.val *ᵥ v) 1
  let H : Euclidean N → Euclidean N := fun v => (1 - squaredLength (w v)) • w v
  have hw : ContDiff ℝ ∞ w := by
    have hlin : ContDiff ℝ ∞ (fun p : Euclidean N => d.val.val.1.val *ᵥ p) :=
      d.val.val.1.val.toLin'.toContinuousLinearMap.contDiff
    unfold w fiberDisplacement GeometrySpecs.fiberDisplacement
    exact contDiff_const.add ((contDiff_const (c := (1 : ℝ) *
      (1 - squaredLength d.val.val.2) / 2)).smul hlin)
  have hs : ContDiff ℝ ∞ (fun v => squaredLength (w v)) := by
    unfold squaredLength
    exact ContDiff.sum fun i _ => ((contDiff_apply ℝ _ i).comp hw).pow 2
  have hH : ContDiff ℝ ∞ H := (contDiff_const.sub hs).smul hw
  have heq : (fun q => H (c q).val) =ᶠ[𝓝 p]
      (fun q => ((euclideanChart N) (scaledVector (f q))).val) := by
    refine Eventually.of_forall fun q => ?_
    change H (c q).val = scaledVector (f q)
    rw [(hcoord q).2]
    rfl
  obtain ⟨L, hL, hLrange⟩ := scaledVector_parameter_derivative z.val 1 (by norm_num)
    p (show f p ∈ openZero n N from hp.symm ▸ z.property)
  have heqD : fderiv ℝ H (c p).val = L := by
    rw [(hcoord p).2]
    exact hL.fderiv
  obtain ⟨_, _, ys, I, J, _, hys, _, hJ, hderiv⟩ :=
    Geo06.TangentDifferential.differential_jacobian_of_compatible_charts
      A E (scaledVector ∘ f) hF p c (euclideanChart N)
      (atlasChart_compatible A p c hc (hcoord p).1)
      (atlasChart_compatible E (scaledVector (f p)) _ hE (mem_univ _))
  let D := (J.toLinearMap).comp (differentialValue B.total E scaledVector h (f p))
  have hJE : ∀ v, D (differentialValue A B.total f hf p v) = L (I v) := by
    intro v
    have hx := hderiv univ H isOpen_univ (mem_univ _) hH.contDiffOn heq v
    rw [heqD, hcomp] at hx
    exact hx
  have hLfin : Module.finrank ℝ D.range = n := by
    have hd := scaledVector_rank_at_zero B E hE h z
    have hdz : Module.finrank ℝ (differentialValue B.total E scaledVector h (f p)).range = n :=
      (congrArg (fun y => Module.finrank ℝ (differentialValue B.total E scaledVector h y).range = n)
        hp).mpr hd
    have hr : (differentialValue B.total E scaledVector h (f p)).range.map J.toLinearMap =
        D.range := (LinearMap.range_comp _ _).symm
    calc
      Module.finrank ℝ D.range =
          Module.finrank ℝ (differentialValue B.total E scaledVector h (f p)).range :=
        hr ▸ ((differentialValue B.total E scaledVector h (f p)).range.equivMapOfInjective
          J.toLinearMap J.injective).finrank_eq.symm
      _ = n := hdz
  have hsubset : plane (zeroProjector z) ≤ D.range := by
    intro v hv
    rw [zeroProjector_diskRepresentative, ← hLrange] at hv
    obtain ⟨u, rfl⟩ := hv
    obtain ⟨v, rfl⟩ := I.surjective u
    exact ⟨differentialValue A B.total f hf p v, hJE v⟩
  have hR : D.range = plane (zeroProjector z) :=
    (Submodule.eq_of_le_of_finrank_eq hsubset ((planeRank _).trans hLfin.symm)).symm
  have hJc : IsChartCoordinates E (scaledVector (f p)) (euclideanChart N) J := ⟨ys, hys, hJ⟩
  have hR' (y : OpenDisk n N) (U : TangentSpace E (scaledVector y) ≃ₗ[ℝ] Euclidean N)
      (hU : IsChartCoordinates E (scaledVector y) (euclideanChart N) U)
      (hy : y = f p) :
      (U.toLinearMap.comp (differentialValue B.total E scaledVector h y)).range =
        plane (zeroProjector z) := by
    subst y
    rw [SmoothManifolds.TangentBundle.chartCoordinates_unique hU hJc]
    exact hR
  exact hR' z.val C hC hp.symm

private noncomputable def euclideanProductHomeomorph {m k : ℕ} {a : ModelKind}
    {X : Type} [TopologicalSpace X] {S : SmoothManifold m a X}
    (B : EuclideanProductBundle S k) :
    letI := B.space.topology
    TotalSpace (Euclidean k) (fun _ : X => Euclidean k) ≃ₜ X × Euclidean k := by
  letI := B.space.topology
  let t := B.space.bundle.trivialization ()
  have ht : t.baseSet = univ := (B.space.bundle.trivialization_baseSet ()).trans B.domain
  exact t.toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv
    (by rw [show t.source = _ from t.source_eq, ht, preimage_univ])
    (by rw [show t.target = _ from t.target_eq, ht, univ_prod_univ])

private theorem euclideanProductHomeomorph_apply {m k : ℕ} {a : ModelKind}
    {X : Type} [TopologicalSpace X] {S : SmoothManifold m a X}
    (B : EuclideanProductBundle S k) :
    letI := B.space.topology
    ∀ q : TotalSpace (Euclidean k) (fun _ : X => Euclidean k),
      euclideanProductHomeomorph B q = (q.proj, q.snd) := by
  letI := B.space.topology
  intro q
  let t := B.space.bundle.trivialization ()
  have ht : t.baseSet = univ := (B.space.bundle.trivialization_baseSet ()).trans B.domain
  have hq : q ∈ t.source := by rw [t.source_eq, ht, preimage_univ]; exact mem_univ q
  exact Prod.ext (t.coe_fst hq) (B.coordinates q.proj q.snd)

open SmoothManifolds.QuotientData

private theorem eq_kernel_of_rank {U W : Type}
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup W] [Module ℝ W]
    (D : U →ₗ[ℝ] W) (K : Submodule ℝ U) (hK : K ≤ D.ker) {r k : ℕ}
    (hr : Module.finrank ℝ D.range = r) (hk : Module.finrank ℝ K = k)
    (hd : Module.finrank ℝ U = r + k) : K = D.ker := by
  have hdim := D.finrank_range_add_finrank_ker
  rw [hr, hd] at hdim
  exact Submodule.eq_of_le_of_finrank_eq hK (hk.trans (Nat.add_left_cancel hdim).symm)

set_option maxHeartbeats 1800000 in
/-- The derivative of the vector coordinate identifies the normal bundle
of the zero section with the original finite tautological bundle. -/
theorem zeroSectionNormal {n N : ℕ} (B : BundleModels n N)
    (A : NormalBundle B.zero B.total Subtype.val) :
    letI := A.ambientRealization.space.topology
    letI := A.pullback.space.topology
    letI := A.quotient.topology
    ∃ (E : SmoothManifold N .euclidean (Euclidean N))
      (h : IsSmoothMap B.total E (fun y => (coordinates y.val).2.2))
      (C : ∀ z : openZero n N,
        TangentSpace E (coordinates z.val.val).2.2 ≃ₗ[ℝ] Euclidean N),
      (∀ z, IsChartCoordinates E (coordinates z.val.val).2.2 (euclideanChart N) (C z)) ∧
      ∃ T : BundleSpace B.zero n (openZero n N) (fun z => plane (zeroProjector z)),
        letI := T.topology
        ∃ (e : ∀ z : openZero n N, normalFiber A z ≃ₗ[ℝ] plane (zeroProjector z))
          (H : Bundle.TotalSpace (Euclidean n) (fun z : openZero n N => plane (zeroProjector z))
            ≃ₜ Tautological n (Fin N)),
          (∀ z v, (e z (Submodule.Quotient.mk v)).val =
            C z (differentialValue B.total E (fun y => (coordinates y.val).2.2) h z.val v)) ∧
          (∀ q, (H q).val = (zeroProjector q.proj, q.snd.val)) ∧
          VectorSmooth T.bundle.totalManifold.smoothStructure.val (fun q => q.snd.val) ∧
          IsSmoothMap A.quotient.bundle.totalManifold T.bundle.totalManifold
            (fun q => ⟨q.proj, e q.proj q.snd⟩) ∧
          IsSmoothMap T.bundle.totalManifold A.quotient.bundle.totalManifold
            (fun q => ⟨q.proj, (e q.proj).symm q.snd⟩) := by
  letI := A.ambientRealization.space.topology
  letI := A.pullback.space.topology
  letI := A.quotient.topology
  obtain ⟨E, hE⟩ := JointGeometry.Smooth.euclideanAtlasExists N
  have h := smooth_scaledVector B E hE
  obtain ⟨TE⟩ := SmoothManifolds.TangentBundle.exists_bundle E
  obtain ⟨RE⟩ := SmoothManifolds.BundleOperations.exists_tangentRealization E TE
  let C (y : OpenDisk n N) :=
    TE.fiberCoordinates.equiv (euclideanChart N) hE (scaledVector y) (mem_univ _)
  have hC (y : OpenDisk n N) :
      IsChartCoordinates E (scaledVector y) (euclideanChart N) (C y) :=
    TE.fiberCoordinates.isCoordinates _ hE _ (mem_univ _)
  let D (z : openZero n N) := (C z.val).toLinearMap.comp
      (differentialValue B.total E scaledVector h z.val)
  have hR (z : openZero n N) : (D z).range = plane (zeroProjector z) :=
    normal_coordinate_range B E hE h z (C z.val) (hC z.val)
  have hK (z : openZero n N) : (A.differential z).range = (D z).ker := by
    have hA : A.differential z =
        differentialValue B.zero B.total Subtype.val B.zero_embedding.1 z :=
      (SmoothManifolds.differential_exists B.zero B.total Subtype.val B.zero_embedding.1 z).unique
        (A.isDifferential z) (Geo06.TangentDifferential.differential_spec
          B.zero B.total Subtype.val B.zero_embedding.1 z)
    have hle : LinearMap.range (A.differential z) ≤ (D z).ker := by
      intro v hv
      have hz := differential_scaledVector_annihilates B E h z (hA ▸ hv)
      refine LinearMap.mem_ker.mpr ?_
      change C z.val (differentialValue B.total E ParameterSpecs.scaledVector h z.val v) = 0
      rw [LinearMap.mem_ker.mp hz]
      exact (C z.val).map_zero
    have hd := (Geo06.TangentDerivations.tangent_dimension B.total z.val).2
    have hdim : Module.finrank ℝ (A.differential z).range = n * (N - n) := by
      rw [hA]
      exact zero_inclusion_rank B z
    have hrank : Module.finrank ℝ (D z).range = n :=
      (congrArg (fun s : Submodule ℝ (Euclidean N) => Module.finrank ℝ s) (hR z)).trans
        (planeRank (zeroProjector z))
    let U := pointDerivations (germEvaluation B.total z.val)
    exact @eq_kernel_of_rank U (Euclidean N) U.addCommGroup U.module
      (Geo06.TangentDerivations.tangent_dimension B.total z.val).1 _ _
      (D z) (A.differential z).range hle n (n * (N - n)) hrank hdim
      (hd.trans (Nat.add_comm _ _))
  let e (z : openZero n N) : normalFiber A z ≃ₗ[ℝ] plane (zeroProjector z) :=
    ((Submodule.quotEquivOfEq _ _ (hK z)).trans (D z).quotKerEquivRange).trans
      (LinearEquiv.ofEq _ _ (hR z))
  have he (z : openZero n N) (v : TangentSpace B.total z.val) :
      (e z (Submodule.Quotient.mk v)).val = D z v := rfl
  obtain ⟨BT⟩ := Geo06.EmbeddedEuclideanTangent.exists_euclideanProductBundle B.total N
  obtain ⟨BZ⟩ := Geo06.EmbeddedEuclideanTangent.exists_euclideanProductBundle B.zero N
  letI := RE.space.topology
  letI := BT.space.topology
  letI := BZ.space.topology
  let AB := A.pullback.space.bundle
  let hAB := A.pullback.canonical_smooth
  have hBT := inclusion_smooth A.ambientRealization BT RE hE scaledVector h
  let g (q : TotalSpace (Euclidean (n * (N - n) + n))
      (fun z : openZero n N => TangentSpace B.total z.val)) :
      TotalSpace (Euclidean N) (fun _ : OpenDisk n N => Euclidean N) :=
    ⟨q.proj.val, D q.proj q.snd⟩
  have hg : IsSmoothMap AB.totalManifold BT.space.bundle.totalManifold g := fun q =>
    SmoothManifolds.manifoldContDiffAt_comp
      A.ambientRealization.space.bundle.totalManifold.smoothStructure.property.1.1
      (hAB q) (hBT ⟨q.proj.val, q.snd⟩)
  have hw : VectorSmooth AB.totalManifold.smoothStructure.val (fun q => D q.proj q.snd) := by
    intro q
    have hbase : (g q).proj ∈ BT.space.bundle.baseSet () := by rw [BT.domain]; exact mem_univ _
    have H := (SmoothManifolds.Frames.trivializationCoordinates_smoothAt BT.space.bundle () (g q)
      hbase).comp (g := g) BT.space.bundle.totalManifold.smoothStructure.property.1.1 (hg q)
    exact H.congr (Eventually.of_forall fun y =>
      BT.coordinates y.proj.val (D y.proj y.snd))
  have hsm : IsSmoothMap AB.totalManifold BZ.space.bundle.totalManifold
      (fun q => ⟨q.proj, D q.proj q.snd⟩) := by
    intro q
    exact SmoothManifolds.Frames.smoothAt_from_trivialization BZ.space.bundle
      AB.totalManifold.smoothStructure.property.1 () (BZ.domain.symm ▸ mem_univ q.proj)
      (AB.projection_smooth q) (hw q) (fun _ => rfl)
      (Eventually.of_forall fun y => BZ.coordinates y.proj _)
  let L (z : openZero n N) : normalFiber A z →ₗ[ℝ] Euclidean N :=
    (plane (zeroProjector z)).subtype.comp (e z).toLinearMap
  have hN := A.quotient.descent_smooth BZ.space.bundle L (by
    simpa only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.subtype_apply,
      quotientProjection, Submodule.mkQ_apply, he] using hsm)
  let P : SmoothBundleMorphism A.quotient.bundle BZ.space.bundle := ⟨L, hN⟩
  have hRange (z : openZero n N) : (P.linearMap z).range = plane (zeroProjector z) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact (e z v).property
    · intro v hv
      refine ⟨(e z).symm ⟨v, hv⟩, ?_⟩
      exact congrArg Subtype.val ((e z).apply_symm_apply ⟨v, hv⟩)
  have hRank (z : openZero n N) : Module.finrank ℝ (P.linearMap z).range = n :=
    (congrArg (fun p : Submodule ℝ (Euclidean N) => Module.finrank ℝ p) (hRange z)).trans
      (planeRank _)
  have hsub : IsSmoothSubbundle BZ.space.bundle n (fun z => plane (zeroProjector z)) := by
    simpa only [hRange] using (Geo06.ConstantRankBundleMorphisms.kernel_image_subbundles
      A.quotient.bundle BZ.space.bundle P n hRank).2.1
  obtain ⟨T, hT⟩ := (SmoothManifolds.MetricSplittings.subbundleCover
    BZ.space.bundle _ hsub).exists_induced_bundle
  letI := T.topology
  let I : SmoothBundleMorphism T.bundle BZ.space.bundle :=
    ⟨fun z => (plane (zeroProjector z)).subtype, hT⟩
  have hI (z : openZero n N) : Function.Injective (I.linearMap z) :=
    (plane (zeroProjector z)).injective_subtype
  have hforward := smooth_factor_through_inclusion A.quotient.bundle T.bundle BZ.space.bundle
    I P hI (fun z => (e z).toLinearMap) (fun _ _ => rfl)
  have hinverse := SmoothManifolds.MetricSplittings.inverse_smooth A.quotient.bundle T.bundle e
    hforward
  have hvector : VectorSmooth T.bundle.totalManifold.smoothStructure.val (fun q => q.snd.val) := by
    let incl (q : TotalSpace (Euclidean n) (fun z : openZero n N => plane (zeroProjector z))) :
        TotalSpace (Euclidean N) (fun _ : openZero n N => Euclidean N) :=
      ⟨q.proj, q.snd.val⟩
    intro q
    have hbase : (incl q).proj ∈ BZ.space.bundle.baseSet () := BZ.domain.symm ▸ mem_univ _
    have hv := (SmoothManifolds.Frames.trivializationCoordinates_smoothAt BZ.space.bundle ()
      (incl q) hbase).comp (g := incl) BZ.space.bundle.totalManifold.smoothStructure.property.1.1
      (hT q)
    exact hv.congr (Eventually.of_forall fun y => BZ.coordinates y.proj y.snd.val)
  have hP := morphism_isEmbedding T.bundle BZ.space.bundle I hI
  let TZ := TotalSpace (Euclidean n) (fun z : openZero n N => plane (zeroProjector z))
  let F : TZ → Tautological n (Fin N) :=
    fun q => ⟨(zeroProjector q.proj, q.snd.val), (memPlane _ _).mp q.snd.property⟩
  have hemb : IsEmbedding (fun q : TZ => (F q).val) := by
    have hprod := ((zeroProjectorHomeomorph n N).prodCongr
      (Homeomorph.refl (Euclidean N))).isEmbedding.comp
      ((euclideanProductHomeomorph BZ).isEmbedding.comp hP)
    convert hprod using 1
    funext q
    change (zeroProjector q.proj, q.snd.val) =
      (zeroProjectorHomeomorph n N).prodCongr (Homeomorph.refl (Euclidean N))
        (euclideanProductHomeomorph BZ ⟨q.proj, q.snd.val⟩)
    rw [euclideanProductHomeomorph_apply]
    rfl
  have hF : IsEmbedding F := (IsEmbedding.subtypeVal.of_comp_iff (f := F)).mp hemb
  have hsur : Function.Surjective F := by
    rintro ⟨⟨p, v⟩, hv⟩
    let z := zeroOfProjector p
    have hz : zeroProjector z = p := zeroProjector_zeroOfProjector p
    have hv' : v ∈ plane (zeroProjector z) := hz.symm ▸ (memPlane p v).mpr hv
    exact ⟨⟨z, ⟨v, hv'⟩⟩, Subtype.ext (Prod.ext hz rfl)⟩
  exact ⟨E, h, fun z => C z.val, fun z => hC z.val, T, e,
    hF.toHomeomorphOfSurjective hsur, he, (fun _ => rfl), hvector, hforward, hinverse⟩

end BundleCoordinates

end JointGeometry.RelativeTransverse
