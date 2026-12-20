import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularRadialGeometry
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.BoundaryRegularLevels
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.SubmanifoldRestrictions
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.DomainDefiningFunctions
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000

noncomputable section

namespace Geo0702.Euler.AngularRadialGeometry

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.BundleData
  SmoothManifolds.BundleMetricData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData
  SmoothManifolds.MapClassData SmoothManifolds.FiniteRegularityData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.ProductData SmoothManifolds.PartitionData SmoothManifolds.FrameData
open SmoothManifolds.BoundaryRegularLevelData (IsNaturalBoundaryStructure)
open P202.ConnectionData
open Specs.Geo0702.Euler.AngularForm Specs.Geo0702.Euler.Pfaffian
open Module Set Filter
open scoped Topology ContDiff

universe u v

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

theorem nonzeroSet_open (B : SmoothVectorBundle S r ι E) : IsOpen (nonzeroSet r E) := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨i, hi⟩ := B.covers z.proj
  let e := B.trivialization i
  have hzi : z ∈ e.source := by
    rwa [e.source_eq, Set.mem_preimage, B.trivialization_baseSet i]
  have hcoord (w : Bundle.TotalSpace (Euclidean r) E) (hw : w ∈ e.source) :
      (e w).2 = 0 ↔ w.snd = 0 := by
    have hw' : w.proj ∈ B.baseSet i := by
      rwa [e.source_eq, Set.mem_preimage, B.trivialization_baseSet i] at hw
    let L := B.fiberCoordinates i w.proj hw'
    change L w.snd = 0 ↔ w.snd = 0
    exact map_eq_zero_iff _ L.injective
  have hne : (e z).2 ≠ 0 := mt (hcoord z hzi).mp hz
  have hsrc := e.open_source.mem_nhds hzi
  have hc : ContinuousAt (fun w => (e w).2) z :=
    continuous_snd.continuousAt.comp (e.continuousOn.continuousAt hsrc)
  have hn := hc.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds hne)
  filter_upwards [hsrc, hn] with w hw h
  exact mt (hcoord w hw).mpr h

theorem projection_smooth (B : SmoothVectorBundle S r ι E) (hU : IsOpen (nonzeroSet r E)) :
    IsSmoothMap (frameDomainValue B.totalManifold (nonzeroSet r E) hU).manifold
      S (projection (r := r) (E := E)) := by
  let O := frameDomainValue B.totalManifold (nonzeroSet r E) hU
  exact SmoothManifolds.manifoldContDiff_comp _ _ _ _
    B.totalManifold.smoothStructure.property.1.1 Subtype.val Bundle.TotalSpace.proj
    O.smooth_inclusion B.projection_smooth

theorem radialProjection_on_sphere (g : SmoothFiberMetric B) (z : SphereBundle g) :
    radialProjection g z.val = z := by
  apply Subtype.ext
  apply Subtype.ext
  have h : normalizedVector g z.val = z.val.val.snd := by
    simp [normalizedVector, z.property]
  change (⟨z.val.val.proj, normalizedVector g z.val⟩ : Bundle.TotalSpace (Euclidean r) E) = z.val.val
  rw [h]

section PullbackMetric

open Geo0702.FrameData (BundleOrientation)
open SmoothManifolds.BundleOperationsData (PullbackBundle)

variable {l : ℕ} {b : ModelKind} {N : Type u} [TopologicalSpace N]
  {T : SmoothManifold l b N} {f : N → M}

private theorem pullback_trivialization_symm (P : PullbackBundle B T f)
    (i : ι) (q : N) (hq : f q ∈ B.baseSet i) (w : Euclidean r) :
    letI := P.space.topology
    (P.space.bundle.trivialization i).symm q w = (B.trivialization i).symm (f q) w := by
  let := P.space.topology
  have hbase : q ∈ P.space.bundle.baseSet i := by
    rw [P.baseSet]
    exact hq
  let L := P.space.bundle.fiberCoordinates i q hbase
  let K := B.fiberCoordinates i (f q) hq
  have hLK (v : E (f q)) : L v = K v := P.coordinates i q hq v
  change L.symm w = K.symm w
  apply L.injective
  rw [L.apply_symm_apply, hLK, K.apply_symm_apply]

/-- The pullback pairing in the original fibers, with smoothness in the
prescribed pullback trivializations. -/
def pullbackMetric (hf : IsSmoothMap T S f) (P : PullbackBundle B T f)
    (g : SmoothFiberMetric B) : letI := P.space.topology; SmoothFiberMetric P.space.bundle := by
  letI := P.space.topology
  refine ⟨fun q => g.form (f q), fun q => g.symmetric (f q), fun q => g.positive (f q), ?_⟩
  intro i j k q hq
  have hb : f q ∈ B.baseSet i := by rwa [P.baseSet] at hq
  have hbase : IsOpen (B.baseSet i) :=
    B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
  have h₀ : VectorSmoothAt S.smoothStructure.val
      (fun p => g.form p ((B.trivialization i).symm p (Pi.single j 1))
        ((B.trivialization i).symm p (Pi.single k 1))) (f q) :=
    g.smooth i j k (f q) hb
  have h := h₀.comp S.smoothStructure.property.1.1 (hf q)
  apply h.congr
  filter_upwards [(hf q).1.preimage_mem_nhds (hbase.mem_nhds hb)] with z hz
  change g.form (f z) ((B.trivialization i).symm (f z) (Pi.single j 1))
      ((B.trivialization i).symm (f z) (Pi.single k 1)) =
    g.form (f z) ((P.space.bundle.trivialization i).symm z (Pi.single j 1))
      ((P.space.bundle.trivialization i).symm z (Pi.single k 1))
  rw [pullback_trivialization_symm P i z hz, pullback_trivialization_symm P i z hz]

end PullbackMetric

/-- The original tautological section of the projection pullback. -/
def tautologicalSection (hU : IsOpen (nonzeroSet r E))
    (P : SmoothManifolds.BundleOperationsData.PullbackBundle B (frameDomainValue B.totalManifold (nonzeroSet r E) hU).manifold
      (projection (r := r) (E := E))) :
    letI := P.space.topology; Section P.space.bundle := by
  letI := P.space.topology
  let O := frameDomainValue B.totalManifold (nonzeroSet r E) hU
  refine ⟨fun z => z.val.snd, ?_⟩
  intro z
  obtain ⟨i, hi⟩ := B.covers z.val.proj
  have hP : z ∈ P.space.bundle.baseSet i := by
    rw [P.baseSet]
    exact hi
  apply SmoothManifolds.SectionExtension.smoothAt_of_coordinates P.space.bundle i hP
  have hz := (SmoothManifolds.Frames.trivializationCoordinates_smoothAt B i z.val hi).comp
    B.totalManifold.smoothStructure.property.1.1 (O.smooth_inclusion z)
  refine hz.congr ?_
  have hbase : IsOpen (B.baseSet i) :=
    B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
  filter_upwards [((projection_smooth B hU z).1).preimage_mem_nhds (hbase.mem_nhds hi)]
    with w hw
  exact (P.coordinates i w hw w.val.snd).symm

open private smoothMetric_apply from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Frames

def metricPairing (g : SmoothFiberMetric B) (s t : Section B) : GlobalSmooth S := by
  refine ⟨fun p => g.form p (s.val p) (t.val p), ?_⟩
  apply (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr
  intro p
  obtain ⟨i, hi⟩ := B.covers p
  let q : Set.univ (α := M) := ⟨p, Set.mem_univ p⟩
  have coords (u : Section B) : VectorSmoothAt
      (openSubsetAtlas S.smoothStructure.val Set.univ isOpen_univ)
      (SmoothManifolds.Frames.sectionCoordinates B Set.univ i (fun z => u.val z.val)) q := by
    apply SmoothManifolds.Frames.sectionCoordinates_smoothAt B Set.univ isOpen_univ i _ q hi
    exact (SmoothManifolds.manifoldContDiff_restrict_open (⊤ : ℕ∞)
      S.smoothStructure.val B.totalManifold.smoothStructure.val
      (fun z => (⟨z, u.val z⟩ : Bundle.TotalSpace (Euclidean r) E))
      Set.univ isOpen_univ).mp (fun z _ => u.property z) q
  have hf := (smoothMetric_apply (g := g) hi (coords s) (coords t)).totalize isOpen_univ
  apply (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
  apply hf.congr
  exact Filter.Eventually.of_forall fun z => totalize_of_mem _ z (Set.mem_univ z)

/-- The squared length on the punctured total space as a smooth real function. -/
def puncturedSquaredNorm (g : SmoothFiberMetric B) (hU : IsOpen (nonzeroSet r E)) :
    GlobalSmooth (frameDomainValue B.totalManifold (nonzeroSet r E) hU).manifold :=
  let hp := projection_smooth B hU
  let P := P202.PullbackData.bundle B _ projection hp
  letI := P.space.topology
  let s := tautologicalSection hU P
  metricPairing (pullbackMetric hp P g) s s

theorem puncturedSquaredNorm_apply (g : SmoothFiberMetric B) (hU : IsOpen (nonzeroSet r E))
    (z : Punctured (r := r) (E := E)) :
    (puncturedSquaredNorm g hU).val z = g.form z.val.proj z.val.snd z.val.snd := rfl

/-- Rescale a nowhere-zero smooth section by its fibre norm. -/
def normalizedSection (g : SmoothFiberMetric B) (s : Section B)
    (hs : ∀ p, s.val p ≠ 0) : Section B :=
  let q := metricPairing g s s
  P202.Geometry.ConnectionForms.mulSection (S := S) (⟨fun p => (Real.sqrt (q.val p))⁻¹, by
    apply (SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mpr
    intro p
    apply (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mpr
    have hq : VectorSmoothAt S.smoothStructure.val q.val p :=
      (SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
        ((SmoothManifolds.mem_globalSmoothAlgebra_iff S _).mp q.property p)
    exact hq.postcompOn (h := fun x => (Real.sqrt x)⁻¹) (s := Set.Ioi 0)
      isOpen_Ioi (g.positive p _ (hs p)) (fun x hx =>
        ((Real.contDiffAt_sqrt (ne_of_gt hx)).inv (ne_of_gt (Real.sqrt_pos.2 hx))).contDiffWithinAt)⟩ :
    GlobalSmooth S) s

theorem normalizedSection_apply (g : SmoothFiberMetric B) (s : Section B)
    (hs : ∀ p, s.val p ≠ 0) (p : M) :
    (normalizedSection g s hs).val p =
      (Real.sqrt (g.form p (s.val p) (s.val p)))⁻¹ • s.val p := rfl

/-- Normalization of the tautological section is smooth as a map to the
original total space. -/
theorem radialProjection_totalSpace_smooth (g : SmoothFiberMetric B)
    (hU : IsOpen (nonzeroSet r E)) :
    IsSmoothMap (frameDomainValue B.totalManifold (nonzeroSet r E) hU).manifold
      B.totalManifold (fun z => (radialProjection g z).val.val) := by
  let T := (frameDomainValue B.totalManifold (nonzeroSet r E) hU).manifold
  let hp := projection_smooth B hU
  let P := P202.PullbackData.bundle B T projection hp
  let := P.space.topology
  let s := tautologicalSection hU P
  let t := normalizedSection (pullbackMetric hp P g) s (fun z => z.property)
  exact SmoothManifolds.manifoldContDiff_comp _ _ _ _
    P.space.bundle.totalManifold.smoothStructure.property.1.1
    (fun z => (⟨z, t.val z⟩ : Bundle.TotalSpace (Euclidean r) (fun z => E (projection z))))
    (fun q => (⟨projection q.proj, q.snd⟩ : Bundle.TotalSpace (Euclidean r) E))
    (fun z => t.property z) P.canonical_smooth

/-- The radial map stays in the punctured total space. Its smoothness there
uses the chart restrictions of that open set. -/
theorem radialProjection_punctured_smooth (g : SmoothFiberMetric B)
    (hU : IsOpen (nonzeroSet r E)) :
    let T := (frameDomainValue B.totalManifold (nonzeroSet r E) hU).manifold
    IsSmoothMap T T (fun z => (radialProjection g z).val) := by
  let U : TopologicalSpace.Opens (Bundle.TotalSpace (Euclidean r) E) := ⟨_, hU⟩
  let O := frameDomainValue B.totalManifold U U.isOpen
  let T := O.manifold
  let f (z : U) : U := (radialProjection g z).val
  let F (z : U) : Bundle.TotalSpace (Euclidean r) E := (f z).val
  have hF : IsSmoothMap T B.totalManifold F := radialProjection_totalSpace_smooth g hU
  change IsSmoothMap T T f
  intro z
  obtain ⟨c, hc, hz⟩ := T.smoothStructure.property.1.1 z
  obtain ⟨d, hd, hfz⟩ := B.totalManifold.smoothStructure.property.1.1 (F z)
  let dU := d.subtypeRestr (s := U) ⟨f z⟩
  apply (SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    T.smoothStructure.property.1 T.smoothStructure.property.1 f z).mpr
  have hdU : dU ∈ T.smoothStructure.val := by
    change dU ∈ O.manifold.smoothStructure.val
    rw [O.induced]
    apply SmoothManifolds.subset_maximalExtension (SmoothManifolds.openSubsetAtlas_isContDiffAtlas
      (⊤ : ℕ∞) _ B.totalManifold.smoothStructure.property.1 U U.isOpen)
    exact ⟨⟨f z⟩, d, hd, rfl⟩
  refine ⟨?_, c, hc, dU, hdU, hz, ?_, ?_⟩
  · have hcont : Continuous F := continuous_iff_continuousAt.mpr (fun q => (hF q).1)
    exact (hcont.subtype_mk (fun q => (f q).property)).continuousAt
  · simpa [dU, F] using hfz
  · exact (hF z).2 c hc d hd hz hfz

/-- For the embedded smooth structure of the unit level, the same radial
map is smooth with codomain on that level. -/
theorem radialProjection_smooth_of_embedding (g : SmoothFiberMetric B)
    (hU : IsOpen (nonzeroSet r E)) :
    let T := (frameDomainValue B.totalManifold (nonzeroSet r E) hU).manifold
    ∀ {l : ℕ} {b : ModelKind} (Q : SmoothManifold l b (SphereBundle g)),
      SmoothManifolds.MapClassData.IsSmoothEmbedding Q T Subtype.val →
      IsSmoothMap T Q (radialProjection g) := by
  intro T l b Q hQ
  exact SmoothManifolds.SubmanifoldRestrictions.restrict_embedded_target T T _ _ Q
    (fun z => (radialProjection g z).val) (fun z => (radialProjection g z).property)
    hQ (radialProjection_punctured_smooth g hU)

/-- Scaling in the same original fibre gives a two-sided radial curve. -/
private def radialCurve (z : Punctured (r := r) (E := E)) (t : ℝ) :
    Punctured (r := r) (E := E) :=
  ⟨⟨z.val.proj, Real.exp t • z.val.snd⟩, smul_ne_zero (Real.exp_pos t).ne' z.property⟩

omit [TopologicalSpace M] [TopologicalSpace (Bundle.TotalSpace (Euclidean r) E)] in
private theorem radialCurve_zero (z : Punctured (r := r) (E := E)) :
    radialCurve z 0 = z := by
  apply Subtype.ext
  change (⟨z.val.proj, Real.exp 0 • z.val.snd⟩ : Bundle.TotalSpace (Euclidean r) E) = z.val
  rw [Real.exp_zero, one_smul]

private theorem radialCurve_hasVelocity (hU : IsOpen (nonzeroSet r E))
    (z : Punctured (r := r) (E := E)) :
    let T := (frameDomainValue B.totalManifold (nonzeroSet r E) hU).manifold
    ∃ v : TangentSpace T z, CurveRepresentsDerivation T z .twoSided (radialCurve z) v := by
  let U : TopologicalSpace.Opens (Bundle.TotalSpace (Euclidean r) E) := ⟨_, hU⟩
  let O := frameDomainValue B.totalManifold U U.isOpen
  let T := O.manifold
  change ∃ v : TangentSpace T z, CurveRepresentsDerivation T z .twoSided (radialCurve z) v
  obtain ⟨c, hc, hz⟩ := S.smoothStructure.property.1.1 z.val.proj
  obtain ⟨i, hi⟩ := B.covers z.val.proj
  let e := bundleChart B.coordinates (B.trivialization i) c
  have hi' : z.val.proj ∈ (B.trivialization i).baseSet := by
    rwa [B.trivialization_baseSet]
  let d := e.subtypeRestr (s := U) ⟨z⟩
  have hd : d ∈ T.smoothStructure.val := by
    change d ∈ O.manifold.smoothStructure.val
    rw [O.induced]
    apply SmoothManifolds.subset_maximalExtension (SmoothManifolds.openSubsetAtlas_isContDiffAtlas
      (⊤ : ℕ∞) _ B.totalManifold.smoothStructure.property.1 U U.isOpen)
    exact ⟨⟨z⟩, e, B.chart_mem i c hc, rfl⟩
  have hsrc (t : ℝ) : (radialCurve z t).val ∈ e.source :=
    (mem_bundleChart_source _ _ _ _).mpr ⟨hi', hz⟩
  have hds (t : ℝ) : radialCurve z t ∈ d.source := by
    simpa [d] using hsrc t
  let k := B.fiberCoordinates i z.val.proj hi
  let A : ℝ → Euclidean (n+r) :=
    fun t => B.coordinates.linearEquiv ((c z.val.proj).val, Real.exp t • k z.val.snd)
  have hA (t : ℝ) : (d (radialCurve z t)).val = A t := by
    change (e (radialCurve z t).val).val = A t
    rw [show e = bundleChart B.coordinates (B.trivialization i) c from rfl,
      bundleChart_val B.coordinates (B.trivialization i) c (radialCurve z t).val hi']
    congr 1
    apply Prod.ext
    · rfl
    · exact k.map_smul _ _
  have hAs : ContDiff ℝ (⊤ : ℕ∞) A := by
    apply B.coordinates.linearEquiv.contDiff.comp
    exact contDiff_const.prodMk (Real.contDiff_exp.smul contDiff_const)
  have hDc : ContinuousAt (fun t => d (radialCurve z t)) 0 := by
    apply tendsto_subtype_rng.mpr
    simpa only [hA] using (show Tendsto A (𝓝 (0 : ℝ)) (𝓝 (A 0)) from hAs.continuous.continuousAt)
  have hcont : ContinuousAt (radialCurve z) 0 := by
    have houter : ContinuousAt d.symm (d (radialCurve z 0)) :=
      d.symm.continuousAt (d.map_source (hds 0))
    have h := (show Tendsto d.symm (𝓝 (d (radialCurve z 0)))
      (𝓝 (d.symm (d (radialCurve z 0)))) from houter).comp hDc
    rw [d.left_inv (hds 0)] at h
    exact h.congr' (Eventually.of_forall fun t => d.left_inv (hds t))
  have hcurve : CurveSmoothAt T z .twoSided (radialCurve z) := by
    refine ⟨radialCurve_zero z, hcont.continuousWithinAt, ?_⟩
    intro d' hd' hz'
    have hdz : z ∈ d.source := radialCurve_zero z ▸ hds 0
    obtain ⟨V, hV, hzV, F, hF, heq⟩ :=
      SmoothManifolds.chartContDiffAt_of_compatible
        (T.smoothStructure.property.1.2 d hd d' hd') hdz hz'
    have hct : Tendsto (radialCurve z) (𝓝 (0 : ℝ)) (𝓝 z) := by
      change Tendsto (radialCurve z) (𝓝 (0 : ℝ)) (𝓝 (radialCurve z 0)) at hcont
      rwa [radialCurve_zero] at hcont
    refine ⟨A ⁻¹' V, hV.preimage hAs.continuous, ?_, F ∘ A,
      hF.comp hAs.contDiffOn (fun _ ht => ht), ?_⟩
    · change A 0 ∈ V
      rw [← hA, radialCurve_zero]
      exact hzV
    · simpa only [curveParameterSet, nhdsWithin_univ, Function.comp_def, id_eq, hA] using
        (heq.comp_tendsto hct).symm
  obtain ⟨v, hv, _⟩ := SmoothManifolds.exists_curve_derivation_of_chart T z d hd
    (radialCurve_zero z ▸ hds 0) .twoSided (radialCurve z) hcurve (deriv A 0) (by
      simpa only [hA] using ((hAs.differentiable (by simp)) 0).hasDerivAt.hasDerivWithinAt)
  exact ⟨v, hv⟩

/-- A two-sided curve through a boundary point has its velocity in the
image of the boundary tangent space. -/
private theorem twoSided_velocity_mem_boundary {d : ℕ} {b : ModelKind}
    {N : Type u} [TopologicalSpace N] (T : SmoothManifold d b N)
    (F : SmoothManifold (d-1) .euclidean (intrinsicBoundary T))
    (hF : IsNaturalBoundaryStructure T F) (z : intrinsicBoundary T)
    (I : TangentSpace F z →ₗ[ℝ] TangentSpace T z.val)
    (hI : IsDifferential F T Subtype.val z I) (c : ℝ → N)
    (v : TangentSpace T z.val) (hv : CurveRepresentsDerivation T z.val .twoSided c v) :
    v ∈ LinearMap.range I := by
  cases d with
  | zero => exact ((Set.ext_iff.mp (SmoothManifolds.intrinsicBoundary_zero T) z.val).mp z.property).elim
  | succ d =>
    cases b with
    | euclidean =>
      exact ((Set.ext_iff.mp (SmoothManifolds.intrinsicBoundary_euclidean T) z.val).mp z.property).elim
    | halfSpace =>
      obtain ⟨e, he, hz⟩ := T.smoothStructure.property.1.1 z.val
      let C := SmoothManifolds.coordinateDerivationEquiv T z.val e he hz
      apply (SmoothManifolds.boundary_inclusion_image T F hF z e he hz I hI C
        (SmoothManifolds.coordinateDerivationEquiv_isChartCoordinates T z.val e he hz)).2 v |>.mpr
      exact SmoothManifolds.boundary_curve_velocity_sign T z e he hz .twoSided c v hv

open SmoothManifolds.RegularDomainData (realChart HasStandardRealChart)

/-- A nonzero derivative of a scalar germ implies regularity for the
ordinary real target. -/
private theorem scalar_submersion_of_nonzero {d : ℕ} {b : ModelKind}
    {N : Type u} [TopologicalSpace N] (T : SmoothManifold d b N)
    (R : SmoothManifold 1 .euclidean ℝ) (hR : HasStandardRealChart R)
    (f : N → ℝ) (hf : IsSmoothMap T R f) (z : N)
    (q : SmoothGerm T z) (hq : Germ.ofFun f = q.val)
    (v : TangentSpace T z) (hv : v.val q ≠ 0) : IsSubmersionAt T R f z := by
  obtain ⟨c, hc, hz⟩ := T.smoothStructure.property.1.1 z
  obtain ⟨H, hH⟩ := SmoothManifolds.exists_germChartExtension T z c hc hz q
  obtain ⟨⟨U, hU, hzU, hHU⟩, heq⟩ := hH
  let L : Euclidean d →L[ℝ] ℝ := fderiv ℝ H (c z).val
  have hL : L ≠ 0 := by
    intro h
    apply hv
    rw [SmoothManifolds.derivation_coordinate_formula T z c hc hz v q H
      ⟨⟨U, hU, hzU, hHU⟩, heq⟩]
    change ∑ i, v.val (SmoothManifolds.coordinateGerm T z c hc hz i) *
      L (Pi.single i 1) = 0
    simp [h]
  have hh : HasFDerivAt H L (c z).val :=
    ((hHU.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt
  let J : Euclidean d →L[ℝ] Euclidean 1 := ContinuousLinearMap.pi (fun _ => L)
  have hder : chartDerivative c realChart f z = J := by
    apply SmoothManifolds.FiniteRegularity.coordinateDerivative_eq c _ z hz
    refine ⟨fun x _ => H x, hasFDerivAt_pi.mpr (fun _ => hh), ?_⟩
    exact (Germ.coe_eq.mp (heq.trans hq.symm)).fun_comp (fun t => fun _ : Fin 1 => t)
  have hsurj : Function.Surjective J := by
    obtain ⟨w, hw⟩ : ∃ x, L x ≠ 0 := by
      by_contra! h
      exact hL (ContinuousLinearMap.ext h)
    intro y
    refine ⟨(y 0 / L w) • w, ?_⟩
    funext i
    change L ((y 0 / L w) • w) = y i
    rw [Fin.eq_zero i, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
  have hf₁ := SmoothManifolds.manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ f (by simp) hf
  apply (SmoothManifolds.MapClasses.chart_invariants T R f hf₁ z c realChart hc hR hz
    (mem_univ _)).2.2.mpr
  rw [hder]
  exact hsurj

private theorem puncturedSquaredNorm_radial_derivative (g : SmoothFiberMetric B)
    (hU : IsOpen (nonzeroSet r E)) (z : Punctured (r := r) (E := E))
    (hz : (puncturedSquaredNorm g hU).val z = 1) :
    HasDerivAt ((puncturedSquaredNorm g hU).val ∘ radialCurve z) 2 0 := by
  have heq : (puncturedSquaredNorm g hU).val ∘ radialCurve z =
      fun t => (Real.exp t)^2 := by
    funext t
    simp only [Function.comp_apply, puncturedSquaredNorm_apply,
      radialCurve, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [puncturedSquaredNorm_apply] at hz
    rw [hz, mul_one, pow_two]
  rw [heq]
  have hd := (Real.hasDerivAt_exp 0).pow 2
  change HasDerivAt (fun t : ℝ => Real.exp t ^ 2)
    ((2 : ℝ) * Real.exp 0 ^ (2 - 1) * Real.exp 0) 0 at hd
  simpa using hd

private theorem puncturedSquaredNorm_regular (g : SmoothFiberMetric B)
    (hU : IsOpen (nonzeroSet r E)) (R : SmoothManifold 1 .euclidean ℝ)
    (hR : HasStandardRealChart R) :
    let T := (frameDomainValue B.totalManifold (nonzeroSet r E) hU).manifold
    let f := (puncturedSquaredNorm g hU).val
    ∀ (_h : IsSmoothMap T R f)
      (F : SmoothManifold (n+r-1) .euclidean (intrinsicBoundary T))
      (_hF : IsNaturalBoundaryStructure T F),
    IsRegularValue T R f 1 ∧ IsRegularValue F R (fun z => f z.val) 1 := by
  intro T f hf F hF
  have hrad (z : Punctured (r := r) (E := E)) (hz : f z = 1) :
      ∃ v : TangentSpace T z, CurveRepresentsDerivation T z .twoSided (radialCurve z) v ∧
        v.val (SmoothManifolds.globalToGerm T z (puncturedSquaredNorm g hU)) = 2 := by
    obtain ⟨v, hv⟩ := radialCurve_hasVelocity (B := B) hU z
    refine ⟨v, hv, ?_⟩
    have hd := hv.2 (SmoothManifolds.globalToGerm T z (puncturedSquaredNorm g hU)) f rfl
    exact (hasDerivWithinAt_univ.mp hd).unique (puncturedSquaredNorm_radial_derivative g hU z hz)
  constructor
  · intro z hz
    obtain ⟨v, _, hv⟩ := hrad z hz
    exact scalar_submersion_of_nonzero T R hR f hf z _ rfl v (by rw [hv]; norm_num)
  · intro z hz
    let fB := fun q : intrinsicBoundary T => f q.val
    have hfB : IsSmoothMap F R fB := SmoothManifolds.manifoldContDiff_comp _ _ _ _
      T.smoothStructure.property.1.1 Subtype.val f hF.1 hf
    obtain ⟨v, hv, hvalue⟩ := hrad z.val hz
    obtain ⟨I, hI, _⟩ := SmoothManifolds.differential_exists F T Subtype.val hF.1 z
    obtain ⟨w, hw⟩ := twoSided_velocity_mem_boundary T F hF z I hI (radialCurve z.val) v hv
    let q : SmoothGerm F z := ⟨Germ.ofFun fB, (SmoothManifolds.mem_smoothGermAlgebra_iff F z _).mpr
      ⟨fB, (SmoothManifolds.DomainDefiningFunctions.scalarSmooth_iff F R hR fB).mpr hfB z, rfl⟩⟩
    apply scalar_submersion_of_nonzero F R hR fB hfB z q rfl w
    rw [← hI w (SmoothManifolds.globalToGerm T z (puncturedSquaredNorm g hU)) q f rfl rfl,
      hw, hvalue]
    norm_num

theorem normalizedSection_isUnit (g : SmoothFiberMetric B) (s : Section B)
    (hs : ∀ p, s.val p ≠ 0) (p : M) :
    g.form p ((normalizedSection g s hs).val p) ((normalizedSection g s hs).val p) = 1 := by
  let q := g.form p (s.val p) (s.val p)
  have hq : 0 < q := g.positive p _ (hs p)
  let t := Real.sqrt q
  have ht : t ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hq)
  have htq : t^2 = q := Real.sq_sqrt hq.le
  rw [normalizedSection_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  change t⁻¹ * (t⁻¹ * q) = 1
  rw [← htq]
  field_simp

/-- On a boundaryless ambient manifold the embedded level can also be
described by half-space charts whose images lie in the model interior. -/
private theorem embedding_with_halfSpace_model {d k : ℕ} {b : ModelKind}
    {N : Type u} [TopologicalSpace N] (T : SmoothManifold d b N) (U : Set N)
    (Q : SmoothManifold k b U) (hQ : IsSmoothEmbedding Q T Subtype.val) (hb : b = .euclidean) :
    ∃ R : SmoothManifold k .halfSpace U, IsSmoothEmbedding R T Subtype.val := by
  subst b
  obtain ⟨R, hR, _⟩ :=
    SmoothManifolds.BoundaryRegularLevels.manifold_of_local_coordinate_retractions
      (a := .halfSpace) T U (k := k) (by
        intro z
        obtain ⟨c, hc, hz⟩ := Q.smoothStructure.property.1.1 z
        refine ⟨.euclidean, Or.inl rfl, c, hz, ?_, ?_⟩
        · intro w hw
          obtain ⟨e, he, hwe⟩ := T.smoothStructure.property.1.1 w.val
          exact ⟨e, he, hwe, (hQ.1 w).2 c hc e he hw hwe,
            SmoothManifolds.SubmanifoldRestrictions.immersion_coordinate_recovery
              Q T Subtype.val hQ.1 hQ.2.2.1 w c e hc he hw hwe⟩
        · intro w _
          rw [SmoothManifolds.intrinsicBoundary_euclidean T]
          simp [modelFace])
  exact ⟨R, hR⟩

private theorem sphereBundleEmbedding {m : ℕ}
    {E : M → Type u} [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric B) (hU : IsOpen (nonzeroSet (2*m) E)) :
    let T := (frameDomainValue B.totalManifold (nonzeroSet (2*m) E) hU).manifold
    ∃ Q : SmoothManifold (n+(2*m-1)) a (SphereBundle g), IsSmoothEmbedding Q T Subtype.val := by
  intro T
  obtain ⟨R, hR⟩ := SmoothManifolds.RegularDomains.standard_real_structure
  let q := puncturedSquaredNorm g hU
  have hq : IsSmoothMap T R q.val :=
    (SmoothManifolds.DomainDefiningFunctions.scalarSmooth_iff T R hR q.val).mp
      ((SmoothManifolds.mem_globalSmoothAlgebra_iff T _).mp q.property)
  obtain ⟨F, hF⟩ := SmoothManifolds.BoundaryRegularLevels.natural_boundary_exists T
  obtain ⟨hr, hrF⟩ := puncturedSquaredNorm_regular g hU R hR hq F hF
  obtain ⟨Q, hQ, _, _⟩ := SmoothManifolds.BoundaryRegularLevels.regular_fiber_structure
    T R q.val F hF (SmoothManifolds.intrinsicBoundary_euclidean R) hq 1 hr hrF
  have hd : n + 2*m - 1 = n + (2*m-1) := by omega
  have hDim : ∃ Q' : SmoothManifold (n+(2*m-1)) (productKind n a (2*m) .euclidean)
      (SphereBundle g), IsSmoothEmbedding Q' T Subtype.val := by
    change ∃ Q' : SmoothManifold (n+(2*m-1)) (productKind n a (2*m) .euclidean)
      (q.val ⁻¹' ({1} : Set ℝ)), IsSmoothEmbedding Q' T Subtype.val
    rw [← hd]
    exact ⟨Q, hQ⟩
  cases a with
  | euclidean =>
    simpa [productKind] using hDim
  | halfSpace =>
    by_cases hn : 0 < n
    · have hk : productKind n .halfSpace (2*m) .euclidean = .halfSpace := by
        simp [productKind, hn]
      exact Eq.mp (congrArg (fun kind =>
        ∃ Q' : SmoothManifold (n+(2*m-1)) kind (SphereBundle g),
          IsSmoothEmbedding Q' T Subtype.val) hk) hDim
    · have hk : productKind n .halfSpace (2*m) .euclidean = .euclidean := by
        simp [productKind, hn]
      obtain ⟨Q', hQ'⟩ := hDim
      exact embedding_with_halfSpace_model T _ Q' hQ' hk

/-- The unit sphere of the original bundle, with its smooth inclusion and
smooth normalization from the punctured total space. -/
theorem sphereBundleGeometry :
    Specs.Geo0702.Euler.AngularRadialGeometry.SphereBundleGeometry.{u,v} := by
  intro n m a M _ S ι E _ _ _ B hm g hU
  obtain ⟨Q, hQ⟩ := sphereBundleEmbedding hm g hU
  exact ⟨Q, hQ, radialProjection_smooth_of_embedding g hU Q hQ⟩

end Geo0702.Euler.AngularRadialGeometry
