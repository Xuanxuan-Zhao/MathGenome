import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_ZeroLocus_NormalGeometry
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransversePreimage
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleOperations
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.TubularUniqueness
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Batteries.Tactic.OpenPrivate

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace JointGeometry.ZeroLocus_NormalGeometry

open CategoryTheory
open JointGeometry.ZeroLocus.Specs (graph zeros zeroPair sectionPairMap IsTransverse)
open Geo0702.ThomData.Spec (RealBundleAtlas bundlePair)
open JointGeometry.ThomIso.Specs (punctured_open)
open SmoothManifolds.ModelData (Euclidean)
open SmoothManifolds.TangentData (TangentSpace)
open Bundle (TotalSpace)

universe u v w

variable {M : Type u} [TopologicalSpace M] {r : ℕ} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]

theorem isClosed_zeros (A : RealBundleAtlas r ι E) (s : ∀ p, E p)
    (hs : Continuous (graph (r := r) s)) : IsClosed (zeros s) := by
  rw [← isOpen_compl_iff]
  have heq : (zeros s)ᶜ = graph (r := r) s ⁻¹' (bundlePair A).subspace := by
    ext p
    exact (JointGeometry.ThomIso.Specs.mem_punctured A (graph s p)).symm
  exact heq ▸ (punctured_open A).preimage hs

section BundleInverse

open JointGeometry.Smooth (Manifold IsSmoothMap)
open SmoothManifolds (ModelKind)
open SmoothManifolds.BundleData (SmoothVectorBundle)
open SmoothManifolds.ConstantRankData (SmoothBundleMorphism)
open SmoothManifolds.ConstantRankBundles (morphismMatrix morphismMatrix_apply morphismMatrix_smoothAt)
open SmoothManifolds.Frames (trivializationCoordinates_smoothAt smoothAt_from_trivialization)
open SmoothManifolds.FrameData

variable {X : Type u} [TopologicalSpace X] {d b c : ℕ} {k : ModelKind}
  {U : Manifold d k X} {I : Type v} {J : Type w}
  {V W : X → Type u} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [TopologicalSpace (TotalSpace (Euclidean b) V)]
  [TopologicalSpace (TotalSpace (Euclidean c) W)]

/-- For a smooth family of linear equivalences, its inverse acts smoothly on
the total spaces. In local trivializations this is smooth operator inversion. -/
private theorem smooth_bundle_inverse (B : SmoothVectorBundle U b I V)
    (C : SmoothVectorBundle U c J W) (e : ∀ x, V x ≃ₗ[ℝ] W x)
    (he : IsSmoothMap B.totalManifold C.totalManifold
      (fun q => ⟨q.proj, e q.proj q.snd⟩)) :
    IsSmoothMap C.totalManifold B.totalManifold
      (fun q => ⟨q.proj, (e q.proj).symm q.snd⟩) := by
  intro q
  let A : SmoothBundleMorphism B C := ⟨fun x => (e x).toLinearMap, he⟩
  obtain ⟨i, hi⟩ := B.covers q.proj
  obtain ⟨j, hj⟩ := C.covers q.proj
  let G := morphismMatrix B C A i j
  have hG := morphismMatrix_smoothAt B C A i j q.proj hi hj
  have hg (x : X) (hx : x ∈ B.baseSet i) (hy : x ∈ C.baseSet j) :
      (G x).IsInvertible := by
    let L := ((B.fiberCoordinates i x hx).symm.trans (e x)).trans
      (C.fiberCoordinates j x hy)
    have hL : G x = L.toContinuousLinearEquiv.toContinuousLinearMap := by
      apply ContinuousLinearMap.ext
      intro v
      exact morphismMatrix_apply B C A i j x hx hy v
    rw [hL]
    exact ContinuousLinearMap.isInvertible_equiv
  have hv := ((hG.inverse (hg _ hi hj)).comp U.smoothStructure.property.1.1
    (C.projection_smooth q)).clm_apply (trivializationCoordinates_smoothAt C j q hj)
  apply smoothAt_from_trivialization B C.totalManifold.smoothStructure.property.1
    i hi (C.projection_smooth q) hv (fun _ => rfl)
  have hopenB : IsOpen (B.baseSet i) := B.trivialization_baseSet i ▸
    (B.trivialization i).open_baseSet
  have hopenC : IsOpen (C.baseSet j) := C.trivialization_baseSet j ▸
    (C.trivialization j).open_baseSet
  filter_upwards [(C.projection_smooth q).1.preimage_mem_nhds (hopenB.mem_nhds hi),
    (C.projection_smooth q).1.preimage_mem_nhds (hopenC.mem_nhds hj)] with z hzB hzC
  change B.fiberCoordinates i z.proj hzB ((e z.proj).symm z.snd) =
    (G z.proj).inverse (C.fiberCoordinates j z.proj hzC z.snd)
  apply (hg z.proj hzB hzC).injective
  rw [(hg z.proj hzB hzC).self_apply_inverse, morphismMatrix_apply B C A i j z.proj hzB hzC,
    LinearEquiv.symm_apply_apply]
  simp [A]

end BundleInverse

section Smooth

open JointGeometry.Smooth (Manifold IsSmoothMap IsSmoothEmbedding IsClosedManifold boundary)
open SmoothManifolds (ModelKind)
open SmoothManifolds.BundleData (SmoothVectorBundle)
open SmoothManifolds (tangent_dimension differential_exists differential_comp differential_id
  differential_diffeomorph manifoldContDiff_id manifoldContDiff_comp intrinsicBoundary_iff_chart
  mem_modelFace_iff_not_mem_interior)
open SmoothManifolds.BoundaryData (intrinsicBoundary)
open SmoothManifolds.ProductData (productKind)
open SmoothManifolds.BundleData (bundleChart)
open SmoothManifolds.BundleData (mem_bundleChart_source bundleChart_val)
open SmoothManifolds.ModelData (modelSet)
open Set
open SmoothManifolds.DifferentialData (IsDifferential)

variable {n : ℕ} {a : ModelKind} {S : Manifold n a M}

/-- A smooth section is an embedding since the bundle projection is a
smooth left inverse. -/
theorem section_isSmoothEmbedding (B : SmoothVectorBundle S r ι E) (s : ∀ p, E p)
    (hs : IsSmoothMap S B.totalManifold (graph s)) :
    IsSmoothEmbedding S B.totalManifold (graph s) := by
  let π : TotalSpace (Euclidean r) E → M := TotalSpace.proj
  have hleft : Function.LeftInverse π (graph s) := fun p => rfl
  have he := hleft.isEmbedding
    (continuous_iff_continuousAt.mpr fun q => (B.projection_smooth q).1)
    (continuous_iff_continuousAt.mpr fun p => (hs p).1)
  refine ⟨hs, hleft.injective, ?_, ⟨he.toHomeomorph, fun _ => rfl⟩⟩
  intro p
  obtain ⟨L, hL, _⟩ := differential_exists S B.totalManifold _ hs p
  obtain ⟨K, hK, _⟩ := differential_exists B.totalManifold S π B.projection_smooth (graph s p)
  have hKL : IsDifferential S S id p (K.comp L) :=
    differential_comp S B.totalManifold S (graph s) π hs B.projection_smooth p L K hL hK
  obtain ⟨_, _, hu⟩ := differential_exists S S id
    (manifoldContDiff_id _ _ S.smoothStructure.property.1) p
  have hcomp : K.comp L = LinearMap.id :=
    (hu _ hKL).trans (hu _ (differential_id S p)).symm
  have hinj : Function.Injective L := by
    intro v w heq
    have h := congrArg K heq
    change (K.comp L) v = (K.comp L) w at h
    rw [hcomp] at h
    exact h
  exact (SmoothManifolds.MapClasses.smooth_tangent_invariants S B.totalManifold _ hs p L hL).2.1.mpr hinj

/-- An ordinary real bundle over a boundaryless manifold has a
boundaryless total space. This follows in each actual bundle chart. -/
theorem bundle_boundary_eq_empty (B : SmoothVectorBundle S r ι E)
    (hS : boundary S = ∅) : boundary B.totalManifold = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro q hq
  obtain ⟨c, hc, hqc⟩ := S.smoothStructure.property.1.1 q.proj
  obtain ⟨i, hi⟩ := B.covers q.proj
  let e := B.trivialization i
  have hie : q.proj ∈ e.baseSet := (B.trivialization_baseSet i).symm ▸ hi
  let d := bundleChart B.coordinates e c
  have hd : d ∈ B.totalManifold.smoothStructure.val := B.chart_mem i c hc
  have hqd : q ∈ d.source :=
    (mem_bundleChart_source _ _ _ _).mpr ⟨hie, hqc⟩
  have hbase : (c q.proj).val ∈ interior (modelSet n a) := by
    by_contra h
    have hb := (intrinsicBoundary_iff_chart S c hc q.proj hqc).2
      ((mem_modelFace_iff_not_mem_interior _).2 h)
    simp only [hS, Set.mem_empty_iff_false] at hb
  have hins : (d q).val ∈ interior (modelSet (n + r) (productKind n a r .euclidean)) := by
    let U := interior (modelSet n a) ×ˢ (Set.univ : Set (Euclidean r))
    have hU : IsOpen U := isOpen_interior.prod isOpen_univ
    let H := B.coordinates.linearEquiv.toHomeomorph
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (H.isOpenMap U hU |>.mem_nhds _)
    · rintro _ ⟨z, hz, rfl⟩
      exact (B.coordinates.mem_model z).2
        ⟨interior_subset hz.1, by simp [modelSet]⟩
    · exact ⟨((c q.proj).val, (e q).2), ⟨hbase, Set.mem_univ _⟩,
        (bundleChart_val B.coordinates e c q hie).symm⟩
  exact (mem_modelFace_iff_not_mem_interior (d q)).1
    ((intrinsicBoundary_iff_chart B.totalManifold d hd q hqd).1 hq) hins

private theorem tangentTransport_comp {k : ℕ} {b : ModelKind}
    {X : Type u} [TopologicalSpace X] (U : Manifold k b X)
    {x y z : X} (h : x = y) (g : y = z) :
    (JointGeometry.ZeroLocus.Specs.tangentTransport U g).toLinearMap.comp (JointGeometry.ZeroLocus.Specs.tangentTransport U h).toLinearMap =
      (JointGeometry.ZeroLocus.Specs.tangentTransport U (h.trans g)).toLinearMap := by
  subst y
  subst z
  rfl

private theorem tangentTransport_symm {k : ℕ} {b : ModelKind}
    {X : Type u} [TopologicalSpace X] (U : Manifold k b X)
    {x y : X} (h : x = y) :
    JointGeometry.ZeroLocus.Specs.tangentTransport U h.symm = (JointGeometry.ZeroLocus.Specs.tangentTransport U h).symm := by
  subst y
  rfl

private theorem differential_at_congr {k l : ℕ} {b c : ModelKind}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Manifold k b X) (V : Manifold l c Y) (f : X → Y) {x y : X} (h : x = y)
    (L : TangentSpace U y →ₗ[ℝ] TangentSpace V (f y))
    (hL : IsDifferential U V f y L) :
    IsDifferential U V f x
      (((JointGeometry.ZeroLocus.Specs.tangentTransport V (congrArg f h.symm)).toLinearMap.comp L).comp
        (JointGeometry.ZeroLocus.Specs.tangentTransport U h).toLinearMap) := by
  subst y
  simpa [JointGeometry.ZeroLocus.Specs.tangentTransport] using hL

private theorem differential_congr {k l : ℕ} {b c : ModelKind}
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (U : Manifold k b X) (V : Manifold l c Y) {f g : X → Y} (h : f = g) (x : X)
    (L : TangentSpace U x →ₗ[ℝ] TangentSpace V (f x))
    (hL : IsDifferential U V f x L) :
    IsDifferential U V g x ((JointGeometry.ZeroLocus.Specs.tangentTransport V (congrFun h x)).toLinearMap.comp L) := by
  subst g
  simpa [JointGeometry.ZeroLocus.Specs.tangentTransport] using hL

open SmoothManifolds.TransversePreimage
open SmoothManifolds.TransversePreimageData

section VerticalDerivative

open SmoothManifolds (differential differential_spec differential_jacobian
  coordinateDerivationEquiv coordinateGerm curve_coordinate_values)
open SmoothManifolds.ModelData (ModelChart)
open SmoothManifolds.TangentBundleData (TangentBundleStructure)
open SmoothManifolds.BundleData.SmoothVectorBundle (fiberCoordinates_apply)
open Specs.Geo06.TubularParametrizations (fiberRay IsVerticalTangent)
open Filter
open scoped Topology
open private Geo06.TubularUniqueness.bundleChart_fiberRay_hasDeriv from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.TubularUniqueness

private abbrev zeroGraph : M → TotalSpace (Euclidean r) E := fun p => ⟨p, 0⟩

private def sectionDerivativeAtZero (B : SmoothVectorBundle S r ι E) (s : ∀ p, E p)
    (hs : IsSmoothMap S B.totalManifold (graph s)) (p : zeros s) :
    TangentSpace S p.val →ₗ[ℝ] TangentSpace B.totalManifold (zeroGraph p.val) :=
  (JointGeometry.ZeroLocus.Specs.tangentTransport B.totalManifold
    (congrArg (fun v : E p.val => (⟨p.val, v⟩ : TotalSpace (Euclidean r) E))
      p.property)).toLinearMap.comp (differential S B.totalManifold (graph s) hs p.val)

private def zeroDerivative (B : SmoothVectorBundle S r ι E) (p : M) :=
  differential S B.totalManifold zeroGraph B.zero_smooth p

private def tangentChartSplit (B : SmoothVectorBundle S r ι E)
    (TB : TangentBundleStructure B.totalManifold)
    (p : M) (i : ι) (hi : p ∈ B.baseSet i)
    (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (hp : p ∈ c.source) :
    TangentSpace B.totalManifold (zeroGraph p) ≃ₗ[ℝ] (Euclidean n × Euclidean r) :=
  let d := bundleChart B.coordinates (B.trivialization i) c
  let hd := B.chart_mem i c hc
  let hpd : zeroGraph p ∈ d.source :=
    (mem_bundleChart_source _ _ _ _).mpr
      ⟨(B.trivialization_baseSet i).symm ▸ hi, hp⟩
  (TB.fiberCoordinates.equiv d hd (zeroGraph p) hpd).trans B.coordinates.linearEquiv.symm.toLinearEquiv

private theorem tangentChartSplit_zeroDerivative (B : SmoothVectorBundle S r ι E)
    (TB : TangentBundleStructure B.totalManifold)
    (p : M) (i : ι) (hi : p ∈ B.baseSet i)
    (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (hp : p ∈ c.source)
    (EB : TangentSpace S p ≃ₗ[ℝ] Euclidean n)
    (hEB : SmoothManifolds.DifferentialData.IsChartCoordinates S p c EB)
    (v : TangentSpace S p) :
    tangentChartSplit B TB p i hi c hc hp (zeroDerivative B p v) = (EB v, 0) := by
  let e := B.trivialization i
  let := B.linear i
  let C := B.coordinates.linearEquiv
  let d := bundleChart B.coordinates e c
  have hd : d ∈ B.totalManifold.smoothStructure.val := B.chart_mem i c hc
  have hpd : zeroGraph p ∈ d.source :=
    (mem_bundleChart_source _ _ _ _).mpr ⟨(B.trivialization_baseSet i).symm ▸ hi, hp⟩
  let H := C.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Euclidean n) (Euclidean r))
  have hH : (fun q : M => H (c q).val) =ᶠ[𝓝 p] (fun q => (d (zeroGraph q)).val) := by
    filter_upwards [e.open_baseSet.mem_nhds ((B.trivialization_baseSet i).symm ▸ hi)]
      with q hq
    rw [bundleChart_val _ _ _ _ hq]
    change C ((c q).val, 0) = C ((c q).val, (e ⟨q, 0⟩).2)
    rw [← e.linearEquivAt_apply (R := ℝ) q hq 0, map_zero]
  have hv := differential_jacobian S B.totalManifold zeroGraph B.zero_smooth p
    (zeroDerivative B p) (differential_spec S B.totalManifold zeroGraph B.zero_smooth p)
    c d hc hd hp hpd EB (TB.fiberCoordinates.equiv d hd (zeroGraph p) hpd)
    hEB (TB.fiberCoordinates.isCoordinates d hd (zeroGraph p) hpd)
    Set.univ H isOpen_univ (Set.mem_univ _) H.contDiff.contDiffOn hH v
  rw [H.fderiv] at hv
  change C.symm (TB.fiberCoordinates.equiv d hd (zeroGraph p) hpd (zeroDerivative B p v)) =
    (EB v, 0)
  rw [hv]
  exact C.symm_apply_apply _

private theorem tangentChartSplit_vertical (B : SmoothVectorBundle S r ι E)
    (TB : TangentBundleStructure B.totalManifold)
    (p : M) (i : ι) (hi : p ∈ B.baseSet i)
    (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (hp : p ∈ c.source)
    (v : E p) (w : TangentSpace B.totalManifold (zeroGraph p)) (hw : IsVerticalTangent B p v w) :
    tangentChartSplit B TB p i hi c hc hp w = (0, B.fiberCoordinates i p hi v) := by
  let e := B.trivialization i
  let C := B.coordinates.linearEquiv
  let d := bundleChart B.coordinates e c
  have hd : d ∈ B.totalManifold.smoothStructure.val := B.chart_mem i c hc
  have hie : p ∈ e.baseSet := (B.trivialization_baseSet i).symm ▸ hi
  have hpd : zeroGraph p ∈ d.source :=
    (mem_bundleChart_source _ _ _ _).mpr ⟨hie, hp⟩
  have hv := Geo06.TubularUniqueness.bundleChart_fiberRay_hasDeriv B i c p hie v
  let Q := TB.fiberCoordinates.equiv d hd (zeroGraph p) hpd
  have hQ : Q w = C (0, (e ⟨p, v⟩).2) := by
    obtain ⟨coords, hcoords, hQ⟩ := TB.fiberCoordinates.isCoordinates d hd (zeroGraph p) hpd
    funext l
    rw [hQ]
    have hcoord : coords l = coordinateGerm B.totalManifold (zeroGraph p) d hd hpd l := by
      apply Subtype.ext
      exact hcoords l
    rw [hcoord]
    exact curve_coordinate_values B.totalManifold (zeroGraph p) d hd hpd .twoSided
      (fiberRay p v) w hw _ hv.hasDerivWithinAt l
  change C.symm (Q w) = (0, B.fiberCoordinates i p hi v)
  rw [hQ, C.symm_apply_apply, fiberCoordinates_apply]


open private Geo06.TubularUniqueness.isChartCoordinates_coordinateDerivationEquiv from
  MathGenome.Internal.SmoothManifoldCalculus.Geo06.TubularUniqueness

private def chartVerticalProjection (B : SmoothVectorBundle S r ι E)
    (TB : TangentBundleStructure B.totalManifold)
    (p : M) (i : ι) (hi : p ∈ B.baseSet i)
    (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (hp : p ∈ c.source) :
    TangentSpace B.totalManifold (zeroGraph p) →ₗ[ℝ] E p :=
  (B.fiberCoordinates i p hi).symm.toLinearMap.comp
    ((LinearMap.snd ℝ (Euclidean n) (Euclidean r)).comp
      (tangentChartSplit B TB p i hi c hc hp).toLinearMap)

private theorem chartVerticalProjection_ker (B : SmoothVectorBundle S r ι E)
    (TB : TangentBundleStructure B.totalManifold)
    (p : M) (i : ι) (hi : p ∈ B.baseSet i)
    (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (hp : p ∈ c.source) :
    LinearMap.ker (chartVerticalProjection B TB p i hi c hc hp) =
      LinearMap.range (zeroDerivative B p) := by
  let Q := tangentChartSplit B TB p i hi c hc hp
  let D := coordinateDerivationEquiv S p c hc hp
  have he := tangentChartSplit_zeroDerivative B TB p i hi c hc hp D
    (Geo06.TubularUniqueness.isChartCoordinates_coordinateDerivationEquiv S p c hc hp)
  ext w
  change (B.fiberCoordinates i p hi).symm (Q w).2 = 0 ↔ ∃ v, zeroDerivative B p v = w
  rw [map_eq_zero_iff _ (B.fiberCoordinates i p hi).symm.injective]
  constructor
  · intro hw
    refine ⟨D.symm (Q w).1, Q.injective ?_⟩
    rw [he, LinearEquiv.apply_symm_apply]
    exact Prod.ext rfl hw.symm
  · rintro ⟨v, rfl⟩
    rw [he]

private theorem chartVerticalProjection_ray (B : SmoothVectorBundle S r ι E)
    (TB : TangentBundleStructure B.totalManifold)
    (p : M) (i : ι) (hi : p ∈ B.baseSet i)
    (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (hp : p ∈ c.source)
    (v : E p) (w : TangentSpace B.totalManifold (zeroGraph p)) (hw : IsVerticalTangent B p v w) :
    chartVerticalProjection B TB p i hi c hc hp w = v := by
  change (B.fiberCoordinates i p hi).symm
    (tangentChartSplit B TB p i hi c hc hp w).2 = v
  rw [tangentChartSplit_vertical B TB p i hi c hc hp v w hw, LinearEquiv.symm_apply_apply]

private theorem chartVerticalProjection_eq (B : SmoothVectorBundle S r ι E)
    (TB : TangentBundleStructure B.totalManifold)
    (p : M) (i j : ι) (hi : p ∈ B.baseSet i) (hj : p ∈ B.baseSet j)
    (c d : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (hd : d ∈ S.smoothStructure.val)
    (hp : p ∈ c.source) (hpd : p ∈ d.source) :
    chartVerticalProjection B TB p i hi c hc hp = chartVerticalProjection B TB p j hj d hd hpd := by
  let P := chartVerticalProjection B TB p i hi c hc hp
  let Q := chartVerticalProjection B TB p j hj d hd hpd
  apply LinearMap.ext
  intro w
  change P w = Q w
  obtain ⟨v, hv, _⟩ := Geo06.TubularParametrizations.verticalTangent_existsUnique B p (P w)
  have hP : P v = P w := chartVerticalProjection_ray B TB p i hi c hc hp _ v hv
  have hQ : Q v = P w := chartVerticalProjection_ray B TB p j hj d hd hpd _ v hv
  have hw : w - v ∈ LinearMap.ker P := by
    rw [LinearMap.mem_ker, map_sub P w v, hP, sub_self]
  have hker : LinearMap.ker P = LinearMap.ker Q := by
    rw [chartVerticalProjection_ker, chartVerticalProjection_ker]
  have h := show w - v ∈ LinearMap.ker Q from hker ▸ hw
  rw [LinearMap.mem_ker, map_sub Q w v, hQ, sub_eq_zero] at h
  exact h.symm

private def verticalProjection (B : SmoothVectorBundle S r ι E)
    (TB : TangentBundleStructure B.totalManifold) (p : M) :
    TangentSpace B.totalManifold (zeroGraph p) →ₗ[ℝ] E p :=
  let i := (B.covers p).choose
  let c := (S.smoothStructure.property.1.1 p).choose
  chartVerticalProjection B TB p i (B.covers p).choose_spec c
    (S.smoothStructure.property.1.1 p).choose_spec.1
    (S.smoothStructure.property.1.1 p).choose_spec.2

private theorem verticalProjection_eq (B : SmoothVectorBundle S r ι E)
    (TB : TangentBundleStructure B.totalManifold)
    (p : M) (i : ι) (hi : p ∈ B.baseSet i)
    (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val) (hp : p ∈ c.source) :
    verticalProjection B TB p = chartVerticalProjection B TB p i hi c hc hp := by
  unfold verticalProjection
  exact chartVerticalProjection_eq B TB p _ i _ hi _ c _ hc _ hp

private theorem verticalProjection_surjective (B : SmoothVectorBundle S r ι E)
    (TB : TangentBundleStructure B.totalManifold) (p : M) :
    Function.Surjective (verticalProjection B TB p) := by
  intro v
  obtain ⟨w, hw, _⟩ := Geo06.TubularParametrizations.verticalTangent_existsUnique B p v
  obtain ⟨i, hi⟩ := B.covers p
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  refine ⟨w, ?_⟩
  rw [verticalProjection_eq B TB p i hi c hc hp]
  exact chartVerticalProjection_ray B TB p i hi c hc hp v w hw

private theorem verticalProjection_ker (B : SmoothVectorBundle S r ι E)
    (TB : TangentBundleStructure B.totalManifold) (p : M) :
    LinearMap.ker (verticalProjection B TB p) = LinearMap.range (zeroDerivative B p) := by
  unfold verticalProjection
  exact chartVerticalProjection_ker _ _ _ _ _ _ _ _

private def normalDerivative (B : SmoothVectorBundle S r ι E)
    (TB : TangentBundleStructure B.totalManifold) (s : ∀ p, E p)
    (hs : IsSmoothMap S B.totalManifold (graph s)) (p : zeros s) :
    TangentSpace S p.val →ₗ[ℝ] E p.val :=
  (verticalProjection B TB p.val).comp (sectionDerivativeAtZero B s hs p)

private theorem normalDerivative_surjective (B : SmoothVectorBundle S r ι E)
    (TB : TangentBundleStructure B.totalManifold) (s : ∀ p, E p)
    (hs : IsSmoothMap S B.totalManifold (graph s)) (ht : JointGeometry.ZeroLocus.Specs.IsTransverse B s)
    (p : zeros s) :
    Function.Surjective (normalDerivative B TB s hs p) := by
  let Q := verticalProjection B TB p.val
  let L := differential S B.totalManifold (graph s) hs p.val
  let J := zeroDerivative B p.val
  let h : graph s p.val = zeroGraph p.val :=
    congrArg (fun v : E p.val => (⟨p.val, v⟩ : TotalSpace (Euclidean r) E)) p.property
  let e := JointGeometry.ZeroLocus.Specs.tangentTransport B.totalManifold h
  have hinv : (JointGeometry.ZeroLocus.Specs.tangentTransport B.totalManifold h.symm) = e.symm := by
    exact tangentTransport_symm _ h
  have htop := ht p L J (differential_spec S B.totalManifold (graph s) hs p.val)
    (differential_spec S B.totalManifold zeroGraph B.zero_smooth p.val)
  change LinearMap.range L ⊔ LinearMap.range
    ((JointGeometry.ZeroLocus.Specs.tangentTransport B.totalManifold h.symm).toLinearMap.comp J) = ⊤ at htop
  rw [hinv] at htop
  intro v
  obtain ⟨w, hw⟩ := verticalProjection_surjective B TB p.val v
  have hm : e.symm w ∈ LinearMap.range L ⊔ LinearMap.range (e.symm.toLinearMap.comp J) := by
    rw [htop]
    trivial
  obtain ⟨u, ⟨x, rfl⟩, y, ⟨z, rfl⟩, hsum⟩ := Submodule.mem_sup.mp hm
  have hw' : e (L x) + J z = w := by
    have h' := congrArg e hsum
    simpa only [map_add, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply] using h'
  have hJ : Q (J z) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [verticalProjection_ker]
    exact ⟨z, rfl⟩
  refine ⟨x, ?_⟩
  change Q (e (L x)) = v
  have h' := congrArg Q hw'
  rw [map_add, hJ, add_zero] at h'
  exact h'.trans hw

open SmoothManifolds.BundleOperationsData (NormalBundle PullbackBundle)
open SmoothManifolds.TangentBundleData (totalMap)
open SmoothManifolds.TangentBundle (chartFiber chartFiber_eq chartFiber_smoothAt)
open SmoothManifolds.BundleOperations (exists_normal exists_pullback)
open SmoothManifolds.QuotientData (quotientLift quotientProjection VanishesOn)
open SmoothManifolds.QuotientBundles (quotientLift_projection)
open SmoothManifolds.Frames (smoothAt_from_trivialization)

private theorem normalDerivative_smooth (B : SmoothVectorBundle S r ι E)
    (TB : TangentBundleStructure B.totalManifold) (s : ∀ p, E p)
    (hs : IsSmoothMap S B.totalManifold (graph s))
    {T : Manifold (n-r) a (zeros s)}
    (N : NormalBundle T S Subtype.val) (P : PullbackBundle B T Subtype.val) :
    letI := N.ambientRealization.space.topology
    letI := N.pullback.space.topology
    letI := P.space.topology
    IsSmoothMap N.pullback.space.bundle.totalManifold P.space.bundle.totalManifold
      (fun q => ⟨q.proj, normalDerivative B TB s hs q.proj q.snd⟩) := by
  let := N.ambientRealization.space.topology
  let := N.pullback.space.topology
  let := P.space.topology
  let := N.ambientTangent.topology
  let := TB.topology
  let R := N.pullback.space.bundle.totalManifold
  let f : TotalSpace (Euclidean n) (fun p : zeros s => TangentSpace S p.val) →
      SmoothManifolds.TangentBundleData.TotalSpace B.totalManifold :=
    fun q => ⟨zeroGraph q.proj.val, sectionDerivativeAtZero B s hs q.proj q.snd⟩
  have hf : IsSmoothMap R TB.manifold f := by
    let g := fun q : TotalSpace (Euclidean n) (fun p : zeros s => TangentSpace S p.val) =>
      (⟨q.proj.val, q.snd⟩ : TotalSpace (Euclidean n) (TangentSpace S))
    let j := fun q : TotalSpace (Euclidean n) (TangentSpace S) =>
      (⟨q.proj, q.snd⟩ : SmoothManifolds.TangentBundleData.TotalSpace S)
    let k := totalMap S B.totalManifold (graph s) (differential S B.totalManifold (graph s) hs)
    have hg : IsSmoothMap R N.ambientRealization.space.bundle.totalManifold g := N.pullback.canonical_smooth
    have hj : IsSmoothMap N.ambientRealization.space.bundle.totalManifold N.ambientTangent.manifold j :=
      N.ambientRealization.smooth_to_original
    have hk : IsSmoothMap N.ambientTangent.manifold TB.manifold k :=
      SmoothManifolds.TangentBundle.map_smooth S B.totalManifold N.ambientTangent TB (graph s) hs
        _ (differential_spec S B.totalManifold (graph s) hs)
    have hjg := manifoldContDiff_comp _ _ _ _
      N.ambientRealization.space.bundle.totalManifold.smoothStructure.property.1.1 g j hg hj
    have hkjg := manifoldContDiff_comp _ _ _ _
      N.ambientTangent.manifold.smoothStructure.property.1.1 (j ∘ g) k hjg hk
    have heq : k ∘ (j ∘ g) = f := by
      funext q
      let e : graph s q.proj.val = zeroGraph q.proj.val :=
        congrArg (fun v : E q.proj.val => (⟨q.proj.val, v⟩ : TotalSpace (Euclidean r) E))
          q.proj.property
      have transport {x y : TotalSpace (Euclidean r) E} (h : x = y)
          (v : TangentSpace B.totalManifold x) :
          (⟨x, v⟩ : SmoothManifolds.TangentBundleData.TotalSpace B.totalManifold) =
            ⟨y, JointGeometry.ZeroLocus.Specs.tangentTransport B.totalManifold h v⟩ := by
        subst y
        rfl
      exact transport e _
    exact heq ▸ hkjg
  intro q
  obtain ⟨i, hi⟩ := B.covers q.proj.val
  obtain ⟨c, hc, hqc⟩ := S.smoothStructure.property.1.1 q.proj.val
  let e := B.trivialization i
  let d := bundleChart B.coordinates e c
  let hd := B.chart_mem i c hc
  have hPd : q.proj ∈ P.space.bundle.baseSet i := by
    rw [P.baseSet]
    exact hi
  have hqd : (f q).1 ∈ d.source :=
    (mem_bundleChart_source _ _ _ _).mpr ⟨(B.trivialization_baseSet i).symm ▸ hi, hqc⟩
  let V := fun z => (B.coordinates.linearEquiv.symm (chartFiber TB d hd (f z))).2
  have hfiber : SmoothManifolds.FrameData.VectorSmoothAt R.smoothStructure.val
      (fun z => chartFiber TB d hd (f z)) q :=
    chartFiber_smoothAt B.totalManifold TB R f q d hd hqd (hf q)
  have hV : SmoothManifolds.FrameData.VectorSmoothAt R.smoothStructure.val V q :=
    hfiber.postcomp B.coordinates.linearEquiv.symm.contDiff.snd
  let hbase := N.pullback.space.bundle.projection_smooth q
  apply smoothAt_from_trivialization P.space.bundle R.smoothStructure.property.1
    i hPd hbase hV (fun _ => rfl)
  have hg : Continuous (fun z : TotalSpace (Euclidean n) (fun p : zeros s => TangentSpace S p.val) =>
      z.proj.val) :=
    continuous_subtype_val.comp (continuous_iff_continuousAt.mpr
      (fun z => (N.pullback.space.bundle.projection_smooth z).1))
  have hBi : IsOpen (B.baseSet i) := B.trivialization_baseSet i ▸ e.open_baseSet
  filter_upwards [hg.continuousAt.preimage_mem_nhds (hBi.mem_nhds hi),
    hg.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hqc)] with z hzi hzc
  rw [P.coordinates i z.proj hzi]
  change (e ⟨z.proj.val, normalDerivative B TB s hs z.proj z.snd⟩).2 = V z
  rw [← fiberCoordinates_apply B i z.proj.val hzi]
  change B.fiberCoordinates i z.proj.val hzi
    (verticalProjection B TB z.proj.val (sectionDerivativeAtZero B s hs z.proj z.snd)) = _
  rw [verticalProjection_eq B TB z.proj.val i hzi c hc hzc]
  have hzd : (f z).1 ∈ d.source :=
    (mem_bundleChart_source _ _ _ _).mpr ⟨(B.trivialization_baseSet i).symm ▸ hzi, hzc⟩
  unfold V
  rw [chartFiber_eq B.totalManifold TB d hd (f z) hzd]
  exact (B.fiberCoordinates i z.proj.val hzi).apply_symm_apply _

private theorem range_eq_ker_of_dimensions {V W X : Type u}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    [AddCommGroup X] [Module ℝ X]
    (A : V →ₗ[ℝ] X) (I : W →ₗ[ℝ] V)
    (hA : Function.Surjective A) (hI : Function.Injective I)
    (hle : LinearMap.range I ≤ LinearMap.ker A)
    (hdim : Module.finrank ℝ W = Module.finrank ℝ V - Module.finrank ℝ X) :
    LinearMap.ker A = LinearMap.range I := by
  have h := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hA, finrank_top] at h
  have heq : Module.finrank ℝ (LinearMap.ker A) = Module.finrank ℝ (LinearMap.range I) :=
    (Nat.eq_sub_of_add_eq' h).trans (hdim.symm.trans (LinearMap.finrank_range_of_inj hI).symm)
  exact (Submodule.eq_of_le_of_finrank_le hle heq.le).symm

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 300000 in
private theorem normalDerivative_kernel (B : SmoothVectorBundle S r ι E)
    (TB : TangentBundleStructure B.totalManifold) (s : ∀ p, E p)
    (hs : IsSmoothMap S B.totalManifold (graph s)) (ht : JointGeometry.ZeroLocus.Specs.IsTransverse B s)
    {T : Manifold (n-r) a (zeros s)}
    (hT : IsSmoothEmbedding T S Subtype.val)
    (N : NormalBundle T S Subtype.val) (p : zeros s) :
    LinearMap.ker (normalDerivative B TB s hs p) = LinearMap.range (N.differential p) := by
  let A := normalDerivative B TB s hs p
  let I := N.differential p
  have hcomp : (graph (r := r) s) ∘ (Subtype.val : zeros s → M) = zeroGraph ∘ Subtype.val := by
    funext x
    exact congrArg (fun v : E x.val => (⟨x.val, v⟩ : TotalSpace (Euclidean r) E)) x.property
  have hd₁ := differential_comp T S B.totalManifold Subtype.val (graph s)
    hT.1 hs p I _ (N.isDifferential p) (differential_spec S B.totalManifold (graph s) hs p.val)
  have hd₂ := differential_comp T S B.totalManifold Subtype.val zeroGraph
    hT.1 B.zero_smooth p I _ (N.isDifferential p)
    (differential_spec S B.totalManifold zeroGraph B.zero_smooth p.val)
  have hzeroComp := manifoldContDiff_comp _ _ _ _ S.smoothStructure.property.1.1
    Subtype.val zeroGraph hT.1 B.zero_smooth
  obtain ⟨_, _, hu⟩ := differential_exists T B.totalManifold (zeroGraph ∘ Subtype.val) hzeroComp p
  have hI : (sectionDerivativeAtZero B s hs p).comp I = (zeroDerivative B p.val).comp I :=
    (hu _ (differential_congr T B.totalManifold hcomp p _ hd₁)).trans (hu _ hd₂).symm
  have hle : LinearMap.range I ≤ LinearMap.ker A := by
    rintro _ ⟨x, rfl⟩
    apply LinearMap.mem_ker.mpr
    change verticalProjection B TB p.val (((sectionDerivativeAtZero B s hs p).comp I) x) = 0
    rw [hI]
    apply LinearMap.mem_ker.mp
    rw [verticalProjection_ker]
    exact ⟨I x, rfl⟩
  let := (tangent_dimension S p.val).1
  let := (tangent_dimension T p).1
  obtain ⟨i, hi⟩ := B.covers p.val
  have hdimE : Module.finrank ℝ (E p.val) = r :=
    (B.fiberCoordinates i p.val hi).finrank_eq.trans (by simp)
  have hdim : Module.finrank ℝ (TangentSpace T p) =
      Module.finrank ℝ (TangentSpace S p.val) - Module.finrank ℝ (E p.val) := by
    rw [(tangent_dimension T p).2, (tangent_dimension S p.val).2, hdimE]
  have hsurj : Function.Surjective A := normalDerivative_surjective B TB s hs ht p
  exact range_eq_ker_of_dimensions (V := TangentSpace S p.val) (W := TangentSpace T p)
    (X := E p.val) A I hsurj (N.injective p) hle hdim

/-- Index the same bundle charts by points of the base. This keeps the
total manifold literally unchanged and makes the index universe small. -/
private def bundleWithPointIndices {X : Type u} [TopologicalSpace X] {d k : ℕ}
    {b : ModelKind} {U : Manifold d b X} {I : Type v} {V : X → Type u}
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [TopologicalSpace (TotalSpace (Euclidean k) V)]
    (B : SmoothVectorBundle U k I V) : SmoothVectorBundle U k X V where
  baseSet x := B.baseSet (B.covers x).choose
  covers x := ⟨x, (B.covers x).choose_spec⟩
  trivialization x := B.trivialization (B.covers x).choose
  trivialization_baseSet x := B.trivialization_baseSet (B.covers x).choose
  linear x := B.linear (B.covers x).choose
  coordinates := B.coordinates
  totalManifold := B.totalManifold
  chart_mem x := B.chart_mem (B.covers x).choose
  projection_smooth := B.projection_smooth
  zero_smooth := B.zero_smooth
  add_smooth x := B.add_smooth (B.covers x).choose
  smul_smooth x := B.smul_smooth (B.covers x).choose

private theorem smoothQuotientEquiv {X : Type u} [TopologicalSpace X] {d b c k : ℕ}
    {a : ModelKind} {U : Manifold d a X} {I : Type v} {J : Type w}
    {V W : X → Type u} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
    [TopologicalSpace (TotalSpace (Euclidean b) V)]
    [TopologicalSpace (TotalSpace (Euclidean c) W)]
    (B : SmoothVectorBundle U b I V) (C : SmoothVectorBundle U c J W)
    (K : ∀ p, Submodule ℝ (V p))
    (Q : SmoothManifolds.QuotientData.SmoothQuotient.{u,v,u,u,w} B K k)
    (A : ∀ p, V p →ₗ[ℝ] W p)
    (hker : ∀ p, LinearMap.ker (A p) = K p)
    (hsurj : ∀ p, Function.Surjective (A p))
    (hsmooth : IsSmoothMap B.totalManifold C.totalManifold
      (fun q => ⟨q.proj, A q.proj q.snd⟩)) :
    letI := Q.topology
    ∃ e : ∀ p, SmoothManifolds.QuotientData.QuotientFiber K p ≃ₗ[ℝ] W p,
      IsSmoothMap Q.bundle.totalManifold C.totalManifold (fun q => ⟨q.proj, e q.proj q.snd⟩) ∧
      IsSmoothMap C.totalManifold Q.bundle.totalManifold
        (fun q => ⟨q.proj, (e q.proj).symm q.snd⟩) := by
  let := Q.topology
  have hv : VanishesOn K A := fun p v h => LinearMap.mem_ker.mp ((hker p).symm ▸ h)
  let L := quotientLift K A hv
  have hbij (p : X) : Function.Bijective (L p) := by
    constructor
    · apply LinearMap.ker_eq_bot.mp
      exact (K p).ker_liftQ_eq_bot' (A p) (hker p).symm
    · intro w
      obtain ⟨v, rfl⟩ := hsurj p w
      exact ⟨quotientProjection K p v, rfl⟩
  let e (p : X) := LinearEquiv.ofBijective (L p) (hbij p)
  have he : IsSmoothMap Q.bundle.totalManifold C.totalManifold
      (fun q => ⟨q.proj, e q.proj q.snd⟩) := Q.descent_smooth C L hsmooth
  exact ⟨e, he, smooth_bundle_inverse Q.bundle C e he⟩

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 300000 in
private theorem transverse_normalIdentification (B : SmoothVectorBundle S r ι E) (s : ∀ p, E p)
    (hs : IsSmoothMap S B.totalManifold (graph s)) (ht : IsTransverse B s)
    (T : Manifold (n-r) a (zeros s)) (hT : IsSmoothEmbedding T S Subtype.val) :
    JointGeometry.ZeroLocus.Specs.NormalIdentification B s T := by
  obtain ⟨TB⟩ := SmoothManifolds.TangentBundle.exists_bundle B.totalManifold
  obtain ⟨N⟩ := exists_normal T S Subtype.val hT
  obtain ⟨P⟩ := exists_pullback B T Subtype.val hT.1
  let := N.ambientRealization.space.topology
  let := N.pullback.space.topology
  let := N.quotient.topology
  let := P.space.topology
  obtain ⟨e, he, hei⟩ := smoothQuotientEquiv
    (V := fun p : zeros s => TangentSpace S p.val) (W := fun p : zeros s => E p.val)
    N.pullback.space.bundle (bundleWithPointIndices P.space.bundle)
    (fun p => LinearMap.range (N.differential p)) N.quotient (normalDerivative B TB s hs)
    (normalDerivative_kernel B TB s hs ht hT N) (normalDerivative_surjective B TB s hs ht)
    (normalDerivative_smooth B TB s hs N P)
  exact ⟨N, P, e, he, hei⟩

/-- A submersion germ admits a local section through its specified point. -/
private theorem euclidean_local_rightInverse {d k : ℕ}
    (f : Euclidean d → Euclidean k) (x : Euclidean d)
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (hs : Function.Surjective (fderiv ℝ f x))
    (hzero : f x = 0) (U : Set (Euclidean d)) (hU : IsOpen U) (hx : x ∈ U) :
    ∃ V : Set (Euclidean k), IsOpen V ∧ ∃ hv : (0 : Euclidean k) ∈ V,
      ∃ g : C(V, Euclidean d), g ⟨0, hv⟩ = x ∧ ∀ v : V, g v ∈ U ∧ f (g v) = v.val := by
  obtain ⟨L, hL⟩ := (fderiv ℝ f x).toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let J : Euclidean k →L[ℝ] Euclidean d := L.toContinuousLinearMap
  let G : Euclidean k → Euclidean d := fun y => x + J y
  have hG0 : G 0 = x := by simp [G]
  have hG : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_const.add J.contDiff
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) (f ∘ G) 0 := (show ContDiffAt ℝ (⊤ : ℕ∞) f (G 0) from hG0.symm ▸ hf).comp 0
    (hG.contDiffAt)
  have hGd : HasFDerivAt G J 0 := J.hasFDerivAt.const_add x
  have hfd : HasFDerivAt f (fderiv ℝ f x) (G 0) := by
    rw [hG0]
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have hId : (fderiv ℝ f x).comp J = ContinuousLinearMap.id ℝ (Euclidean k) := by
    apply ContinuousLinearMap.ext
    exact LinearMap.congr_fun hL
  have hd₀ := hfd.comp 0 hGd
  rw [hId] at hd₀
  let D := ContinuousLinearEquiv.refl ℝ (Euclidean k)
  have hd : HasFDerivAt (f ∘ G) D.toContinuousLinearMap 0 := hd₀
  let H := hg.toOpenPartialHomeomorph (f ∘ G) hd (by simp)
  have hs₀ : 0 ∈ H.source := hg.mem_toOpenPartialHomeomorph_source hd (by simp)
  have hH0 : H 0 = 0 := by change f (G 0) = 0; rw [hG0, hzero]
  let V := H.target ∩ H.symm ⁻¹' (G ⁻¹' U)
  have ho : IsOpen V := H.symm.continuousOn.isOpen_inter_preimage H.open_target
    (hU.preimage hG.continuous)
  have hv : (0 : Euclidean k) ∈ V := by
    have ht : (0 : Euclidean k) ∈ H.target := hH0 ▸ H.map_source hs₀
    have he : H.symm 0 = 0 := (congrArg H.symm hH0).symm.trans (H.left_inv hs₀)
    exact ⟨ht, by change G (H.symm 0) ∈ U; rw [he, hG0]; exact hx⟩
  let g : C(V, Euclidean d) :=
    ⟨fun y => G (H.symm y.val), hG.continuous.comp
      (H.symm.continuousOn.comp_continuous continuous_subtype_val (fun y => y.property.1))⟩
  refine ⟨V, ho, hv, g, ?_, ?_⟩
  · change G (H.symm 0) = x
    rw [← hH0, H.left_inv hs₀, hG0]
  · intro v
    exact ⟨v.property.2, H.right_inv v.property.1⟩


/-- At every transverse zero the local fiber-coordinate function has a
continuous section through the zero, inside any selected bundle chart. -/
theorem exists_section_normal_slice (B : SmoothVectorBundle S r ι E)
    (s : ∀ p, E p) (hs : IsSmoothMap S B.totalManifold (graph s))
    (ht : JointGeometry.ZeroLocus.Specs.IsTransverse B s) (hS : boundary S = ∅)
    (p : zeros s) (i : ι) (hi : p.val ∈ B.baseSet i) :
    ∃ V : Set (Euclidean r), IsOpen V ∧ ∃ hV : (0 : Euclidean r) ∈ V,
      ∃ g : C(V, M), g ⟨0, hV⟩ = p.val ∧
        ∀ v : V, g v ∈ B.baseSet i ∧ ((B.trivialization i) (graph s (g v))).2 = v.val := by
  obtain ⟨TB⟩ := SmoothManifolds.TangentBundle.exists_bundle B.totalManifold
  obtain ⟨c, hc, hpc⟩ := S.smoothStructure.property.1.1 p.val
  let E₀ := coordinateDerivationEquiv S p.val c hc hpc
  let e := B.trivialization i
  let C := B.coordinates.linearEquiv
  let d := bundleChart B.coordinates e c
  let hd := B.chart_mem i c hc
  have hie : p.val ∈ e.baseSet := (B.trivialization_baseSet i).symm ▸ hi
  have hpd : graph s p.val ∈ d.source :=
    (mem_bundleChart_source _ _ _ _).mpr ⟨hie, hpc⟩
  obtain ⟨W, hW, hxW, H, hH, hEq⟩ := (hs p.val).2 c hc d hd hpc hpd
  let F := fun x : Euclidean n => (C.symm (H x)).2
  have hF : ContDiffOn ℝ (⊤ : ℕ∞) F W :=
    C.symm.contDiff.snd.comp_contDiffOn hH
  have hfEq : (fun y : M => F (c y).val) =ᶠ[𝓝 p.val]
      (fun y => (e (graph s y)).2) := by
    filter_upwards [hEq, e.open_baseSet.mem_nhds hie] with y hy hye
    change (C.symm (H (c y).val)).2 = _
    rw [hy, bundleChart_val _ _ _ _ hye, C.symm_apply_apply]
  have hf0 : F (c p.val).val = 0 := by
    rw [hfEq.eq_of_nhds]
    change (e ⟨p.val, s p.val⟩).2 = 0
    rw [← fiberCoordinates_apply B i p.val hi, p.property, map_zero]
  have hh : graph s p.val = zeroGraph p.val :=
    congrArg (fun w : E p.val => (⟨p.val, w⟩ : TotalSpace (Euclidean r) E)) p.property
  have hpd₀ : zeroGraph p.val ∈ d.source := hh ▸ hpd
  let D := TB.fiberCoordinates.equiv d hd (graph s p.val) hpd
  let D₀ := TB.fiberCoordinates.equiv d hd (zeroGraph p.val) hpd₀
  have hD : ∀ v, D₀ (JointGeometry.ZeroLocus.Specs.tangentTransport B.totalManifold hh v) = D v := by
    have transport {x y : TotalSpace (Euclidean r) E} (h : x = y) (hx : x ∈ d.source)
        (hy : y ∈ d.source) (v : TangentSpace B.totalManifold x) :
        TB.fiberCoordinates.equiv d hd y hy (JointGeometry.ZeroLocus.Specs.tangentTransport B.totalManifold h v) =
          TB.fiberCoordinates.equiv d hd x hx v := by
      subst y
      rfl
    exact transport hh hpd hpd₀
  let L := differential S B.totalManifold (graph s) hs p.val
  have hder := differential_jacobian S B.totalManifold (graph s) hs p.val L
    (differential_spec S B.totalManifold (graph s) hs p.val) c d hc hd hpc hpd E₀ D
    (Geo06.TubularUniqueness.isChartCoordinates_coordinateDerivationEquiv S p.val c hc hpc)
    (TB.fiberCoordinates.isCoordinates d hd (graph s p.val) hpd)
    W H hW hxW hH hEq
  let G := (ContinuousLinearMap.snd ℝ (Euclidean n) (Euclidean r)).comp C.symm.toContinuousLinearMap
  have hFder (v : TangentSpace S p.val) :
      fderiv ℝ F (c p.val).val (E₀ v) =
        B.fiberCoordinates i p.val hi (normalDerivative B TB s hs p v) := by
    have hcomp : fderiv ℝ F (c p.val).val = G.comp (fderiv ℝ H (c p.val).val) :=
      (G.hasFDerivAt.comp _ ((hH.contDiffAt (hW.mem_nhds hxW)).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [hcomp]
    change G (fderiv ℝ H (c p.val).val (E₀ v)) = _
    rw [← hder v, ← hD]
    unfold normalDerivative
    change G (D₀ (JointGeometry.ZeroLocus.Specs.tangentTransport B.totalManifold hh (L v))) =
      B.fiberCoordinates i p.val hi
        (verticalProjection B TB p.val (sectionDerivativeAtZero B s hs p v))
    rw [verticalProjection_eq B TB p.val i hi c hc hpc]
    exact ((B.fiberCoordinates i p.val hi).apply_symm_apply _).symm
  have hsurj : Function.Surjective (fderiv ℝ F (c p.val).val) := by
    intro y
    obtain ⟨v, hv⟩ := normalDerivative_surjective B TB s hs ht p ((B.fiberCoordinates i p.val hi).symm y)
    refine ⟨E₀ v, ?_⟩
    rw [hFder, hv, LinearEquiv.apply_symm_apply]
  obtain ⟨O, hOeq, hO, hpO⟩ := mem_nhds_iff.mp hfEq
  let U := c.source ∩ (O ∩ B.baseSet i)
  have hU : IsOpen U := c.open_source.inter (hO.inter
    (B.trivialization_baseSet i ▸ e.open_baseSet))
  have hpU : p.val ∈ U := ⟨hpc, hpO, hi⟩
  have hci : IsOpen (c '' U) := (c.isOpen_image_iff_of_subset_source inter_subset_left).2 hU
  obtain ⟨U', hU', hUeq⟩ := isOpen_induced_iff.mp hci
  let Ω := U' ∩ interior (modelSet n a)
  have hΩ : IsOpen Ω := hU'.inter isOpen_interior
  have hxΩ : (c p.val).val ∈ Ω := by
    refine ⟨?_, ?_⟩
    · exact (Set.ext_iff.mp hUeq (c p.val)).2 ⟨p.val, hpU, rfl⟩
    · by_contra hn
      have hb := (intrinsicBoundary_iff_chart S c hc p.val hpc).2
        ((mem_modelFace_iff_not_mem_interior _).2 hn)
      simp only [hS, Set.mem_empty_iff_false] at hb
  obtain ⟨V, hV, hv, g, hg0, hg⟩ := euclidean_local_rightInverse F (c p.val).val
    (hF.contDiffAt (hW.mem_nhds hxW)) hsurj hf0 Ω hΩ hxΩ
  let j : V → SmoothManifolds.ModelData.ModelSpace n a :=
    fun y => ⟨g y, interior_subset (hg y).1.2⟩
  have hj : Continuous j := g.continuous.subtype_mk _
  have hjU : ∀ y, j y ∈ c '' U := fun y => (Set.ext_iff.mp hUeq (j y)).1 (hg y).1.1
  have hjc : ∀ y, j y ∈ c.target := by
    intro y
    obtain ⟨x, hx, heq⟩ := hjU y
    exact heq ▸ c.map_source hx.1
  let k : C(V, M) := ⟨c.symm ∘ j, c.symm.continuousOn.comp_continuous hj hjc⟩
  refine ⟨V, hV, hv, k, ?_, ?_⟩
  · have h : j ⟨0, hv⟩ = c p.val := Subtype.ext hg0
    exact (congrArg c.symm h).trans (c.left_inv hpc)
  · intro y
    have hkc : c (k y) = j y := c.right_inv (hjc y)
    have hkU : k y ∈ U := by
      obtain ⟨x, hx, hxy⟩ := hjU y
      have hkx : k y = x := (congrArg c.symm hxy.symm).trans (c.left_inv hx.1)
      exact hkx.symm ▸ hx
    refine ⟨hkU.2.2, ?_⟩
    exact (hOeq hkU.2.1).symm.trans
      ((congrArg (fun z : SmoothManifolds.ModelData.ModelSpace n a => F z.val) hkc).trans (hg y).2)


open Geo0702.ThomData.Spec (liftedSimplex fiberSimplex)
open P202Specs.ComplexProjectiveRing (positiveSimplexCoordinates)
open JointGeometry.ThomIso.Specs (mem_punctured)
open scoped unitInterval
open private Geo0702.ThomData.Spec.positiveCoordinates_continuous
  Geo0702.ThomData.Spec.positiveCoordinates_ne_zero from
  MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.ThomData

/-- A small transverse simplex at any zero has its section map homotopic
as a map of pairs to the literal affine Thom simplex in the fiber. -/
theorem exists_normalSimplex_homotopy_in (B : SmoothVectorBundle S r ι E)
    (s : ∀ p, E p) (hs : IsSmoothMap S B.totalManifold (graph s))
    (ht : JointGeometry.ZeroLocus.Specs.IsTransverse B s) (hS : boundary S = ∅) (p : zeros s)
    (U : Set M) (hU : IsOpen U) (hpU : p.val ∈ U) :
    let A := Geo0702.ThomData.Spec.ofSmoothBundle B
    let hsc : Continuous (graph (r := r) s) := continuous_iff_continuousAt.mpr fun x => (hs x).1
    ∃ (b : Module.Basis (Fin r) ℝ (E p.val)) (d : liftedSimplex.{u} r ⟶ zeroPair s),
      (∀ x, d.map x ∈ U) ∧
      (∀ x, d.map x = p.val ↔ positiveSimplexCoordinates r x.down = 0) ∧
      Nonempty (P202Specs.PrismHomotopy.PairHomotopy
        (d ≫ sectionPairMap A s hsc) (fiberSimplex A p.val b)) := by
  intro A hsc
  obtain ⟨i, hi⟩ := B.covers p.val
  obtain ⟨V, hV, hv, g, hg0, hg⟩ := exists_section_normal_slice B s hs ht hS p i hi
  let W : Set (Euclidean r) := Subtype.val '' (g ⁻¹' U)
  have hW : IsOpen W := hV.isOpenMap_subtype_val _ (hU.preimage g.continuous)
  have h0W : (0 : Euclidean r) ∈ W := by
    refine ⟨⟨0, hv⟩, ?_, rfl⟩
    change g ⟨0, hv⟩ ∈ U
    rw [hg0]
    exact hpU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW 0 h0W
  let δ := ε / 2
  have hδ : 0 < δ := by positivity
  let P := liftedSimplex.{u} r
  let z : P.space → Euclidean r := fun x : ULift.{u} _ => positiveSimplexCoordinates r x.down
  have hz : Continuous z :=
    (Geo0702.ThomData.Spec.positiveCoordinates_continuous r).comp continuous_uliftDown
  have hzn (x : P.space) : ‖z x‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro j
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    change -1 ≤ x.down.weights j.succ - x.down.weights 0 ∧
      x.down.weights j.succ - x.down.weights 0 ≤ 1
    constructor <;> linarith only [x.down.weights_nonneg 0, x.down.weights_nonneg j.succ,
      x.down.weights_apply_le_one 0, x.down.weights_apply_le_one j.succ]
  have hmem (t : unitInterval) (x : P.space) : ((1 - t.val) * δ) • z x ∈ W := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have hcoef : 0 ≤ (1 - t.val) * δ := mul_nonneg (sub_nonneg.mpr t.property.2) hδ.le
    rw [abs_of_nonneg hcoef]
    have h₁ : (1-t.val) * δ ≤ δ := by nlinarith [t.property.1]
    have h₂ := mul_le_mul_of_nonneg_left (hzn x) hcoef
    have hδε : δ < ε := by dsimp [δ]; linarith
    simpa only [mul_one] using (lt_of_le_of_lt (h₂.trans (by simpa only [mul_one] using h₁)) hδε)
  let y : unitInterval × P.space → V :=
    fun q => ⟨((1 - q.1.val) * δ) • z q.2, by
      obtain ⟨v, _, hvVal⟩ := hmem q.1 q.2
      exact hvVal ▸ v.property⟩
  have hy : Continuous y :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).smul
      (hz.comp continuous_snd)).subtype_mk _
  let e := B.trivialization i
  let c : unitInterval × P.space → e.baseSet :=
    fun q => ⟨g (y q), (B.trivialization_baseSet i).symm ▸ (hg (y q)).1⟩
  have hc : Continuous c := (g.continuous.comp hy).subtype_mk _
  let H : unitInterval × P.space → (bundlePair A).space :=
    fun q => (e.preimageHomeomorph Subset.rfl).symm (c q, δ • z q.2) |>.val
  have hscaled : Continuous (fun q : unitInterval × P.space => δ • z q.2) :=
    (hz.comp continuous_snd).const_smul δ
  have hH : Continuous H :=
    continuous_subtype_val.comp ((e.preimageHomeomorph Subset.rfl).symm.continuous.comp
      (hc.prodMk hscaled))
  have hHval (q : unitInterval × P.space) :
      H q = ⟨g (y q), e.symm (g (y q)) (δ • z q.2)⟩ := by
    change ((e.preimageHomeomorph Subset.rfl).symm (c q, δ • z q.2)).val = _
    rw [Bundle.Trivialization.preimageHomeomorph_symm_apply, e.mk_symm (c q).property]
  have hH0 (x : P.space) : H (0,x) = graph s (g (y (0,x))) := by
    rw [hHval]
    have hcoord := (hg (y (0,x))).2
    change (e ⟨g (y (0,x)), s (g (y (0,x)))⟩).2 = ((1 - (0 : ℝ)) * δ) • z x at hcoord
    rw [sub_zero, one_mul] at hcoord
    rw [← hcoord, e.symm_apply_apply_mk (c (0,x)).property]
  have hnonzero (x : P.space) (hx : x ∈ P.subspace) : δ • z x ≠ 0 :=
    smul_ne_zero hδ.ne' (Geo0702.ThomData.Spec.positiveCoordinates_ne_zero ⟨x.down, hx⟩)
  have hHnz (t : unitInterval) (x : P.space) (hx : x ∈ P.subspace) :
      H (t,x) ∈ (bundlePair A).subspace := by
    apply (mem_punctured A _).2
    rw [hHval]
    let := B.linear i
    change e.symm (c (t,x)).val (δ • z x) ≠ 0
    rw [← e.linearEquivAt_symm_apply (R := ℝ) _ (c (t,x)).property]
    exact ((e.linearEquivAt ℝ _ (c (t,x)).property).symm.map_ne_zero_iff).2 (hnonzero x hx)
  let d : P ⟶ zeroPair s :=
    ⟨TopCat.ofHom ⟨fun x => g (y (0,x)), g.continuous.comp
      (hy.comp (continuous_const.prodMk continuous_id))⟩,
      fun x hx => (mem_punctured A (graph s (g (y (0,x))))).1 (hH0 x ▸ hHnz 0 x hx)⟩
  let Q := (LinearEquiv.smulOfNeZero ℝ (Euclidean r) δ hδ.ne').trans
    (B.fiberCoordinates i p.val hi).symm
  let b : Module.Basis (Fin r) ℝ (E p.val) := Module.Basis.ofEquivFun Q.symm
  have hb : b.equivFun.symm = Q := by
    have hb' : b.equivFun = Q.symm := by ext q j; rfl
    rw [hb', LinearEquiv.symm_symm]
  refine ⟨b, d, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨v, hvU, hvVal⟩ := hmem 0 x
    change g (y (0,x)) ∈ U
    have hEq : v = y (0,x) := Subtype.ext hvVal
    exact hEq ▸ hvU
  · intro x
    change g (y (0,x)) = p.val ↔ z x = 0
    constructor
    · intro h
      have hcoord := (hg (y (0,x))).2
      rw [h.trans hg0.symm, (hg ⟨0, hv⟩).2] at hcoord
      change (0 : Euclidean r) = ((1 - (0 : ℝ)) * δ) • z x at hcoord
      rw [sub_zero, one_mul] at hcoord
      exact (smul_eq_zero.mp hcoord.symm).resolve_left hδ.ne'
    · intro h
      have hy₀ : y (0,x) = ⟨0, hv⟩ := Subtype.ext (by simp [y, h])
      rw [hy₀, hg0]
  · refine ⟨{ homotopy := ?_, preserves := ?_ }⟩
    · refine { toFun := H, continuous_toFun := hH, map_zero_left := hH0, map_one_left := ?_ }
      intro x
      rw [hHval]
      have hy₁ : y (1,x) = ⟨0, hv⟩ := Subtype.ext (by simp [y])
      change (⟨g (y (1,x)), e.symm (g (y (1,x))) (δ • z x)⟩ : (bundlePair A).space) =
        ⟨p.val, b.equivFun.symm (z x)⟩
      rw [hy₁, hg0, hb]
      rfl
    · exact fun t x => hHnz t x.val x.property

/-- The normal simplex and pair homotopy in the full ambient manifold. -/
theorem exists_normalSimplex_homotopy (B : SmoothVectorBundle S r ι E)
    (s : ∀ p, E p) (hs : IsSmoothMap S B.totalManifold (graph s))
    (ht : JointGeometry.ZeroLocus.Specs.IsTransverse B s) (hS : boundary S = ∅) (p : zeros s) :
    let A := Geo0702.ThomData.Spec.ofSmoothBundle B
    let hsc : Continuous (graph (r := r) s) := continuous_iff_continuousAt.mpr fun x => (hs x).1
    ∃ (b : Module.Basis (Fin r) ℝ (E p.val)) (d : liftedSimplex.{u} r ⟶ zeroPair s),
      Nonempty (P202Specs.PrismHomotopy.PairHomotopy
        (d ≫ sectionPairMap A s hsc) (fiberSimplex A p.val b)) := by
  dsimp only
  obtain ⟨b, d, _, _, h⟩ :=
    exists_normalSimplex_homotopy_in B s hs ht hS p Set.univ isOpen_univ (Set.mem_univ _)
  exact ⟨b, d, h⟩
end VerticalDerivative

/-- The smooth zero set is the inverse image of the embedded zero section.
Its compactness comes from closedness in the original compact base. -/
theorem exists_closed_embedded_zeros (B : SmoothVectorBundle S r ι E) (s : ∀ p, E p)
    (hS : IsClosedManifold S) (hs : IsSmoothMap S B.totalManifold (graph s))
    (ht : JointGeometry.ZeroLocus.Specs.IsTransverse B s) :
    ∃ T : Manifold (n - r) a (zeros s),
      IsClosedManifold T ∧ IsSmoothEmbedding T S Subtype.val := by
  let z : M → TotalSpace (Euclidean r) E := graph (fun q => (0 : E q))
  let W := Set.range z
  have hz := section_isSmoothEmbedding B (fun q => (0 : E q)) B.zero_smooth
  obtain ⟨h, hh⟩ := hz.2.2.2
  obtain ⟨R, hR₀, hRb⟩ := transport_embedded S B.totalManifold z hz h
  have hrange : z ∘ h.symm = (Subtype.val : W → TotalSpace (Euclidean r) E) := by
    funext p
    exact (hh (h.symm p)).symm.trans (congrArg Subtype.val (h.apply_symm_apply p))
  have hR : IsSmoothEmbedding R B.totalManifold Subtype.val := hrange ▸ hR₀
  have hRb' : intrinsicBoundary R = ∅ := by
    simpa only [hS.2, Set.preimage_empty] using hRb
  have hcomp : (Subtype.val : W → TotalSpace (Euclidean r) E) ∘ h = z := funext hh
  have hhSmooth : IsSmoothMap S R h :=
    smooth_factor_of_immersion S R B.totalManifold Subtype.val hR.1 hR.2.2.1 h h.continuous
      (hcomp.symm ▸ B.zero_smooth)
  obtain ⟨SB, hSB⟩ := SmoothManifolds.BoundaryRegularLevels.natural_boundary_exists S
  have hset : graph s ⁻¹' W = zeros s := by
    ext p
    constructor
    · rintro ⟨q, hq⟩
      have hqp : q = p := congrArg TotalSpace.proj hq
      subst q
      exact (TotalSpace.mk_injective p hq).symm
    · intro hp
      exact ⟨p, congrArg (fun v : E p => (⟨p, v⟩ : TotalSpace (Euclidean r) E)) hp.symm⟩
  have htr : SmoothManifolds.TransversePreimageData.IsTransverse S B.totalManifold R (graph s) := by
    intro p hp L I hL hI
    have hp₀ : p ∈ zeros s := hset ▸ (show p ∈ graph s ⁻¹' W from hp)
    have hhval : h p = (⟨graph s p, hp⟩ : W) := by
      apply Subtype.ext
      exact (hh p).trans
        (congrArg (fun v : E p => (⟨p, v⟩ : TotalSpace (Euclidean r) E)) hp₀.symm)
    have hback : IsSmoothMap R S h.symm := by
      have hπ : (TotalSpace.proj : TotalSpace (Euclidean r) E → M) ∘
          (Subtype.val : W → TotalSpace (Euclidean r) E) = h.symm := by
        rw [← hrange]
        rfl
      rw [← hπ]
      exact manifoldContDiff_comp _ _ _ _ B.totalManifold.smoothStructure.property.1.1
        Subtype.val TotalSpace.proj hR.1 B.projection_smooth
    let d : JointGeometry.Smooth.Diffeomorph S R := ⟨h.toEquiv, hhSmooth, hback⟩
    obtain ⟨D', hD'⟩ := differential_diffeomorph S R d p
    obtain ⟨K, hK, hKu⟩ := differential_exists S B.totalManifold z B.zero_smooth p
    have hID : IsDifferential R B.totalManifold Subtype.val (h p)
        (((JointGeometry.ZeroLocus.Specs.tangentTransport B.totalManifold
            (congrArg Subtype.val hhval.symm)).toLinearMap.comp I).comp
          (JointGeometry.ZeroLocus.Specs.tangentTransport R hhval).toLinearMap) := by
      exact differential_at_congr R B.totalManifold Subtype.val hhval I hI
    let J := (((JointGeometry.ZeroLocus.Specs.tangentTransport B.totalManifold
        (congrArg Subtype.val hhval.symm)).toLinearMap.comp I).comp
      (JointGeometry.ZeroLocus.Specs.tangentTransport R hhval).toLinearMap)
    have hJ := differential_comp S R B.totalManifold h Subtype.val hhSmooth hR.1 p
      D'.toLinearMap J hD' hID
    have hK' := differential_congr S B.totalManifold hcomp p _ hJ
    have heq := hKu _ hK'
    have hLI := ht ⟨p, hp₀⟩ L K hL hK
    -- The inserted transports at p cancel, so the zero-section image is range I.
    rw [← heq] at hLI
    let A := (JointGeometry.ZeroLocus.Specs.tangentTransport B.totalManifold
      (congrArg (fun v : E p => (⟨p, v⟩ : TotalSpace (Euclidean r) E)) hp₀.symm)).toLinearMap
    let C := (JointGeometry.ZeroLocus.Specs.tangentTransport B.totalManifold (congrFun hcomp p)).toLinearMap
    let F := (JointGeometry.ZeroLocus.Specs.tangentTransport B.totalManifold (congrArg Subtype.val hhval.symm)).toLinearMap
    let U := D'.trans (JointGeometry.ZeroLocus.Specs.tangentTransport R hhval)
    have hACF : (A.comp C).comp F = LinearMap.id := by
      unfold A C F
      rw [tangentTransport_comp, tangentTransport_comp]
      rfl
    have hKI : LinearMap.range (A.comp (C.comp (J.comp D'.toLinearMap))) =
        LinearMap.range I := by
      change LinearMap.range ((((A.comp C).comp F).comp I).comp U.toLinearMap) =
        LinearMap.range I
      rw [hACF, LinearMap.id_comp, LinearMap.range_comp_of_range_eq_top _ U.range]
    change LinearMap.range L ⊔ LinearMap.range (A.comp (C.comp (J.comp D'.toLinearMap))) =
      ⊤ at hLI
    rwa [hKI] at hLI
  have htrB : SmoothManifolds.TransversePreimageData.IsTransverse SB B.totalManifold R
      (fun q => graph s q.val) := by
    intro q
    have hq := q.property
    simp only [hS.2, Set.mem_empty_iff_false] at hq
  obtain ⟨T, hT, hTb, _⟩ := transverse_preimage_structure S B.totalManifold W R (graph s)
    SB (bundle_boundary_eq_empty B hS.2) hRb' hR hs hSB htr htrB
  let := S.topologicalManifold.hausdorff
  let := hS.1
  rw [← hset]
  have hclosed : IsClosed (graph s ⁻¹' W) := hset.symm ▸
    isClosed_zeros (Geo0702.ThomData.Spec.ofSmoothBundle B) s
      (continuous_iff_continuousAt.mpr fun p => (hs p).1)
  have hCompact : CompactSpace (graph s ⁻¹' W) := isCompact_iff_compactSpace.mp hclosed.isCompact
  have hTclosed : IsClosedManifold T :=
    ⟨hCompact, hTb.trans (by simp only [hS.2, Set.preimage_empty])⟩
  let Result (dim : ℕ) : Prop := ∃ T : Manifold dim a (graph s ⁻¹' W),
    IsClosedManifold T ∧ IsSmoothEmbedding T S Subtype.val
  have hex : Result (n - (n + r - n)) := ⟨T, hTclosed, hT⟩
  have hdim : n - (n + r - n) = n - r := by omega
  change Result (n - r)
  exact hdim ▸ hex

/-- At a zero, the two section differentials have image dimensions at most n.
Transversality forces their sum to fill the (n+r)-dimensional tangent space. -/
theorem rank_le_of_zero (B : SmoothVectorBundle S r ι E) (s : ∀ p, E p)
    (hs : IsSmoothMap S B.totalManifold (graph s)) (ht : IsTransverse B s)
    (p : zeros s) : r ≤ n := by
  obtain ⟨L, hL, _⟩ := differential_exists S B.totalManifold (graph s) hs p.val
  obtain ⟨K, hK, _⟩ := differential_exists S B.totalManifold
    (graph (fun q => (0 : E q))) B.zero_smooth p.val
  have heq : graph (r := r) s p.val = graph (r := r) (fun q => (0 : E q)) p.val :=
    congrArg (fun z : E p.val => (⟨p.val, z⟩ : TotalSpace (Euclidean r) E)) p.property
  let J := (JointGeometry.ZeroLocus.Specs.tangentTransport B.totalManifold heq.symm).toLinearMap.comp K
  have htop : LinearMap.range L ⊔ LinearMap.range J = ⊤ := ht p L K hL hK
  let := (tangent_dimension S p.val).1
  let := (tangent_dimension B.totalManifold (graph s p.val)).1
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (K := ℝ) (V := TangentSpace B.totalManifold (graph s p.val))
    (LinearMap.range L) (LinearMap.range J)
  rw [htop, finrank_top, (tangent_dimension B.totalManifold (graph s p.val)).2] at h
  have hL' := L.finrank_range_le
  have hJ' := J.finrank_range_le
  rw [(tangent_dimension S p.val).2] at hL' hJ'
  omega

theorem zeros_eq_empty_of_lt_rank (B : SmoothVectorBundle S r ι E) (s : ∀ p, E p)
    (hs : IsSmoothMap S B.totalManifold (graph s)) (ht : IsTransverse B s)
    (hr : n < r) : zeros s = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun p hp =>
    (not_le_of_gt hr) (rank_le_of_zero B s hs ht ⟨p, hp⟩)

theorem transverseZeroManifold : JointGeometry.ZeroLocus.Specs.transverseZeroManifoldType.{u,v} := by
  intro n r a M _ S ι E _ _ _ B s hS hs ht
  refine ⟨fun hr => zeros_eq_empty_of_lt_rank B s hs ht hr, ?_⟩
  obtain ⟨T, hc, hi⟩ := exists_closed_embedded_zeros B s hS hs ht
  exact ⟨T, hc, hi, transverse_normalIdentification B s hs ht T hi⟩


end Smooth

end JointGeometry.ZeroLocus_NormalGeometry
