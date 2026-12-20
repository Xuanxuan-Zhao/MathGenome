import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LeafContinuation
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ProductMetric
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.JointMap
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.RelativeManifoldApproximation
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Geo0702.Holonomy.JointMap

open Set Filter unitInterval
open scoped Topology
open SmoothManifolds (differential differential_exists differential_spec differential_comp)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.LeafData SmoothManifolds.CoveringData
  SmoothManifolds.MaximalFlowData SmoothManifolds.PathIntegrationData
open Geo0701.Specs.UniversalDeck (Total projection distinguished)
open P202.MetricData P202.ConnectionData P202.CompletenessData P202.GeodesicData
  P202.ExponentialJacobiData P202.KillingHopfData
open P202Specs.Topology (SubgroupCover Pi1 PathClass)
open Specs.Geo0702.Core.Geodesics
open Specs.Geo0702.Core.TransportData (basedTransportValue)
open Specs.Geo0702.Holonomy.LeafContinuation (MarkedLeaf)
open Specs.Geo0702.Holonomy.LeafShift (geodesicEnd HasRectangleEndpoints)
open Specs.Geo0702.Holonomy.JointMap
open Specs.Geo0702.Holonomy.SplittingLeaves (tangentDistribution)
open Specs.Geo0702.Holonomy.LocalProduct (IsOrthogonalSplitting)
open Specs.Geo0702.Holonomy.TransverseTransport (IsImagePath HasLocalSmoothTransportFrames)
open TransverseTransport (imagePath imagePath_spec coverPathClass coverPathClass_mkClass)

universe u

attribute [local instance] leafTopology

private theorem mk_coverPathClass {X : Type u} [TopologicalSpace X] {x : X} (b : Total x) :
    SubgroupCover.mkClass ⊥ (coverPathClass b) = b := by
  rcases b with ⟨y, q⟩
  induction q using Quotient.inductionOn
  rfl

open P202.Topology.SubgroupCoverConstruction (prefixLift)

/-- Extending a representative by the projection of a path on the cover
produces the class of its final point. -/
private theorem coverPath_append {X : Type u} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (hsemi : P202Specs.Topology.SemilocallySimplyConnected X) {x y : X}
    (hcov : IsCoveringMap (projection x)) (c : PathClass x y) {d : Total x}
    (q : Path (SubgroupCover.mkClass (⊥ : Subgroup (Pi1 X x)) c) d) :
    SubgroupCover.mkClass ⊥ (c.trans (.mk (q.map hcov.continuous))) = d := by
  induction c using Path.Homotopic.Quotient.ind with
  | mk a =>
    obtain ⟨hcont, hzero, hone, hproj⟩ := prefixLift X hsemi x y ⊥ a
    let prev : Path (SubgroupCover.basepoint (⊥ : Subgroup (Pi1 X x)))
        (SubgroupCover.mk ⊥ a) := ⟨⟨_, hcont⟩, hzero, hone⟩
    have hp : prev.map hcov.continuous = a := by
      ext t
      exact hproj t
    let r := a.trans (q.map hcov.continuous)
    have hmap : (prev.trans q).map hcov.continuous = r := by
      rw [Path.map_trans, hp]
    obtain ⟨hrcont, hrzero, hrone, hrproj⟩ := prefixLift X hsemi x (projection x d) ⊥ r
    have hm : (prev.trans q : I → Total x) = SubgroupCover.prefixClasses ⊥ r :=
      hcov.eq_of_comp_eq (prev.trans q).continuous hrcont
        (funext fun t => (congrArg (fun h : Path x (projection x d) => h t) hmap).trans
          (hrproj t).symm) 0 ((prev.trans q).source.trans hrzero.symm)
    exact hrone.symm.trans ((congrFun hm 1).symm.trans (prev.trans q).target)

section Geometry

variable {n k l : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
  {E : BundleData.SmoothSubbundle (tangentBundle S) k}
  {F : BundleData.SmoothSubbundle (tangentBundle S) l}
  {A D : Set (ModelChart n .euclidean M)} {p : M}
  (R : MarkedLeaf g F D p) (first : (y : leafSet D l p) → MarkedLeaf g E A y.val)
  (B : ShiftFamily first)

private def joint (ab : (first R.point).Space × R.Space) : M :=
  (first (projection R.point ab.2)).ambient (B (coverPathClass ab.2) ab.1)

private theorem joint_spec : IsJointMap R first B (joint R first B) := by
  intro y c a
  change (first y).ambient (B (coverPathClass (SubgroupCover.mkClass ⊥ c)) a) = _
  rw [coverPathClass_mkClass]
  rfl

variable {R first B}

private theorem joint_first_axis (hB : IsContinuation R first B) (a : (first R.point).Space) :
    joint R first B (a, R.mark) = (first R.point).ambient a := by
  change joint R first B (a, SubgroupCover.mkClass ⊥ (.refl R.point)) = _
  rw [joint_spec R first B (.refl R.point)]
  change (first R.point).ambient (B (.refl R.point) a) = _
  rw [hB.refl]
  rfl

private theorem joint_second_axis (hB : IsContinuation R first B) (b : R.Space) :
    joint R first B ((first R.point).mark, b) = R.ambient b := by
  unfold joint
  rw [hB.mark]
  exact (first (projection R.point b)).point_val


/-- The path-class continuation supplied by the first-leaf shifts satisfies
the data needed for the joint map. -/
theorem continuation_exists [ConnectedSpace M]
    (hg : LengthMetricComplete g) (hsplit : IsOrthogonalSplitting g E F)
    (hE : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) E)
    (hF : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) F)
    (hA : IsCountableAdaptedAtlas (tangentDistribution E) A)
    (hD : IsCountableAdaptedAtlas (tangentDistribution F) D)
    (R : MarkedLeaf g F D p) (first : (y : leafSet D l p) → MarkedLeaf g E A y.val) :
    ∃ B : ShiftFamily first, IsContinuation R first B := by
  obtain ⟨B, hm, hi, hr, ht, _, hd⟩ :=
    LeafContinuation.leafContinuation g hg E F hsplit hE hF A D hA hD p R first
  exact ⟨@B, ⟨@hm, @hi, hr, @ht,
    fun β γ hγ w => hd β γ hγ (hi (.mk β.toPath)).1.1.1 w⟩⟩
open private leaf_differential_range from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LeafCompleteness

private theorem ambient_differential_range {x : M} (L : MarkedLeaf g E A x) (a : L.Space) :
    LinearMap.range (differential L.cover S L.ambient L.ambient_smooth a) = E.fiber (L.ambient a) := by
  obtain ⟨J, hJ⟩ := SmoothManifolds.Tensors.local_diffeomorphism_differential
    L.cover L.leaf (projection L.point) L.coverIsometry.1
  let H := differential L.leaf S Subtype.val L.integral.1 (projection L.point a)
  have hc := differential_comp L.cover L.leaf S (projection L.point) Subtype.val
    L.covering.2.1 L.integral.1 a (J a).toLinearMap H (hJ a) (differential_spec _ _ _ _ _)
  obtain ⟨J₀, _, hI⟩ := differential_exists L.cover S L.ambient L.ambient_smooth a
  rw [hI _ (differential_spec _ _ _ _ _), ← hI _ hc,
    LinearMap.range_comp_of_range_eq_top _ (J a).range]
  exact leaf_differential_range L.integral L.integral.1 _

open private basedPath_on_cover terminal_rectangle castTangent_trans from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LeafShift

private theorem transverseTransport (hsplit : IsOrthogonalSplitting g E F)
    (hE : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) E)
    (hF : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) F)
    {x : M} (L : MarkedLeaf g E A x) :
    ∃ Q : (a : L.Space) → F.fiber L.point.val ≃ₗ[ℝ] F.fiber (L.ambient a),
      HasLocalSmoothTransportFrames F Subtype.val L.cover Q ∧ RepresentsTransport L Q :=
  TransverseTransport.smoothCoverTransport g (leviCivitaConnectionValue g) E F
    (Geo0702.leviCivitaConnection_spec g) hsplit hE hF Subtype.val L.integral.1
    (leaf_differential_range L.integral L.integral.1) L.point L.cover L.covering

private theorem shift_formula [ConnectedSpace M] (hg : LengthMetricComplete g)
    (hsplit : IsOrthogonalSplitting g E F)
    (hE : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) E)
    (hF : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) F)
    (hA : IsCountableAdaptedAtlas (tangentDistribution E) A)
    (hB : IsContinuation R first B)
    {x y : leafSet D l p} (v : TangentSpace S x.val) (hv : v ∈ F.fiber x.val)
    (hy : geodesicEnd g x.val v = y.val) (β : BasedPath R.leaf 0 1 x y)
    (hβ : ∀ t : I, (β.val t).val = ((riemannianGeodesicFamilyValue g).curve ⟨x.val, v⟩ t).1)
    (Q : (a : (first x).Space) → F.fiber (first x).point.val ≃ₗ[ℝ] F.fiber ((first x).ambient a))
    (hQ : RepresentsTransport (first x) Q) (a : (first x).Space)
    (v' : F.fiber (first x).point.val)
    (hv' : v'.val = castTangent S (first x).point_val.symm v) :
    (first y).ambient (B (.mk β.toPath) a) =
      geodesicEnd g ((first x).ambient a) (Q a v').val := by
  let γ := imagePath R.integral.1 β
  obtain ⟨J, hJm, hJ, hd, f, hrect, hf⟩ := LeafContinuation.geodesicShift hg hsplit hE hF hA
    v hv hy (first x) (first y) γ hβ
  have he := LeafContinuation.basedIsometry_eq_of_markedDifferential
    (first x) (first y) (B (.mk β.toPath)) J (hB.isometry _) hJ (hB.mark _) hJm
    (fun w => (hB.markedTransport β γ (imagePath_spec _ _) w).trans (hd w).symm)
  obtain ⟨α, hα⟩ := basedPath_on_cover (first x).metric (first x).point a
  let η := imagePath (first x).integral.1 α
  have hr := hrect _ α η (imagePath_spec _ _)
  rw [hα] at hr
  have ht := hQ α η (imagePath_spec _ _) v'
  change ((projection (first y).point) (B (.mk β.toPath) a)).val = _
  rw [he, hf, hr, terminal_rectangle]
  rw [← hv']
  let run : Phase S → M := fun q => ((riemannianGeodesicFamilyValue g).curve q 1).1
  exact (congrArg (geodesicEnd g ((first x).ambient a)) ht.symm).trans
    (congrArg (fun q => run ⟨(first x).ambient q, (Q q v').val⟩) hα)

open private verticalPath from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LeafShift
open private imagePath_toPath from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.TransverseTransport

private theorem cover_complete [ConnectedSpace M] (hg : LengthMetricComplete g)
    (hF : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) F)
    (hD : IsCountableAdaptedAtlas (tangentDistribution F) D) (R : MarkedLeaf g F D p) :
    LengthMetricComplete R.coverMetric := by
  letI := R.connected
  letI : SimplyConnectedSpace (Total R.point) := (UniversalCover.smoothCover R.leaf R.point).1
  have hl := LeafCompleteness.intrinsicLeaf_complete g F hF hg D hD p R.leaf R.metric
    R.connected R.plaques R.integral R.integral.1 R.induced
  have hc := (P202.Topology.coveringBridge R.Space (leafSet D l p) (projection R.point)).mpr
    ⟨R.covering.1, (UniversalCover.smoothCover R.leaf R.point).2.1⟩
  exact (Geo0702.componentwiseComplete_iff R.coverMetric).mp
    (P202.Geometry.CoveringMetricCompleteness.componentwiseComplete_of_covering
      R.coverMetric R.metric (projection R.point) hc R.coverIsometry
      ((Geo0702.componentwiseComplete_iff R.metric).mpr hl))

private theorem comp_differential {d e j : ℕ} {X Y Z : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {V : SmoothManifold d .euclidean X} {W : SmoothManifold e .euclidean Y}
    {T : SmoothManifold j .euclidean Z} {f : X → Y} {s : Y → Z}
    (hf : IsSmoothMap V W f) (hs : IsSmoothMap W T s) (hh : IsSmoothMap V T (s ∘ f)) (x : X) :
    differential V T (s ∘ f) hh x =
      (differential W T s hs (f x)).comp (differential V W f hf x) := by
  obtain ⟨J₀, _, hI⟩ := differential_exists V T (s ∘ f) hh x
  exact (hI _ (differential_spec _ _ _ _ _)).trans
    (hI _ (differential_comp V W T f s hf hs x _ _
      (differential_spec _ _ _ _ _) (differential_spec _ _ _ _ _))).symm

private theorem projected_geodesic [ConnectedSpace M] (hg : LengthMetricComplete g)
    (hF : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) F)
    (R : MarkedLeaf g F D p) (hR : LengthMetricComplete R.coverMetric)
    (b : R.Space) (w : TangentSpace R.cover b) :
    ∀ t, R.ambient ((riemannianGeodesicFamilyValue R.coverMetric).curve ⟨b, w⟩ t).1 =
      ((riemannianGeodesicFamilyValue g).curve ⟨R.ambient b,
        differential R.cover S R.ambient R.ambient_smooth b w⟩ t).1 := by
  letI := R.connected
  letI : SimplyConnectedSpace (Total R.point) := (UniversalCover.smoothCover R.leaf R.point).1
  let q := (riemannianGeodesicFamilyValue R.coverMetric).curve ⟨b, w⟩
  let C := leviCivitaConnectionValue R.coverMetric
  let K := leviCivitaConnectionValue R.metric
  let W := leviCivitaConnectionValue g
  have hq : IsGeodesicOn R.cover C univ q := by
    have h := (riemannianGeodesicFamily_spec R.coverMetric ⟨b, w⟩).2.2.1
    rwa [complete_geodesicDomain R.coverMetric hR] at h
  let r := P202.Geometry.CompleteLocalIsometry.mapPhase R.coverMetric R.metric
    (projection R.point) R.coverIsometry q
  have hr : IsGeodesicOn R.leaf K univ r :=
    P202.Geometry.CompleteLocalIsometry.localIsometry_geodesic R.coverMetric R.metric
      (projection R.point) R.coverIsometry C K
      (Geo0702.leviCivitaConnection_spec R.coverMetric) (Geo0702.leviCivitaConnection_spec R.metric) hq
  let m (v : Phase R.leaf) : Phase S :=
    ⟨v.1.val, differential R.leaf S Subtype.val R.integral.1 v.1 v.2⟩
  have hm : IsGeodesicOn S W univ (m ∘ r) :=
    LocalProduct.leaves_totally_geodesic g R.metric W K F Subtype.val R.integral.1
      (Geo0702.leviCivitaConnection_spec g) (Geo0702.leviCivitaConnection_spec R.metric)
      hF (leaf_differential_range R.integral R.integral.1) R.induced univ isOpen_univ r hr
  let v : Phase S := ⟨R.ambient b, differential R.cover S R.ambient R.ambient_smooth b w⟩
  have hinit : (m ∘ r) 0 = v := by
    have hq0 : q 0 = ⟨b, w⟩ := (riemannianGeodesicFamily_spec R.coverMetric ⟨b, w⟩).2.1
    change m ⟨projection R.point (q 0).1,
      differential R.cover R.leaf (projection R.point) R.coverIsometry.1.1 (q 0).1 (q 0).2⟩ = v
    rw [hq0]
    let I₁ := differential R.cover R.leaf (projection R.point) R.coverIsometry.1.1 b
    let I₂ := differential R.leaf S Subtype.val R.integral.1 (projection R.point b)
    let I₃ := differential R.cover S R.ambient R.ambient_smooth b
    change (⟨R.ambient b, I₂ (I₁ w)⟩ : Phase S) = ⟨R.ambient b, I₃ w⟩
    have he : I₃ = I₂.comp I₁ :=
      comp_differential R.coverIsometry.1.1 R.integral.1 R.ambient_smooth b
    exact congrArg (fun u : TangentSpace S (R.ambient b) => (⟨R.ambient b, u⟩ : Phase S))
      (congrArg (fun J : TangentSpace R.cover b →ₗ[ℝ] TangentSpace S (R.ambient b) => J w) he.symm)
  let J := D13Unified.OpenTimeInterval.whole
  have he := ((riemannianGeodesicFamily_spec g v).2.2.2 J (m ∘ r)
    (mem_univ 0) hinit hm).2
  intro t
  exact congrArg Sigma.fst (he (mem_univ t)).symm

open private castTangent_mem from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.MixedRectangle

/-- Appending a second-factor geodesic acts by the terminal edge of the
mixed rectangle at every point of the first-factor cover. -/
private theorem extension_formula [ConnectedSpace M] (hg : LengthMetricComplete g)
    (hsplit : IsOrthogonalSplitting g E F)
    (hE : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) E)
    (hF : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) F)
    (hA : IsCountableAdaptedAtlas (tangentDistribution E) A)
    (hB : IsContinuation R first B) (hR : LengthMetricComplete R.coverMetric)
    {y : leafSet D l p} (c : PathClass R.point y)
    (Q : (a : (first y).Space) → F.fiber (first y).point.val ≃ₗ[ℝ] F.fiber ((first y).ambient a))
    (hQ : RepresentsTransport (first y) Q)
    (a : (first R.point).Space) (w : TangentSpace R.cover (SubgroupCover.mkClass ⊥ c)) :
    let b : R.Space := SubgroupCover.mkClass ⊥ c
    let u := differential R.cover S R.ambient R.ambient_smooth b w
    ∀ (v : F.fiber (first y).point.val),
      v.val = castTangent S (first y).point_val.symm u →
      joint R first B (a, geodesicEnd R.coverMetric b w) =
        geodesicEnd g ((first y).ambient (B c a)) (Q (B c a) v).val := by
  intro b u v hv
  letI := R.connected
  letI : SimplyConnectedSpace (Total R.point) := (UniversalCover.smoothCover R.leaf R.point).1
  letI := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace R.leaf.topologicalManifold
  let d := geodesicEnd R.coverMetric b w
  let q := verticalPath R.coverMetric hR b w
  let β := imagePath R.covering.2.1 q
  have hmap : q.toPath.map (R.covering.1.continuous) = β.toPath :=
    (imagePath_toPath R.covering.2.1 q).symm
  have ha := coverPath_append (P202.Geometry.BonnetMyers.manifold_semilocallySimplyConnected
    R.leaf) R.covering.1 c q.toPath
  rw [hmap] at ha
  have hβ (t : I) : (β.val t).val = ((riemannianGeodesicFamilyValue g).curve ⟨y.val, u⟩ t).1 :=
    (congrArg Subtype.val (imagePath_spec _ q t)).trans (projected_geodesic hg hF R hR b w t)
  have hu : u ∈ F.fiber y.val := by
    change u ∈ F.fiber (R.ambient b)
    rw [← ambient_differential_range R b]
    exact LinearMap.mem_range_self _ _
  have h := shift_formula hg hsplit hE hF hA hB u hu (hβ 1).symm β hβ Q hQ (B c a) v hv
  calc
    joint R first B (a, d) = joint R first B (a, SubgroupCover.mkClass ⊥ (c.trans (.mk β.toPath))) :=
      congrArg (fun e => joint R first B (a, e)) ha.symm
    _ = _ := by
      rw [joint_spec R first B (c.trans (.mk β.toPath))]
      change (first _).ambient (B (c.trans (.mk β.toPath)) a) = _
      rw [hB.trans]
      exact h

open Specs.Geo06.ProductTangentSpaces (IsOrdinaryProduct)
open P202.Geometry.ExponentialNormalCoordinates
open SmoothManifolds.TangentBundle (chartFiber chartFiber_smoothAt chartFiber_eq
  lift_smoothAt_of_coeff euclidean_add_smoothAt euclidean_smul_smoothAt)

private theorem linear_postcomp_at {d m r : ℕ} {X : Type u} [TopologicalSpace X]
    {W : SmoothManifold d .euclidean X} {f : X → Euclidean m} {x : X}
    (hf : ManifoldContDiffToEuclideanAt ⊤ W.smoothStructure.val f x)
    (A : Euclidean m →L[ℝ] Euclidean r) :
    ManifoldContDiffToEuclideanAt ⊤ W.smoothStructure.val (A ∘ f) x := by
  refine ⟨A.continuous.continuousAt.comp hf.1, ?_⟩
  intro c hc hx
  obtain ⟨U, hU, hpU, H, hH, hEq⟩ := hf.2 c hc hx
  exact ⟨U, hU, hpU, A ∘ H, A.contDiff.comp_contDiffOn hH, hEq.fun_comp A⟩

/-- Use inverse exponential coordinates on the second-factor cover. In
a local frame for the transported summand, the coefficients are linear
in those coordinates and the frame is evaluated at the varying first argument. -/
private theorem joint_smooth_at [ConnectedSpace M] (hg : LengthMetricComplete g)
    (hsplit : IsOrthogonalSplitting g E F)
    (hE : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) E)
    (hF : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) F)
    (hA : IsCountableAdaptedAtlas (tangentDistribution E) A)
    (hB : IsContinuation R first B) (hR : LengthMetricComplete R.coverMetric)
    {T : SmoothManifold (k + l) .euclidean ((first R.point).Space × R.Space)}
    (hT : IsOrdinaryProduct (first R.point).cover R.cover T)
    (a : (first R.point).Space) {y : leafSet D l p} (c : PathClass R.point y) :
    ManifoldSmoothAt T.smoothStructure.val S.smoothStructure.val (joint R first B)
      (a, SubgroupCover.mkClass ⊥ c) := by
  let b : R.Space := SubgroupCover.mkClass ⊥ c
  let L := first y
  let q₀ := (a, b)
  let D₂ := differential R.cover S R.ambient R.ambient_smooth b
  have hD₂ : LinearMap.range D₂ = F.fiber y.val := ambient_differential_range R b
  let U : TangentSpace R.cover b →ₗ[ℝ] F.fiber L.point.val :=
    ((castTangent S L.point_val.symm).toLinearMap.comp D₂).codRestrict _ fun w =>
      (castTangent_mem F L.point_val.symm (D₂ w)).mpr (hD₂ ▸ LinearMap.mem_range_self D₂ w)
  obtain ⟨Q, hframe, hQ⟩ := transverseTransport hsplit hE hF L
  let j : (first R.point).Space × R.Space → L.Space := B c ∘ Prod.fst
  let z := L.ambient ∘ j
  have hj : IsSmoothMap T L.cover j := fun q =>
    SmoothManifolds.manifoldContDiffAt_comp (first R.point).cover.smoothStructure.property.1.1
      (hT.1.1 q) ((hB.isometry c).1.1.1 q.1)
  have hz : IsSmoothMap T S z := fun q =>
    SmoothManifolds.manifoldContDiffAt_comp L.cover.smoothStructure.property.1.1
      (hj q) (L.ambient_smooth (j q))
  obtain ⟨e, he, hb⟩ := R.cover.smoothStructure.property.1.1 b
  let K := (tangentStructure R.cover).fiberCoordinates.equiv e he b hb
  obtain ⟨h, h0, hcenter, _, hexp, hforward, hback⟩ := fiberExponential_parametrization
    (leviCivitaConnectionValue R.coverMetric) (riemannianGeodesicFamilyValue R.coverMetric)
    (riemannianGeodesicFamily_spec R.coverMetric) b K
  have hbt : b ∈ h.target := hcenter ▸ h.map_source h0
  let w (q : (first R.point).Space × R.Space) := U (K.symm (h.symm q.2))
  let V (q : (first R.point).Space × R.Space) := (Q (j q) (w q)).val
  let W := fun q => (⟨z q, V q⟩ : Phase S)
  have hcoord := SmoothManifolds.RelativeManifoldApproximation.smoothEuclideanAt_comp T R.cover
    (hT.1.2.1 q₀) (hback b hbt)
  obtain ⟨O, hO, J, hJ, hmap, hjo, s, P, _, heq⟩ := hframe.2 (j q₀)
  let B₀ := tangentStructure S
  obtain ⟨d, hd, hzd⟩ := S.smoothStructure.property.1.1 (z q₀)
  let sv (i : Fin l) := SmoothManifolds.SectionExtension.totalSection (s i).val
  let C (i : Fin l) := fun q => chartFiber B₀ d hd (⟨z q, sv i (z q)⟩ : Phase S)
  have hs (i : Fin l) : ManifoldContDiffToEuclideanAt ⊤ T.smoothStructure.val (C i) q₀ := by
    have hsm := SmoothManifolds.SectionExtension.totalSection_smooth (tangentBundle S) hJ _
      (s i).property _ (hmap hjo)
    have hp := SmoothManifolds.manifoldContDiffAt_comp S.smoothStructure.property.1.1
      (hz q₀) hsm
    apply chartFiber_smoothAt S B₀ T _ q₀ d hd hzd
    exact SmoothManifolds.manifoldContDiffAt_comp (tangentBundle S).totalManifold.smoothStructure.property.1.1
      hp ((tangentRealization S).smooth_to_original _)
  let W₀ := U.comp K.symm.toLinearMap
  let J₀ := P.toLinearMap.comp W₀
  let scalar (i : Fin l) : Euclidean l →ₗ[ℝ] Euclidean 1 :=
    { toFun := fun x _ => J₀ x i
      map_add' := fun x y => funext fun _ =>
        congrFun (J₀.map_add x y) i
      map_smul' := fun r x => funext fun _ =>
        congrFun (J₀.map_smul r x) i }
  have hscalar (i : Fin l) :
      ManifoldContDiffToEuclideanAt ⊤ T.smoothStructure.val
        (fun q => fun _ : Fin 1 => P (w q) i) q₀ :=
    linear_postcomp_at hcoord (scalar i).toContinuousLinearMap
  have hsum : ∀ index : Finset (Fin l), ManifoldContDiffToEuclideanAt ⊤ T.smoothStructure.val
      (fun q => ∑ i ∈ index, P (w q) i • C i q) q₀ := by
    classical
    intro index
    induction index using Finset.induction_on with
    | empty =>
      exact ⟨continuousAt_const, fun e he hx => ⟨univ, isOpen_univ, mem_univ _,
        fun _ => 0, contDiffOn_const, Eventually.of_forall (by simp)⟩⟩
    | @insert i N hi ih =>
      simpa only [Finset.sum_insert hi] using euclidean_add_smoothAt T _ _ q₀
        (euclidean_smul_smoothAt T _ _ q₀ (hs i) (hscalar i)) ih
  have hW : ManifoldSmoothAt T.smoothStructure.val (phaseManifold S).smoothStructure.val W q₀ := by
    apply lift_smoothAt_of_coeff S B₀ T W q₀ d hd hzd
      (fun q => ∑ i : Fin l, P (w q) i • C i q) (hz q₀) (hsum Finset.univ)
    filter_upwards [(hj q₀).1.preimage_mem_nhds (hO.mem_nhds hjo),
      (hz q₀).1.preimage_mem_nhds (d.open_source.mem_nhds hzd)] with q hq hqd
    change j q ∈ O at hq
    change z q ∈ d.source at hqd
    refine ⟨hqd, ?_⟩
    have hv := heq ⟨j q, hq⟩ (w q)
    let e₀ := B₀.fiberCoordinates.equiv d hd (z q) hqd
    calc
      (∑ i : Fin l, P (w q) i • C i q) =
          ∑ i : Fin l, P (w q) i • e₀ (sv i (z q)) :=
        Finset.sum_congr rfl (fun i _ => congrArg (fun v => P (w q) i • v)
          (chartFiber_eq S B₀ d hd (⟨z q, sv i (z q)⟩ : Phase S) hqd))
      _ = e₀ (∑ i : Fin l, P (w q) i • sv i (z q)) := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ => (e₀.map_smul _ _).symm)
      _ = e₀ (V q) :=
        congrArg e₀ ((Finset.sum_congr rfl (fun i _ => congrArg (fun v => P (w q) i • v)
          (SmoothManifolds.SectionExtension.totalSection_of_mem _ _ (hmap hq)))).trans hv.symm)

  have hdom : W q₀ ∈ P202.ExponentialData.exponentialDomain (riemannianGeodesicFamilyValue g) := by
    change (1 : ℝ) ∈ ((riemannianGeodesicFamilyValue g).interval (W q₀)).carrier
    rw [complete_geodesicDomain g hg]
    trivial
  have hΨ := SmoothManifolds.manifoldContDiffAt_comp (phaseManifold S).smoothStructure.property.1.1
    hW (P202.Geometry.ExponentialNormalCoordinates.exponential_smooth
      _ _ (riemannianGeodesicFamily_spec g) _ hdom)
  apply SmoothManifolds.manifoldContDiffAt_congr hΨ
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    (h.open_target.mem_nhds hbt)] with q hqt
  have hq' : q.2 = geodesicEnd R.coverMetric b (K.symm (h.symm q.2)) :=
    (h.right_inv hqt).symm.trans (hexp (h.map_target hqt))
  change geodesicEnd g (z q) (V q) = joint R first B q
  exact ((extension_formula hg hsplit hE hF hA hB hR c Q hQ q.1
    (K.symm (h.symm q.2)) (w q) rfl).symm).trans
      (congrArg (fun u => joint R first B (q.1, u)) hq'.symm)

private theorem localIsometry_pair {d e : ℕ} {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    {V : SmoothManifold d .euclidean X} {W : SmoothManifold e .euclidean Y}
    {j : RiemannianMetric V} {h : RiemannianMetric W} {f : X → Y}
    (hf : IsLocalIsometry j h f) :
    IsMetricPreserving j h f (differential V W f hf.1.1) := by
  obtain ⟨L, hL, hpres⟩ := hf.2
  intro q v w
  obtain ⟨J, _, hJ⟩ := differential_exists V W f hf.1.1 q
  have he := (hJ _ (differential_spec V W f hf.1.1 q)).trans (hJ _ (hL q)).symm
  rw [he]
  exact hpres q v w

private theorem ambient_pair {x : M} (L : MarkedLeaf g E A x) :
    IsMetricPreserving L.coverMetric g L.ambient
      (differential L.cover S L.ambient L.ambient_smooth) := by
  intro q v w
  have he : differential L.cover S L.ambient L.ambient_smooth q = _ :=
    comp_differential L.covering.2.1 L.integral.1 L.ambient_smooth q
  rw [he]
  exact (L.induced _ _ _).trans (localIsometry_pair L.coverIsometry q v w)

open private basedTransport_tangent_pairing pairing_castTangent from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LeafShift

private theorem transverse_pair [ConnectedSpace M] {x : M} (L : MarkedLeaf g E A x)
    (Q : (a : L.Space) → F.fiber L.point.val ≃ₗ[ℝ] F.fiber (L.ambient a))
    (hQ : RepresentsTransport L Q) (a : L.Space) (v w : F.fiber L.point.val) :
    pairing g (L.ambient a) (Q a v).val (Q a w).val = pairing g L.point.val v.val w.val := by
  obtain ⟨α, hα⟩ := basedPath_on_cover L.metric L.point a
  let γ := imagePath L.integral.1 α
  have ht : pairing g (L.ambient (SubgroupCover.mk ⊥ α.toPath))
      (Q (SubgroupCover.mk ⊥ α.toPath) v).val (Q (SubgroupCover.mk ⊥ α.toPath) w).val =
      pairing g L.point.val v.val w.val := by
    exact ((congrArg₂ (fun v w => pairing g (L.ambient (SubgroupCover.mk ⊥ α.toPath)) v w)
      (hQ α γ (imagePath_spec _ _) v) (hQ α γ (imagePath_spec _ _) w))).trans
        (basedTransport_tangent_pairing g γ v.val w.val)
  exact (congrArg (fun a' => pairing g (L.ambient a') (Q a' v).val (Q a' w).val) hα).symm.trans ht

open private hasVelocity_congr from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.MixedRectangle

private theorem geodesic_image_differential {d : ℕ} {X : Type u} [TopologicalSpace X] [ConnectedSpace X]
    {V : SmoothManifold d .euclidean X} (h : RiemannianMetric V) (hh : LengthMetricComplete h)
    {f : X → M} (hf : IsSmoothMap V S f) (x : X) (v : TangentSpace V x)
    (y : M) (w : TangentSpace S y) (he : f x = y)
    (hgeo : ∀ t : ℝ, f (geodesicEnd h x (t • v)) = geodesicEnd g y (t • w)) :
    castTangent S he (differential V S f hf x v) = w := by
  let C := leviCivitaConnectionValue h
  let H := riemannianGeodesicFamilyValue h
  let K := leviCivitaConnectionValue g
  let G := riemannianGeodesicFamilyValue g
  let α := fun t => (H.curve ⟨x, v⟩ t).1
  let β := fun t => (G.curve ⟨y, w⟩ t).1
  have hα (t : ℝ) : t ∈ (H.interval ⟨x, v⟩).carrier := by
    rw [complete_geodesicDomain h hh]; trivial
  have hβ := (riemannianGeodesicFamily_spec g ⟨y, w⟩).1
  have heq : f ∘ α =ᶠ[𝓝 0] β := by
    filter_upwards [(G.interval ⟨y, w⟩).isOpen.mem_nhds hβ] with t ht
    exact (congrArg f (radial_identity_at C H (riemannianGeodesicFamily_spec h) x v t (hα t)).2.symm).trans
      ((hgeo t).trans (radial_identity_at K G (riemannianGeodesicFamily_spec g) y w t ht).2)
  have hav := ((riemannianGeodesicFamily_spec h ⟨x, v⟩).2.2.1 0 (hα 0)).1
  have hbv := ((riemannianGeodesicFamily_spec g ⟨y, w⟩).2.2.1 0 hβ).1
  have hchain := P202.Geometry.GaussLemma.velocity_smooth_postcomposition f hf (mem_univ 0) hav
  have heqc := P202.Geometry.CurveCovariantDerivative.velocity_unique (mem_univ 0)
    uniqueDiffWithinAt_univ (hasVelocity_congr heq hchain) hbv
  have aux (a₀ : Phase V) (b₀ : Phase S) (e₀ : f a₀.1 = b₀.1)
      (ha : a₀ = ⟨x,v⟩) (hb : b₀ = ⟨y,w⟩)
      (hd : castTangent S e₀ (differential V S f hf a₀.1 a₀.2) = b₀.2) :
      castTangent S he (differential V S f hf x v) = w := by
    subst a₀
    subst b₀
    exact hd
  exact aux (H.curve ⟨x,v⟩ 0) (G.curve ⟨y,w⟩ 0) heq.eq_of_nhds
    (riemannianGeodesicFamily_spec h ⟨x,v⟩).2.1 (riemannianGeodesicFamily_spec g ⟨y,w⟩).2.1 heqc

private theorem joint_second_differential [ConnectedSpace M] (hg : LengthMetricComplete g)
    (hsplit : IsOrthogonalSplitting g E F)
    (hE : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) E)
    (hF : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) F)
    (hA : IsCountableAdaptedAtlas (tangentDistribution E) A)
    (hB : IsContinuation R first B) (hR : LengthMetricComplete R.coverMetric)
    {T : SmoothManifold (k+l) .euclidean ((first R.point).Space × R.Space)}
    (hf : IsSmoothMap T S (joint R first B))
    {y : leafSet D l p} (c : PathClass R.point y) (a : (first R.point).Space)
    (hs : IsSmoothMap R.cover T (fun b' => (a,b')))
    (Q : (a : (first y).Space) → F.fiber (first y).point.val ≃ₗ[ℝ] F.fiber ((first y).ambient a))
    (hQ : RepresentsTransport (first y) Q) :
    let b : R.Space := SubgroupCover.mkClass ⊥ c
    let L := first y
    let D₂ := differential R.cover S R.ambient R.ambient_smooth b
    ∀ (w : TangentSpace R.cover b) (v : F.fiber L.point.val),
      v.val = castTangent S L.point_val.symm (D₂ w) →
      castTangent S (joint_spec R first B c a)
        (differential T S (joint R first B) hf (a,b)
          (differential R.cover T _ hs b w)) = (Q (B c a) v).val := by
  intro b L D₂ w v hv
  let j : R.Space → (first R.point).Space × R.Space := fun b' => (a,b')
  have hs' : IsSmoothMap R.cover S (joint R first B ∘ j) := fun b' =>
    SmoothManifolds.manifoldContDiffAt_comp T.smoothStructure.property.1.1 (hs b') (hf (j b'))
  have hgeo (t : ℝ) : joint R first B (a, geodesicEnd R.coverMetric b (t • w)) =
      geodesicEnd g (L.ambient (B c a)) (t • (Q (B c a) v).val) := by
    have hv' : (t • v : F.fiber L.point.val).val =
        castTangent S L.point_val.symm (D₂ (t • w)) := by
      rw [map_smul, map_smul, ← hv]
      rfl
    have he : (Q (B c a) (t • v)).val = t • (Q (B c a) v).val :=
      congrArg Subtype.val ((Q (B c a)).map_smul t v)
    exact (extension_formula hg hsplit hE hF hA hB hR c Q hQ a (t • w) (t • v) hv').trans
      (congrArg (geodesicEnd g (L.ambient (B c a))) he)
  letI := R.connected
  letI : SimplyConnectedSpace (Total R.point) := (UniversalCover.smoothCover R.leaf R.point).1
  have h := geodesic_image_differential R.coverMetric hR hs' b w _ _
    (joint_spec R first B c a) hgeo
  rw [comp_differential hs hf hs' b] at h
  exact h

open private isometric_linearMap_injective from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LeafShift

open Specs.Geo0702.Holonomy.ProductMetric (HasProductPairing)

/-- Isometric slice differentials with orthogonal complementary ranges
give an isometric and invertible product differential. -/
private theorem product_isometry {n k l : ℕ} {X Y M : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
    {V : SmoothManifold k .euclidean X} {W : SmoothManifold l .euclidean Y}
    {T : SmoothManifold (k+l) .euclidean (X × Y)} {S : SmoothManifold n .euclidean M}
    {gV : RiemannianMetric V} {gW : RiemannianMetric W} {G : RiemannianMetric T}
    {g : RiemannianMetric S} (hT : IsOrdinaryProduct V W T) (hG : HasProductPairing hT gV gW G)
    {f : X × Y → M} (hf : IsSmoothMap T S f)
    (E : BundleData.SmoothSubbundle (tangentBundle S) k)
    (F : BundleData.SmoothSubbundle (tangentBundle S) l)
    (horth : IsOrthogonalSplitting g E F)
    (hslices : ∀ (a : X) (b : Y)
      (h₁ : IsSmoothMap V T (fun a' => (a', b))) (h₂ : IsSmoothMap W T (fun b' => (a, b'))),
        let L := differential T S f hf (a, b)
        let L₁ := L.comp (differential V T _ h₁ a)
        let L₂ := L.comp (differential W T _ h₂ b)
        LinearMap.range L₁ = E.fiber (f (a, b)) ∧
        LinearMap.range L₂ = F.fiber (f (a, b)) ∧
        (∀ v w, pairing g (f (a,b)) (L₁ v) (L₁ w) = pairing gV a v w) ∧
        (∀ v w, pairing g (f (a,b)) (L₂ v) (L₂ w) = pairing gW b v w)) :
    IsLocalIsometry G g f := by
  let D := differential T S f hf
  have geom (p : X × Y) :
      LinearMap.range (D p) = ⊤ ∧
      ∀ v w, pairing g (f p) (D p v) (D p w) = pairing G p v w := by
    rcases p with ⟨a,b⟩
    obtain ⟨h₁, h₂, J, hJ, hJ₁, hJ₂⟩ := ProductMetric.factorInjections hT a b
    let L₁ := (D (a,b)).comp (differential V T _ h₁ a)
    let L₂ := (D (a,b)).comp (differential W T _ h₂ b)
    obtain ⟨hr₁, hr₂, hp₁, hp₂⟩ := hslices a b h₁ h₂
    have hs (v : TangentSpace T (a,b)) :
        D (a,b) v = L₁ (J v).1 + L₂ (J v).2 := by
      have he : v = (differential V T _ h₁ a) (J v).1 +
          (differential W T _ h₂ b) (J v).2 := by
        apply J.injective
        rw [map_add, hJ₁, hJ₂]
        exact (by simp)
      exact (congrArg (D (a,b)) he).trans (map_add _ _ _)
    refine ⟨?_, ?_⟩
    · have he : D (a,b) = (L₁.coprod L₂).comp J.toLinearMap :=
        LinearMap.ext hs
      rw [he, LinearMap.range_comp_of_range_eq_top _ J.range, LinearMap.range_coprod, hr₁, hr₂]
      exact (horth (f (a,b))).1.sup_eq_top
    · intro v w
      have hmem₁ (u) : L₁ u ∈ E.fiber (f (a,b)) := hr₁ ▸ LinearMap.mem_range_self _ u
      have hmem₂ (u) : L₂ u ∈ F.fiber (f (a,b)) := hr₂ ▸ LinearMap.mem_range_self _ u
      have ho (u v) : pairing g (f (a,b)) (L₁ u) (L₂ v) = 0 :=
        (horth (f (a,b))).2 _ (hmem₁ u) _ (hmem₂ v)
      have ho' (u v) : pairing g (f (a,b)) (L₂ u) (L₁ v) = 0 :=
        (g.symmetric _ _ _).trans (ho v u)
      rw [hs, hs]
      have hJ' (v : TangentSpace T (a,b)) :
          J v = (differential T V Prod.fst hT.1.1 (a,b) v,
            differential T W Prod.snd hT.1.2.1 (a,b) v) :=
        congrArg (fun K : TangentSpace T (a,b) →ₗ[ℝ] _ => K v) hJ
      simp only [map_add, LinearMap.add_apply, ho, ho', zero_add, add_zero]
      rw [show pairing g (f (a,b)) (L₁ (J v).1) (L₁ (J w).1) =
        pairing gV a (J v).1 (J w).1 from hp₁ _ _,
        show pairing g (f (a,b)) (L₂ (J v).2) (L₂ (J w).2) =
        pairing gW b (J v).2 (J w).2 from hp₂ _ _, hJ', hJ']
      exact (hG (a,b) v w).symm
  refine ⟨P202.Geometry.ExponentialPullbackComplete.localDiffeomorphism_of_bijective_differential
    T S f hf D (differential_spec _ _ _ _) (fun p => ⟨?_, ?_⟩),
    D, differential_spec _ _ _ _, fun p => (geom p).2⟩
  · exact isometric_linearMap_injective G g p (f p) (D p) (geom p).2
  · exact LinearMap.range_eq_top.mp (geom p).1

private theorem cast_differential_congr {d m : ℕ} {X M : Type u}
    [TopologicalSpace X] [TopologicalSpace M]
    {V : SmoothManifold d .euclidean X} {S : SmoothManifold m .euclidean M}
    {f j : X → M} (h : f = j) (hf : IsSmoothMap V S f) (hj : IsSmoothMap V S j)
    (x : X) (w : TangentSpace V x) :
    castTangent S (congrFun h x) (differential V S f hf x w) =
      differential V S j hj x w := by
  subst j
  rfl

set_option maxHeartbeats 1600000 in
theorem jointMap : JointMapStatement.{u} := by
  intro n k l M _ _ S g hg E F hsplit hE hF A D hA hD p R first B hB T hT G hG
  have hR := cover_complete hg hF hD R
  let f := joint R first B
  have hfs : IsSmoothMap T S f := by
    rintro ⟨a,b⟩
    exact mk_coverPathClass b ▸ joint_smooth_at hg hsplit hE hF hA hB hR hT a (coverPathClass b)
  have slices {y : leafSet D l p} (c : PathClass R.point y)
      (a : (first R.point).Space)
      (hi : IsSmoothMap (first R.point).cover T (fun a' => (a', SubgroupCover.mkClass ⊥ c)))
      (hj : IsSmoothMap R.cover T (fun b' => (a,b')))
      (Q : (d : (first y).Space) → F.fiber (first y).point.val ≃ₗ[ℝ] F.fiber ((first y).ambient d))
      (hQ : RepresentsTransport (first y) Q) :
      let b : R.Space := SubgroupCover.mkClass ⊥ c
      let L := first y
      let z := L.ambient ∘ B c
      let hz : IsSmoothMap (first R.point).cover S z := fun a' =>
        SmoothManifolds.manifoldContDiffAt_comp L.cover.smoothStructure.property.1.1
          ((hB.isometry c).1.1.1 a') (L.ambient_smooth (B c a'))
      let e : f (a,b) = z a := joint_spec R first B c a
      let D₂ := differential R.cover S R.ambient R.ambient_smooth b
      let L₁ := (differential T S f hfs (a,b)).comp (differential _ T _ hi a)
      let L₂ := (differential T S f hfs (a,b)).comp (differential _ T _ hj b)
      LinearMap.range L₁ = E.fiber (f (a,b)) ∧
      LinearMap.range L₂ = F.fiber (f (a,b)) ∧
      (∀ v w, pairing g (f (a,b)) (L₁ v) (L₁ w) = pairing (first R.point).coverMetric a v w) ∧
      (∀ v w, pairing g (f (a,b)) (L₂ v) (L₂ w) = pairing R.coverMetric b v w) ∧
      (∀ v, castTangent S e (L₁ v) = differential _ S z hz a v) := by
    intro b L z hz e D₂ L₁ L₂
    have hD₂ : LinearMap.range D₂ = F.fiber y.val := ambient_differential_range R b
    let U : TangentSpace R.cover b →ₗ[ℝ] F.fiber L.point.val :=
      ((castTangent S L.point_val.symm).toLinearMap.comp D₂).codRestrict _ fun w =>
        (castTangent_mem F L.point_val.symm (D₂ w)).mpr (hD₂ ▸ LinearMap.mem_range_self D₂ w)
    have hU : Function.Surjective U := by
      intro v
      have hv : castTangent S L.point_val v.val ∈ F.fiber y.val :=
        (castTangent_mem F L.point_val v.val).mpr v.property
      obtain ⟨w, hw⟩ := hD₂.symm ▸ hv
      refine ⟨w, Subtype.ext ?_⟩
      change castTangent S L.point_val.symm (D₂ w) = v.val
      rw [hw, castTangent_trans]
      rfl
    have heq : z = f ∘ (fun a' => (a', b)) := funext fun a' => (joint_spec R first B c a').symm
    have hd₁ (v) : castTangent S e (L₁ v) = differential (first R.point).cover S z hz a v := by
      have hh : IsSmoothMap (first R.point).cover S (f ∘ fun a' => (a', b)) :=
        heq ▸ hz
      have hc := congrArg (fun J : TangentSpace (first R.point).cover a →ₗ[ℝ]
        TangentSpace S (f (a,b)) => J v) (comp_differential hi hfs hh a)
      exact (congrArg (castTangent S e) hc.symm).trans
        (cast_differential_congr heq.symm hh hz a v)
    have hd₂ (w) : castTangent S e (L₂ w) = (Q (B c a) (U w)).val :=
      joint_second_differential hg hsplit hE hF hA hB hR hfs c a hj Q hQ w (U w) rfl
    have hr₁ : LinearMap.range (differential (first R.point).cover S z hz a) = E.fiber (z a) := by
      rw [comp_differential (hB.isometry c).1.1.1 L.ambient_smooth hz a]
      obtain ⟨J, hJ⟩ := SmoothManifolds.Tensors.local_diffeomorphism_differential _ _ _
        (hB.isometry c).1.1
      obtain ⟨K, _, hK⟩ := differential_exists _ _ (B c) (hB.isometry c).1.1.1 a
      rw [(hK _ (differential_spec _ _ _ _ _)).trans (hK _ (hJ a)).symm,
        LinearMap.range_comp_of_range_eq_top _ (J a).range]
      exact ambient_differential_range L _
    refine ⟨?_, ?_, ?_, ?_, hd₁⟩
    · ext u
      rw [← castTangent_mem E e u, ← hr₁]
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨w, (hd₁ w).symm⟩
      · rintro ⟨w, hw⟩
        exact ⟨w, (castTangent S e).injective ((hd₁ w).trans hw)⟩
    · ext u
      rw [← castTangent_mem F e u]
      constructor
      · rintro ⟨w, rfl⟩
        rw [hd₂]
        exact (Q (B c a) (U w)).property
      · intro hu
        obtain ⟨w, hw⟩ := hU ((Q (B c a)).symm ⟨castTangent S e u, hu⟩)
        refine ⟨w, (castTangent S e).injective ?_⟩
        rw [hd₂, hw, LinearEquiv.apply_symm_apply]
    · intro v w
      rw [← pairing_castTangent g e, hd₁, hd₁,
        comp_differential (hB.isometry c).1.1.1 L.ambient_smooth hz a]
      exact (ambient_pair L _ _ _).trans (localIsometry_pair (hB.isometry c).1 a v w)
    · intro v w
      rw [← pairing_castTangent g e, hd₂, hd₂]
      change pairing g (L.ambient (B c a)) (Q (B c a) (U v)).val (Q (B c a) (U w)).val = _
      rw [transverse_pair L Q hQ,
        show (U v).val = castTangent S L.point_val.symm (D₂ v) from rfl,
        show (U w).val = castTangent S L.point_val.symm (D₂ w) from rfl,
        pairing_castTangent]
      exact ambient_pair R b v w
  have hf : IsLocalIsometry G g f := by
    apply product_isometry hT hG hfs E F hsplit
    intro a b
    let c := coverPathClass b
    rw [← mk_coverPathClass b]
    intro hi hj
    obtain ⟨Q, _, hQ⟩ := transverseTransport hsplit hE hF (first (projection R.point b))
    obtain ⟨h₁, h₂, hp₁, hp₂, _⟩ := slices c a hi hj Q hQ
    exact ⟨h₁, h₂, hp₁, hp₂⟩
  refine ⟨f, joint_spec R first B, hf, joint_first_axis hB, joint_second_axis hB, ?_⟩
  intro y c b L z D₂
  obtain ⟨Q, hframe, hQ⟩ := transverseTransport hsplit hE hF L
  have hz : IsSmoothMap (first R.point).cover S z := fun a =>
    SmoothManifolds.manifoldContDiffAt_comp L.cover.smoothStructure.property.1.1
      ((hB.isometry c).1.1.1 a) (L.ambient_smooth (B c a))
  refine ⟨hz, Q, hframe, hQ, ambient_differential_range R b, ?_⟩
  intro a
  obtain ⟨hi, hj, _, _, _, _⟩ := ProductMetric.factorInjections hT a b
  obtain ⟨hr₁, hr₂, _, _, hd₁⟩ := slices c a hi hj Q hQ
  refine ⟨hi, hj, joint_spec R first B c a, hr₁, hr₂, hd₁, ?_⟩
  intro w v
  refine ⟨joint_second_differential hg hsplit hE hF hA hB hR hfs c a hj Q hQ w v rfl, ?_⟩
  exact extension_formula hg hsplit hE hF hA hB hR c Q hQ a w v rfl

end Geometry

end Geo0702.Holonomy.JointMap
