import MathGenome.Internal.SmoothManifoldCalculus.Geo06.MaximalIntegralLeaves
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ExponentialPullbackComplete
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.MixedRectangle
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.TransverseTransport
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LeafCompleteness
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LeafShift
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.KillingHopf
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace Geo0702.Holonomy.LeafShift

open Set Filter
open scoped Topology
open SmoothManifolds (differential)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
  SmoothManifolds.LeafData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
  SmoothManifolds.CoveringData SmoothManifolds.PathIntegrationData
open P202.MetricData P202.ConnectionData P202.CompletenessData P202.GeodesicData
  P202.CurveConnectionData P202.ExponentialJacobiData P202.KillingHopfData
open P202Specs.Topology
open Geo0701.Specs.UniversalDeck (Total projection distinguished)
open Specs.Geo0702.Core.Geodesics
open Specs.Geo0702.Core.TransportData (transportAtValue basedTransportValue)
open Specs.Geo0702.Holonomy.MixedRectangle
open Specs.Geo0702.Holonomy.LeafShift
open Specs.Geo0702.Holonomy.SplittingLeaves
open Specs.Geo0702.Holonomy.TransverseTransport (IsImagePath)
open Geo0702.Holonomy.TransverseTransport (imagePath smoothOnInterval_map)

universe u

theorem basedIsometricLift : BasedIsometricLift.{u} := by
  intro k X Y N _ _ _ _ _ V W U gV gW j f p b c hf hp hfc hpc hbc
  letI := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace U.topologicalManifold
  let fc : C(X, N) := ⟨f, continuous_iff_continuousAt.mpr fun z => (hf.1.1 z).1⟩
  let pc : C(Y, N) := ⟨p, continuous_iff_continuousAt.mpr fun z => (hp.1.1 z).1⟩
  obtain ⟨B, hB, hover⟩ :=
    P202.Geometry.KillingHopf.universalCoverHomeomorph fc pc hfc hpc b c hbc
  refine ⟨B, P202.Geometry.KillingHopf.riemannianIsometry_of_homeomorph_over
    gV gW j hf hp B hover, hB, hover, ?_⟩
  intro L hL hLover z
  let pp : PointedMap Y N c (f b) := ⟨pc, hbc.symm⟩
  let ff : PointedMap X N b (f b) := ⟨fc, rfl⟩
  have he := P202.Topology.coveringLiftUnique Y N X c (f b) b pp hpc ff
    L ⟨B, B.continuous⟩ ⟨hLover, hL⟩ ⟨hover, hB⟩
  exact congrArg (fun K : C(X, Y) => K z) he

section Rectangle

variable {n k : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold k .euclidean N}

open private hasVelocity_on_smoothInterior rectanglePhase_on rectangle_initial
  castTangent_eq_fiberCast castTangent_mem from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.MixedRectangle

private theorem imagePath_tangent {i : N → M} (hi : IsSmoothMap T S i)
    (E : BundleData.SmoothSubbundle (tangentBundle S) k)
    (hE : ∀ q, LinearMap.range (differential T S i hi q) = E.fiber (i q))
    {p q : N} (α : BasedPath T 0 1 p q) :
    IsTangentPath (tangentDistribution E) (imagePath hi α).val := by
  obtain ⟨d, hd⟩ := α.val.piecewiseSmooth.2.2
  have he : IccExtend (imagePath hi α).val.ordered (imagePath hi α).val.toFun =
      i ∘ IccExtend α.val.ordered α.val.toFun := rfl
  refine ⟨d, ?_, ?_⟩
  · rw [he]
    exact fun j hj => smoothOnInterval_map hi (hd j hj)
  · intro j hj r hr
    rw [he]
    let a := IccExtend α.val.ordered α.val.toFun
    have hv := hasVelocity_on_smoothInterior (hd j hj) hr
    have hv' := P202.Geometry.GaussLemma.velocity_smooth_postcomposition i hi (mem_univ r) hv
    have heq := P202.Geometry.CurveCovariantDerivative.velocity_unique (mem_univ r)
      uniqueDiffWithinAt_univ
      (hasVelocity_on_smoothInterior (smoothOnInterval_map hi (hd j hj)) hr) hv'
    change velocity S (i ∘ a) .twoSided r ∈ E.fiber (i (a r))
    rw [heq, ← hE]
    exact LinearMap.mem_range_self _ _

/-- The vertical phase at the terminal horizontal parameter depends on the
horizontal path only through its endpoint and transported initial vector. -/
private theorem terminal_rectangle (g : RiemannianMetric S) {p q : M}
    (γ : BasedPath S 0 1 p q) (v : TangentSpace S p) (s : ℝ) :
    rectanglePhase g γ.val (castTangent S γ.property.1.symm v) (1, s) =
      (riemannianGeodesicFamilyValue g).curve
        ⟨q, basedTransportValue (leviCivitaConnectionValue g) γ v⟩ s := by
  change rectanglePhase g γ.val (castTangent S γ.property.1.symm v) (lastTime, s) = _
  rw [rectanglePhase_on]
  congr 1
  unfold initialPhase basedTransportValue Specs.Geo0702.Core.TransportData.transportValue
  rw [castTangent_eq_fiberCast]
  exact Sigma.ext γ.property.2
    ((eqRec_heq γ.property.2 _).symm)

private theorem initial_rectangle (g : RiemannianMetric S) {p q : M}
    (γ : BasedPath S 0 1 p q) (v : TangentSpace S p) (s : ℝ) :
    rectanglePhase g γ.val (castTangent S γ.property.1.symm v) (0, s) =
      (riemannianGeodesicFamilyValue g).curve ⟨p, v⟩ s := by
  change rectanglePhase g γ.val (castTangent S γ.property.1.symm v) (firstTime, s) = _
  rw [rectanglePhase_on]
  congr 1
  unfold initialPhase
  rw [show transportAtValue (leviCivitaConnectionValue g) γ.val firstTime firstTime =
      id from funext (fun w => parallelTransportAt_self _ _ _ w)]
  exact Sigma.ext γ.property.1 (by
    rw [id_eq, castTangent_eq_fiberCast]
    exact eqRec_heq _ v)

open private exists_smoothRepresentative from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.TransverseTransport

private theorem basedPath_on_cover (h : RiemannianMetric T) (b : N) (z : Total b) :
    ∃ α : BasedPath T 0 1 b (projection b z), SubgroupCover.mk ⊥ α.toPath = z := by
  obtain ⟨a, ha⟩ := P202.Topology.SubgroupCoverConstruction.representatives N b ⊥ z
  obtain ⟨α, _, hα⟩ := exists_smoothRepresentative h a univ isOpen_univ (subset_univ _)
  exact ⟨α, (congrArg (SubgroupCover.mkClass ⊥) (Path.Homotopic.Quotient.eq.mpr hα)).trans ha⟩

open private smoothPath_subpath from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.TransverseTransport
open private markedTransport_reparam_ends affine_piecewiseDifferentiable
  markedTransport from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.TransportLaws

private def initialSegmentPath {p q : N} (α : BasedPath T 0 1 p q) (t : UnitTime) :
    BasedPath T 0 1 p (α.toPath t) :=
  BasedPath.ofPath (SubgroupCover.initialSegment α.toPath t) (by
    change PiecewiseSmoothOn T ((α.toPath.subpath 0 t).cast _ _).extend 0 1
    rw [Path.extend_cast]
    exact smoothPath_subpath α.toPath α.toPath_piecewiseSmooth 0 t)

private theorem phase_from_prefix (g : RiemannianMetric S) {i : N → M}
    (hi : IsSmoothMap T S i) {p q : N} (α : BasedPath T 0 1 p q)
    (v : TangentSpace S (i p)) (t : UnitTime) :
    let γ := imagePath hi α
    let δ := imagePath hi (initialSegmentPath α t)
    initialPhase g γ.val (castTangent S γ.property.1.symm v) t =
      ⟨i (α.toPath t), basedTransportValue (leviCivitaConnectionValue g) δ v⟩ := by
  intro γ δ
  let φ (s : ℝ) := 0 + (t : ℝ) * s
  have hmaps : MapsTo φ (Icc (0 : ℝ) 1) (Icc 0 1) := by
    intro s hs
    exact ⟨by simpa [φ] using mul_nonneg t.2.1 hs.1,
      by simpa [φ] using mul_le_one₀ t.2.2 hs.1 hs.2⟩
  have ht (s : UnitTime) : δ.val s = γ.val ⟨φ s, hmaps s.2⟩ := by
    change i (α.toPath (Icc.convexComb 0 t s)) = i (α.val ⟨φ s, hmaps s.2⟩)
    have hparam (u : UnitTime) : BasedPath.unitParameter α.val.ordered u = u := by
      apply Subtype.ext
      simp [BasedPath.unitParameter]
    change i (α.val (BasedPath.unitParameter α.val.ordered (Icc.convexComb 0 t s))) = _
    rw [hparam]
    congr 2
    apply Subtype.ext
    simp [Icc.coe_convexComb, φ, mul_comm]
  have h0 : (φ firstTime : ℝ) = firstTime.val := by simp [φ, firstTime]
  have h1 : (φ lastTime : ℝ) = t.val := by simp [φ, lastTime]
  have he : γ.val t = i (α.toPath t) := by
    change i (α.val t) = i (α.val (BasedPath.unitParameter α.val.ordered t))
    congr 2
    apply Subtype.ext
    simp [BasedPath.unitParameter]
  have hs := markedTransport_reparam_ends (leviCivitaConnectionValue g)
    (γ := γ.val) (η := δ.val) (φ := φ) (hsub := Subset.rfl) (hmaps := hmaps)
    (fun s hs => (ht ⟨s, hs⟩).symm) (affine_piecewiseDifferentiable 0 t 0 1)
    (Or.inl (fun a _ b _ hab => by simpa [φ] using mul_le_mul_of_nonneg_left hab t.2.1))
    firstTime lastTime firstTime t h0 h1 δ.property.1 δ.property.2 γ.property.1 he v
  refine Sigma.ext he ?_
  change HEq (transportAtValue (leviCivitaConnectionValue g) γ.val firstTime t
    (castTangent S γ.property.1.symm v)) (basedTransportValue (leviCivitaConnectionValue g) δ v)
  rw [castTangent_eq_fiberCast]
  change markedTransport _ δ.val firstTime lastTime δ.property.1 δ.property.2 v = _ at hs
  rw [← show markedTransport _ δ.val firstTime lastTime δ.property.1 δ.property.2 v =
    basedTransportValue (leviCivitaConnectionValue g) δ v from rfl, hs]
  exact (eqRec_heq (φ := TangentSpace S) he _).symm

private theorem castTangent_trans {p q r : M} (e : p = q) (e' : q = r)
    (v : TangentSpace S p) :
    castTangent S e' (castTangent S e v) = castTangent S (e.trans e') v := by
  cases e
  cases e'
  rfl

open private smooth_vertical hasVelocity_congr from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.MixedRectangle

/-- A based test path has a smooth piece through the specified point and
realizes an arbitrary velocity there. -/
private theorem based_test_path [ConnectedSpace M]
    (g : RiemannianMetric S) (hg : LengthMetricComplete g) (b p : M)
    (w : TangentSpace S p) :
    ∃ (q : M) (α : BasedPath S 0 1 b q) (d : Subdivision 0 1) (m : ℕ)
      (_ : m < d.count) (r : UnitTime) (hp : α.val r = p),
      (r : ℝ) ∈ Ioo (d.point m) (d.point (m+1)) ∧
      (∀ i < d.count, SmoothOnInterval S (IccExtend α.val.ordered α.val.toFun)
        (d.point i) (d.point (i+1))) ∧
      velocity S (IccExtend α.val.ordered α.val.toFun) .twoSided r =
        castTangent S ((IccExtend_val α.val.ordered α.val.toFun r).trans hp).symm w := by
  let G := riemannianGeodesicFamilyValue g
  let u : Phase S := ⟨p, w⟩
  let c (s : ℝ) := (G.curve u (1 * s + -(3/4))).1
  obtain ⟨v, hv, _⟩ := minimizingInitialVector_exists g hg b (c (1/2))
  let u₀ : Phase S := ⟨b, v.val⟩
  let a (s : ℝ) := (G.curve u₀ (2*s)).1
  have ha : SmoothOnInterval S a 0 (1/2) := by
    apply SmoothManifolds.PathIntegration.smoothOnInterval_comp S
      (fun t => (G.curve u₀ t).1) (fun t => 2*t) (smooth_vertical g hg u₀ zero_le_one)
    · exact ⟨by norm_num, fun t _ =>
        ⟨univ, isOpen_univ, trivial, _, (contDiff_const.mul contDiff_id).contDiffOn, fun _ _ => rfl⟩⟩
    · intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc : SmoothOnInterval S c (1/2) 1 := by
    apply SmoothManifolds.PathIntegration.smoothOnInterval_comp S
      (fun t => (G.curve u t).1) (fun t => 1 * t + -(3/4))
      (smooth_vertical g hg u (a := -1/4) (b := 1/4) (by norm_num))
    · exact ⟨by norm_num, fun t _ =>
        ⟨univ, isOpen_univ, trivial, _, ((contDiff_const.mul contDiff_id).add contDiff_const).contDiffOn, fun _ _ => rfl⟩⟩
    · intro t ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hj : a (1/2) = c (1/2) := by
    rw [show a (1/2) = (G.curve u₀ 1).1 by norm_num [a]]
    exact hv
  let f := concatenate a c (1/2)
  let d : Subdivision 0 1 :=
    SmoothManifolds.PathIntegration.Subdivision.append
      (SmoothManifolds.PeriodCriterion.singleSubdivision 0 (1/2) (by norm_num))
      (SmoothManifolds.PeriodCriterion.singleSubdivision (1/2) 1 (by norm_num))
  have hddata : d.count = 2 ∧ d.point 0 = 0 ∧ d.point 1 = 1/2 ∧ d.point 2 = 1 := by
    norm_num [d, SmoothManifolds.PathIntegration.Subdivision.append,
      SmoothManifolds.PeriodCriterion.singleSubdivision]
  have hd (j : ℕ) (hj' : j < d.count) :
      SmoothOnInterval S f (d.point j) (d.point (j+1)) := by
    rw [hddata.1] at hj'
    interval_cases j
    · rw [hddata.2.1, hddata.2.2.1]
      exact SmoothManifolds.PathIntegration.smoothOnInterval_congr S a f ha
        (SmoothManifolds.PathIntegration.concatenate_eq_left a c (by norm_num))
    · rw [hddata.2.2.1, hddata.2.2.2]
      exact SmoothManifolds.PathIntegration.smoothOnInterval_congr S c f hc
        (SmoothManifolds.PathIntegration.concatenate_eq_right a c hj)
  let α : PiecewiseSmoothPath S 0 1 :=
    ⟨zero_le_one, fun t => f t, Geo0702.piecewiseSmoothOn_congr
      (SmoothManifolds.PathIntegration.piecewiseSmoothOn_of_smoothPieces S f d hd)
      (fun _ ht => IccExtend_of_mem zero_le_one _ ht)⟩
  have hb : α.start = b := by
    change f 0 = b
    simp only [f, concatenate, if_pos (by norm_num : (0 : ℝ) ≤ 1/2), a, mul_zero]
    exact congrArg Sigma.fst (riemannianGeodesicFamily_spec g u₀).2.1
  let r : UnitTime := ⟨3/4, by norm_num⟩
  have hcr : c r = p := by
    have hr0 : 1 * (r : ℝ) + -(3/4) = 0 := by norm_num [r]
    change (G.curve u (1 * (r : ℝ) + -(3/4))).1 = p
    rw [hr0]
    exact congrArg Sigma.fst (riemannianGeodesicFamily_spec g u).2.1
  have hfc : IccExtend α.ordered α.toFun =ᶠ[𝓝 (r : ℝ)] c := by
    filter_upwards [Ioo_mem_nhds (show (1/2 : ℝ) < r by norm_num [r])
      (show (r : ℝ) < 1 by norm_num [r])] with t ht
    change IccExtend zero_le_one (fun s => f s) t = c t
    rw [IccExtend_of_mem zero_le_one _ ⟨by linarith [ht.1], ht.2.le⟩]
    exact if_neg (not_le.mpr ht.1)
  have hp : α r = p :=
    (IccExtend_val α.ordered α.toFun r).symm.trans (hfc.eq_of_nhds.trans hcr)
  refine ⟨α.finish, ⟨α, hb, rfl⟩, d, 1, by simp [hddata.1], r, hp, ?_, ?_, ?_⟩
  · rw [hddata.2.2.1, hddata.2.2.2]
    norm_num [r]
  · intro j hj'
    refine SmoothManifolds.PathIntegration.smoothOnInterval_congr S f _ (hd j hj') ?_
    intro s hs
    exact IccExtend_of_mem zero_le_one _
      ⟨(SmoothManifolds.PathIntegration.Subdivision.point_mem d hj'.le).1.trans hs.1,
        hs.2.trans (SmoothManifolds.PathIntegration.Subdivision.point_mem d
          (by omega : j+1 ≤ d.count)).2⟩
  · have hq := (riemannianGeodesicFamily_spec g u).2.2.1
    rw [complete_geodesicDomain g hg u] at hq
    have hvel := (P202.Geometry.GeodesicIVP.geodesic_affine
      (leviCivitaConnectionValue g) 1 (-(3/4 : ℝ)) hq r (by simp [affineDomain])).1
    simp only [affineCurve, one_smul] at hvel
    change HasVelocityWithinAt S (fun s => (G.curve u (1 * s + -(3/4))).1)
      univ r (G.curve u (1 * (r : ℝ) + -(3/4))).2 at hvel
    have hd0 : G.curve u (1 * (r : ℝ) + -(3/4)) = u := by
      rw [show 1 * (r : ℝ) + -(3/4) = 0 by norm_num [r]]
      exact (riemannianGeodesicFamily_spec g u).2.1
    have hv' : HasVelocityWithinAt S c univ r (castTangent S hcr.symm w) := by
      have hvel' : HasVelocityWithinAt S c univ r ((G.curve u (1 * (r : ℝ) + -(3/4))).2) :=
        hvel
      have heq : (G.curve u (1 * (r : ℝ) + -(3/4))).2 = castTangent S hcr.symm w := by
        rw [castTangent_eq_fiberCast]
        exact eq_of_heq ((Sigma.mk.inj hd0).2.trans
          (eqRec_heq (φ := TangentSpace S) hcr.symm w).symm)
      exact heq ▸ hvel' 
    have hs := hasVelocity_congr hfc.symm hv'
    have hreg := SmoothManifolds.PathIntegration.smoothOnInterval_congr S c
      (IccExtend α.ordered α.toFun) hc (fun t ht => by
        rw [IccExtend_of_mem α.ordered _ ⟨by linarith [ht.1], ht.2⟩]
        exact SmoothManifolds.PathIntegration.concatenate_eq_right a c hj ht)
    have hd' := hasVelocity_on_smoothInterior hreg
      (show (r : ℝ) ∈ Ioo (1/2 : ℝ) 1 by norm_num [r])
    rw [P202.Geometry.CurveCovariantDerivative.velocity_unique
      (mem_univ _) uniqueDiffWithinAt_univ hd' hs]
    exact castTangent_trans hcr.symm hfc.symm.eq_of_nhds w

open private smooth_vertical pathOfSmoothOnInterval from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.MixedRectangle

private def verticalPath [ConnectedSpace M] (g : RiemannianMetric S) (hg : LengthMetricComplete g)
    (q : M) (v : TangentSpace S q) : BasedPath S 0 1 q (geodesicEnd g q v) :=
  let G := riemannianGeodesicFamilyValue g
  let u : Phase S := ⟨q, v⟩
  ⟨pathOfSmoothOnInterval (fun s => (G.curve u s).1) zero_lt_one
    (smooth_vertical g hg u zero_le_one),
    congrArg Sigma.fst (riemannianGeodesicFamily_spec g u).2.1, rfl⟩

end Rectangle


section Shift

open private castTangent_mem castTangent_eq_fiberCast from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.MixedRectangle

open Specs.Geo0702.Holonomy.LocalProduct (IsOrthogonalSplitting)
open Specs.Geo0702.Holonomy.TransverseTransport (HasLocalSmoothTransportFrames)
open Geo0702.Holonomy.TransverseTransport (imagePath_spec)

variable {n k l : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem rectangleEndpoints
    (g : RiemannianMetric S) (hg : LengthMetricComplete g)
    (E : BundleData.SmoothSubbundle (tangentBundle S) k)
    (F : BundleData.SmoothSubbundle (tangentBundle S) l)
    (hsplit : IsOrthogonalSplitting g E F)
    (hE : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) E)
    (hF : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) F)
    (A : Set (ModelChart n .euclidean M)) (hA : IsCountableAdaptedAtlas (tangentDistribution E) A)
    (x : M) (v : TangentSpace S x) (hv : v ∈ F.fiber x) :
    let y := geodesicEnd g x v
    letI := leafTopology A k x
    letI := leafTopology A k y
    ∀ (T : SmoothManifold k .euclidean (leafSet A k x))
      (U : SmoothManifold k .euclidean (leafSet A k y)) (h : RiemannianMetric T),
      HasPlaqueCharts A y U →
    ∀ (hi : IsSmoothMap T S Subtype.val),
      (∀ q, LinearMap.range (differential T S Subtype.val hi q) = E.fiber q.val) →
    ∀ (b : leafSet A k x) (hb : b.val = x) (V : SmoothManifold k .euclidean (Total b)),
      IsSmoothCovering V T (projection b) →
    ∃ (P : (z : Total b) → F.fiber b.val ≃ₗ[ℝ] F.fiber (projection b z).val)
      (f : Total b → leafSet A k y),
      HasLocalSmoothTransportFrames F Subtype.val V P ∧
      HasRectangleEndpoints (T := T) g Subtype.val Subtype.val b (castTangent S hb.symm v) f ∧
      (f (distinguished b).val).val = y ∧
      (∀ {q : leafSet A k x} (α : BasedPath T 0 1 b q) (w : F.fiber b.val),
        (P (SubgroupCover.mk ⊥ α.toPath) w).val =
          basedTransportValue (leviCivitaConnectionValue g) (imagePath hi α) w.val) ∧
      ∀ z, (f z).val = geodesicEnd g (projection b z).val
        (P z ⟨castTangent S hb.symm v, (castTangent_mem F hb.symm v).mpr hv⟩).val := by
  intro y
  letI : TopologicalSpace (leafSet A k x) := leafTopology A k x
  letI : TopologicalSpace (leafSet A k y) := leafTopology A k y
  intro T U h hU hi hrange b hb V hV
  let C := leviCivitaConnectionValue g
  let w : F.fiber b.val :=
    ⟨castTangent S hb.symm v, (castTangent_mem F hb.symm v).mpr hv⟩
  obtain ⟨P, hP, hrep⟩ := TransverseTransport.smoothCoverTransport
    g C E F (leviCivitaConnection_spec g) hsplit hE hF Subtype.val hi hrange b V hV
  let q (z : Total b) := geodesicEnd g (projection b z).val (P z w).val
  have htrace {r : leafSet A k x} (α : BasedPath T 0 1 b r)
      (γ : BasedPath S 0 1 b.val r.val) (hγ : IsImagePath Subtype.val α γ) :
      q (SubgroupCover.mk ⊥ α.toPath) =
        (rectanglePhase g γ.val (castTangent S γ.property.1.symm w.val) (1, 1)).1 := by
    change geodesicEnd g r.val (P (SubgroupCover.mk ⊥ α.toPath) w).val = _
    rw [hrep α γ hγ w]
    exact (congrArg Sigma.fst (terminal_rectangle g γ w.val 1)).symm
  have hmem (z : Total b) : q z ∈ leafSet A k y := by
    obtain ⟨α, hα⟩ := basedPath_on_cover h b z
    rw [← hα, htrace α _ (imagePath_spec hi α)]
    let γ := imagePath hi α
    let v' := castTangent S γ.property.1.symm w.val
    have hv' : v' ∈ F.fiber (γ.val firstTime) := by
      exact (castTangent_mem F γ.property.1.symm w.val).mpr w.property
    have htan := imagePath_tangent hi E hrange α
    obtain ⟨d, hd, ht⟩ := htan
    obtain ⟨_, _, γ', _, _, hlift, _⟩ :=
      (MixedRectangle.mixed_rectangle g hg E F hsplit hE hF γ.val ⟨d, hd, ht⟩ v' hv').2.2 d hd ht
    have hbase : (rectanglePhase g γ.val v' (0, 1)).1 = y := by
      rw [initial_rectangle]
      exact congrArg (fun w : Phase S => ((riemannianGeodesicFamilyValue g).curve w 1).1)
        (Sigma.ext hb (by rw [show w.val = castTangent S hb.symm v from rfl,
          castTangent_eq_fiberCast]; exact eqRec_heq (φ := TangentSpace S) hb.symm v))
    let LiftsAt (p : M) : Prop :=
      letI : TopologicalSpace (leafSet A k p) := leafTopology A k p
      ∀ R : SmoothManifold k .euclidean (leafSet A k p),
        HasPlaqueCharts A p R → ∃! η : PiecewiseSmoothPath R 0 1,
          ∀ t : UnitTime, (η t).val = (rectanglePhase g γ.val v' (t, 1)).1
    have hlift' : LiftsAt y := Eq.mp (congrArg LiftsAt hbase) (hlift A hA)
    obtain ⟨η, hη, _⟩ := hlift' U hU
    exact hη lastTime ▸ (η lastTime).property
  refine ⟨P, fun z => ⟨q z, hmem z⟩, hP, fun r α γ hγ => ?_, ?_, (fun α w => hrep α _ (imagePath_spec hi α) w), fun _ => rfl⟩
  · exact htrace α γ hγ
  · let α := BasedPath.constant T b (a := 0) (b := 1) zero_le_one
    let γ := imagePath hi α
    have h0 : SubgroupCover.mk ⊥ α.toPath = (distinguished b).val := by
      simp [α, distinguished, SubgroupCover.basepoint]
    change q (distinguished b).val = _
    rw [← h0]
    change geodesicEnd g b.val (P (SubgroupCover.mk ⊥ α.toPath) w).val = y
    rw [hrep α γ (imagePath_spec hi α) w]
    change geodesicEnd g b.val (γ.parallelTransport C w.val) = y
    rw [BasedPath.parallelTransport_constant _ _ (fun _ => rfl)]
    exact congrArg (fun w : Phase S => ((riemannianGeodesicFamilyValue g).curve w 1).1)
      (Sigma.ext hb (by rw [show w.val = castTangent S hb.symm v from rfl,
          castTangent_eq_fiberCast]; exact eqRec_heq (φ := TangentSpace S) hb.symm v))

private theorem transported_phase_smooth {N : Type u} [TopologicalSpace N]
    (F : BundleData.SmoothSubbundle (tangentBundle S) l) (i : N → M) (b : N)
    (V : SmoothManifold k .euclidean (Total b))
    (P : (z : Total b) → F.fiber (i b) ≃ₗ[ℝ] F.fiber (i (projection b z)))
    (hP : HasLocalSmoothTransportFrames F i V P) (w : F.fiber (i b)) :
    IsSmoothMap V (phaseManifold S)
      (fun z => (⟨i (projection b z), (P z w).val⟩ : Phase S)) := by
  intro z
  obtain ⟨O, hO, U, hU, hmap, hz, s, A, _, heq⟩ := hP.2 z
  let t (r : Fin l) := SmoothManifolds.SectionExtension.totalSection (s r).val
  let X (q : M) := ∑ r : Fin l, A w r • t r q
  let B := tangentBundle S
  let J (q : M) := (⟨q, X q⟩ : Bundle.TotalSpace (Euclidean n) (TangentSpace S))
  have hX : ManifoldSmoothAt S.smoothStructure.val B.totalManifold.smoothStructure.val
      J (i (projection b z)) := by
    suffices hs : ∀ K : Finset (Fin l),
        ManifoldSmoothAt S.smoothStructure.val B.totalManifold.smoothStructure.val
          (fun q => (⟨q, ∑ r ∈ K, A w r • t r q⟩ : Bundle.TotalSpace
            (Euclidean n) (TangentSpace S))) (i (projection b z)) by
      exact hs Finset.univ
    classical
    intro K
    induction K using Finset.induction_on with
    | empty => simpa using B.zero_smooth (i (projection b z))
    | @insert r K hr ih =>
      have ht := SmoothManifolds.SectionExtension.totalSection_smooth B hU _ (s r).property
        _ (hmap hz)
      have ha := SmoothManifolds.SectionExtension.section_smul_smoothAt B
        (SmoothManifolds.scalarContDiff_const ⊤ S.smoothStructure.val (A w r) _) ht
      simpa only [Finset.sum_insert hr, t, Function.comp_apply] using
        SmoothManifolds.SectionExtension.section_add_smoothAt B ha ih
  have hJ := SmoothManifolds.manifoldContDiffAt_comp S.smoothStructure.property.1.1
    (hP.1 z) hX
  have hS := SmoothManifolds.manifoldContDiffAt_comp
    B.totalManifold.smoothStructure.property.1.1 hJ
    ((tangentRealization S).smooth_to_original (J (i (projection b z))))
  apply SmoothManifolds.manifoldContDiffAt_congr hS
  filter_upwards [hO.mem_nhds hz] with a ha
  have hsum := heq ⟨a, ha⟩ w
  change (⟨i (projection b a), X (i (projection b a))⟩ : Phase S) =
    ⟨i (projection b a), (P a w).val⟩
  congr 1
  calc
    X (i (projection b a)) = ∑ r : Fin l, A w r • (s r).val ⟨_, hmap ha⟩ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [show t r (i (projection b a)) = (s r).val ⟨_, hmap ha⟩ from
        SmoothManifolds.SectionExtension.totalSection_of_mem _ _ (hmap ha)]
    _ = (P a w).val := hsum.symm

private theorem ambient_shift_smooth {N : Type u} [TopologicalSpace N]
    (g : RiemannianMetric S) (hg : LengthMetricComplete g)
    (F : BundleData.SmoothSubbundle (tangentBundle S) l) (i : N → M) (b : N)
    (V : SmoothManifold k .euclidean (Total b))
    (P : (z : Total b) → F.fiber (i b) ≃ₗ[ℝ] F.fiber (i (projection b z)))
    (hP : HasLocalSmoothTransportFrames F i V P) (w : F.fiber (i b)) :
    IsSmoothMap V S (fun z => geodesicEnd g (i (projection b z)) (P z w).val) := by
  let Q (z : Total b) : Phase S := ⟨i (projection b z), (P z w).val⟩
  let G := riemannianGeodesicFamilyValue g
  have hQ := transported_phase_smooth F i b V P hP w
  intro z
  have hdom : Q z ∈ P202.ExponentialData.exponentialDomain G := by
    change (1 : ℝ) ∈ (G.interval (Q z)).carrier
    rw [complete_geodesicDomain g hg (Q z)]
    trivial
  change ManifoldSmoothAt V.smoothStructure.val S.smoothStructure.val
    (P202.ExponentialData.exponential G ∘ Q) z
  exact SmoothManifolds.manifoldContDiffAt_comp (phaseManifold S).smoothStructure.property.1.1
    (hQ z) (P202.Geometry.ExponentialNormalCoordinates.exponential_smooth
      (leviCivitaConnectionValue g) G (riemannianGeodesicFamily_spec g) _ hdom)

open private leaf_differential_range from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LeafCompleteness

open private rectangle_horizontal_derivative rectanglePhase_on hasVelocity_on_smoothInterior from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.MixedRectangle
open private hasVelocity_congr from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.MixedRectangle

private theorem lift_has_prefixClasses {N : Type u} [TopologicalSpace N]
    {T : SmoothManifold k .euclidean N} (b : N)
    {V : SmoothManifold k .euclidean (Total b)} (hV : IsSmoothCovering V T (projection b))
    {z : Total b} (a : BasedPath V 0 1 (distinguished b).val z) (t : UnitTime) :
    SubgroupCover.prefixClasses ⊥ (imagePath hV.2.1 a).toPath t = a.val t := by
  letI := V.topologicalManifold.hausdorff
  letI := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace T.topologicalManifold
  let β := (imagePath hV.2.1 a).toPath
  let f : C(UnitTime, Total b) := ⟨SubgroupCover.prefixClasses ⊥ β,
    P202.Topology.SubgroupCoverConstruction.prefixClasses_continuous ⊥
      (P202.Geometry.BonnetMyers.manifold_semilocallySimplyConnected T) β⟩
  let e : C(UnitTime, Total b) := ⟨a.val, a.val.continuous⟩
  have ha (s : UnitTime) : BasedPath.unitParameter a.val.ordered s = s := by
    apply Subtype.ext
    simp [BasedPath.unitParameter]
  have hEq : f = e := P202.Geometry.CompleteLocalIsometry.path_lift_unique
    hV.1.isLocalHomeomorph f e (fun s => by
      change projection b (a.val (BasedPath.unitParameter a.val.ordered s)) = projection b (a.val s)
      rw [ha]) (t₀ := firstTime) (by
      change SubgroupCover.prefixClasses ⊥ β 0 = a.val firstTime
      rw [P202.Topology.SubgroupCoverConstruction.prefixClasses_zero]
      exact a.property.1.symm)
  exact congrArg (fun g : C(UnitTime, Total b) => g t) hEq

private theorem basedTransport_tangent_pairing (g : RiemannianMetric S)
    {a b : ℝ} {p q : M} (β : BasedPath S a b p q) (v w : TangentSpace S p) :
    pairing g q (basedTransportValue (leviCivitaConnectionValue g) β v)
      (basedTransportValue (leviCivitaConnectionValue g) β w) = pairing g p v w := by
  let C := leviCivitaConnectionValue g
  let c := Specs.Geo0702.Core.TransportData.representative β.val
  let s : Icc a b := ⟨a, left_mem_Icc.mpr β.val.ordered⟩
  let t : Icc a b := ⟨b, right_mem_Icc.mpr β.val.ordered⟩
  have hs : c s = p :=
    (Specs.Geo0702.Core.TransportData.representative_apply β.val s).trans β.property.1
  have ht : c t = q :=
    (Specs.Geo0702.Core.TransportData.representative_apply β.val t).trans β.property.2
  have hcast {p q : M} (e : p = q) (v w : TangentSpace S p) :
      pairing g q (Specs.Geo0702.Core.TransportData.fiberCastValue e v)
        (Specs.Geo0702.Core.TransportData.fiberCastValue e w) = pairing g p v w := by
    cases e
    rfl
  unfold basedTransportValue Specs.Geo0702.Core.TransportData.transportValue transportAtValue
  rw [hcast, hcast]
  have hm : P202.LeviCivitaData.IsMetricCompatible g C := (leviCivitaConnection_spec g).2
  have hm' : P202.ParallelData.IsMetricConnection C g := hm
  have hh := P202.Geometry.ParallelTransport.transport_isometry C g hm' c s t
    (Specs.Geo0702.Core.TransportData.fiberCastValue
      (Specs.Geo0702.Core.TransportData.representative_apply β.val s).symm
      (Specs.Geo0702.Core.TransportData.fiberCastValue β.property.1.symm v))
    (Specs.Geo0702.Core.TransportData.fiberCastValue
      (Specs.Geo0702.Core.TransportData.representative_apply β.val s).symm
      (Specs.Geo0702.Core.TransportData.fiberCastValue β.property.1.symm w))
  exact hh.trans ((hcast _ _ _).trans (hcast _ _ _))

private theorem fiberCastValue_trans {p q r : M} (e : p = q) (e' : q = r)
    (u : TangentSpace S p) :
    Specs.Geo0702.Core.TransportData.fiberCastValue e'
      (Specs.Geo0702.Core.TransportData.fiberCastValue e u) =
      Specs.Geo0702.Core.TransportData.fiberCastValue (e.trans e') u := by
  cases e
  cases e'
  rfl

set_option maxHeartbeats 5000000 in
private theorem ambient_differential {N : Type u} [TopologicalSpace N]
    {T : SmoothManifold k .euclidean N}
    (g : RiemannianMetric S) (hg : LengthMetricComplete g)
    (E : BundleData.SmoothSubbundle (tangentBundle S) k)
    (F : BundleData.SmoothSubbundle (tangentBundle S) l)
    (hsplit : IsOrthogonalSplitting g E F)
    (hE : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) E)
    (hF : BundleData.IsParallelSubbundle (leviCivitaConnectionValue g) F)
    (i : N → M) (hi : IsSmoothMap T S i)
    (hrange : ∀ q, LinearMap.range (differential T S i hi q) = E.fiber (i q))
    (b : N) (V : SmoothManifold k .euclidean (Total b)) [ConnectedSpace (Total b)]
    (hV : IsSmoothCovering V T (projection b))
    (gV : RiemannianMetric V) (hgV : LengthMetricComplete gV)
    (P : (z : Total b) → F.fiber (i b) ≃ₗ[ℝ] F.fiber (i (projection b z)))
    (hrep : ∀ {q : N} (α : BasedPath T 0 1 b q) (w : F.fiber (i b)),
      (P (SubgroupCover.mk ⊥ α.toPath) w).val =
        basedTransportValue (leviCivitaConnectionValue g) (imagePath hi α) w.val)
    (u : F.fiber (i b)) (f : Total b → M) (hf : IsSmoothMap V S f)
    (hform : ∀ z, f z = geodesicEnd g (i (projection b z)) (P z u).val)
    (z : Total b) :
    ∀ w : TangentSpace V z,
      let β := verticalPath g hg (i (projection b z)) (P z u).val
      let L := differential V S f hf z
      L w ∈ E.fiber (f z) ∧
      L w = castTangent S (hform z).symm
        (basedTransportValue (leviCivitaConnectionValue g) β
          (differential T S i hi (projection b z) (differential V T (projection b) hV.2.1 z w))) := by
  intro w β L
  let C := leviCivitaConnectionValue g
  obtain ⟨z', ρ, d, m, hm, r, hz, hr, hρ, hρvel⟩ :=
    based_test_path gV hgV (distinguished b).val z w
  let α := imagePath hV.2.1 ρ
  let γ := imagePath hi α
  let a := IccExtend ρ.val.ordered ρ.val.toFun
  let c := IccExtend γ.val.ordered γ.val.toFun
  let u' := castTangent S γ.property.1.symm u.val
  let Q := rectanglePhase g γ.val u'
  have huv : u' ∈ F.fiber (γ.val firstTime) :=
    (castTangent_mem F γ.property.1.symm u.val).mpr u.property
  have hd (j : ℕ) (hj : j < d.count) :
      SmoothOnInterval S c (d.point j) (d.point (j+1)) :=
    smoothOnInterval_map hi (smoothOnInterval_map hV.2.1 (hρ j hj))
  have htan := imagePath_tangent hi E hrange α
  have hvρ := hasVelocity_on_smoothInterior (hρ m hm) hr
  have hvγ := P202.Geometry.GaussLemma.velocity_smooth_postcomposition _ hi (mem_univ (r : ℝ))
    (P202.Geometry.GaussLemma.velocity_smooth_postcomposition _ hV.2.1 (mem_univ (r : ℝ)) hvρ)
  have hvel := P202.Geometry.CurveCovariantDerivative.velocity_unique
    (mem_univ (r : ℝ)) uniqueDiffWithinAt_univ
    (hasVelocity_on_smoothInterior (hd m hm) hr) hvγ
  have hvE : velocity S c .twoSided r ∈ E.fiber (c r) := by
    rw [hvel]
    change _ ∈ E.fiber (i (projection b (a r)))
    rw [← hrange]
    exact LinearMap.mem_range_self _ _
  obtain ⟨σ, hσ, hstart, J, hJ, _, hJt⟩ :=
    rectangle_horizontal_derivative g hg E F hsplit hE hF γ.val u' huv d hd m hm r hr hvE
  have hpf (t : UnitTime) :
      initialPhase g γ.val u' t = (⟨i (projection b (ρ.val t)), (P (ρ.val t) u).val⟩ : Phase S) := by
    rw [phase_from_prefix g hi α, ← hrep (initialSegmentPath α t) u]
    have ht := lift_has_prefixClasses b hV ρ t
    change SubgroupCover.mk ⊥ (SubgroupCover.initialSegment α.toPath t) = ρ.val t at ht
    have hpref : SubgroupCover.mk ⊥ (initialSegmentPath α t).toPath =
        SubgroupCover.mk ⊥ (SubgroupCover.initialSegment α.toPath t) := by
      rw [initialSegmentPath, BasedPath.toPath_ofPath]
    exact congrArg (fun z' => (⟨i (projection b z'), (P z' u).val⟩ : Phase S)) (hpref.trans ht)
  have hcurve (t : UnitTime) : (Q (t, 1)).1 = f (ρ.val t) := by
    change (rectanglePhase g γ.val u' (t, 1)).1 = _
    rw [rectanglePhase_on, hpf, hform]
    rfl
  have hce : (fun s : ℝ => (Q (s, 1)).1) =ᶠ[𝓝 (r : ℝ)] f ∘ a := by
    have hsub := Icc_subset_Icc
      (SmoothManifolds.PathIntegration.Subdivision.point_mem d hm.le).1
      (SmoothManifolds.PathIntegration.Subdivision.point_mem d (by omega : m+1 ≤ d.count)).2
    filter_upwards [Icc_mem_nhds hr.1 hr.2] with s hs
    exact (hcurve ⟨s, hsub hs⟩).trans (congrArg f (IccExtend_val ρ.val.ordered ρ.val.toFun
      ⟨s, hsub hs⟩)).symm
  have hdw := P202.Geometry.GaussLemma.velocity_smooth_postcomposition f hf (mem_univ (r : ℝ)) hvρ
  have hresult := P202.Geometry.CurveCovariantDerivative.velocity_unique
    (mem_univ (r : ℝ)) uniqueDiffWithinAt_univ hdw (hasVelocity_congr hce (hJ 1))
  have ha : a r = z := (IccExtend_val ρ.val.ordered ρ.val.toFun r).trans hz
  have htrace (s : UnitTime) : σ s = β.val s := by
    rw [hσ]
    change (rectanglePhase g γ.val u' (r, s)).1 = ((riemannianGeodesicFamilyValue g).curve
      ⟨i (projection b z), (P z u).val⟩ s).1
    rw [rectanglePhase_on, hpf]
    exact congrArg (fun a => ((riemannianGeodesicFamilyValue g).curve
      ⟨i (projection b a), (P a u).val⟩ s).1) hz
  have hσβ : σ = β.val := PiecewiseSmoothPath.ext htrace
  subst σ
  have hw₀ : velocity V a .twoSided r = castTangent V ha.symm w := hρvel
  clear hρvel hz
  subst z
  have hw : velocity V a .twoSided r = w := hw₀
  rw [hw] at hvel hresult
  change L w = castTangent S hce.eq_of_nhds (J 1) at hresult
  refine ⟨hresult.symm ▸ (castTangent_mem E hce.eq_of_nhds (J 1)).mpr
    (hJt lastTime).2, ?_⟩
  rw [hresult]
  change castTangent S hce.eq_of_nhds (J lastTime) = _
  rw [(hJt lastTime).1, hvel]
  unfold basedTransportValue Specs.Geo0702.Core.TransportData.transportValue
  simp only [castTangent_eq_fiberCast (S := S), fiberCastValue_trans (S := S)] <;> rfl

open private leaf_factorization from MathGenome.Internal.SmoothManifoldCalculus.Geo06.MaximalIntegralLeaves

private theorem isometric_linearMap_injective {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {k l : ℕ} {V : SmoothManifold k .euclidean X}
    {U : SmoothManifold l .euclidean Y} (g : RiemannianMetric V) (h : RiemannianMetric U)
    (x : X) (y : Y) (L : TangentSpace V x →ₗ[ℝ] TangentSpace U y)
    (hL : ∀ a b, pairing h y (L a) (L b) = pairing g x a b) : Function.Injective L := by
  have hker : L.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro a ha
    by_contra hn
    have hh := hL a a
    change L a = 0 at ha
    rw [ha, map_zero] at hh
    exact (g.positive x _ hn).ne' hh.symm
  exact (LinearMap.ker_eq_bot (M := TangentSpace V x) (M₂ := TangentSpace U y) (f := L)).mp hker

private theorem intrinsic_localIsometry {X : Type u} [TopologicalSpace X] [ConnectedSpace X]
    (E : BundleData.SmoothSubbundle (tangentBundle S) k)
    (A : Set (ModelChart n .euclidean M)) (hA : IsCountableAdaptedAtlas (tangentDistribution E) A)
    (y : M) (V : SmoothManifold k .euclidean X) (gV : RiemannianMetric V) (x₀ : X) :
    letI := leafTopology A k y
    ∀ (U : SmoothManifold k .euclidean (leafSet A k y)) (g : RiemannianMetric S)
      (j : RiemannianMetric U) (f : X → leafSet A k y),
      HasPlaqueCharts A y U →
    ∀ (hU : IsIntegralLeaf (tangentDistribution E) A y U),
      IsMetricPreserving j g Subtype.val (differential U S Subtype.val hU.1) →
    ∀ (hsm : IsSmoothMap V S (Subtype.val ∘ f)),
      (∀ z w, differential V S (Subtype.val ∘ f) hsm z w ∈ E.fiber (f z).val) →
      IsMetricPreserving gV g (Subtype.val ∘ f) (differential V S (Subtype.val ∘ f) hsm) →
    ∃ hf : IsLocalIsometry gV j f,
      ∀ z w, differential U S Subtype.val hU.1 (f z) (differential V U f hf.1.1 z w) =
        differential V S (Subtype.val ∘ f) hsm z w := by
  letI : TopologicalSpace (leafSet A k y) := leafTopology A k y
  intro U g j f hUA hU hmetric hsm htangent hambient
  let d := differential V S (Subtype.val ∘ f) hsm
  have hinj (z : X) : Function.Injective (d z) :=
    isometric_linearMap_injective gV g z (f z).val (d z) (hambient z)
  have heqrange (z : X) : LinearMap.range (d z) = E.fiber (f z).val := by
    letI := (SmoothManifolds.tangent_dimension V z).1
    letI := (SmoothManifolds.tangent_dimension U (f z)).1
    letI := (SmoothManifolds.tangent_dimension S (f z).val).1
    refine Submodule.eq_of_le_of_finrank_eq (S₁ := (d z).range) (S₂ := E.fiber (f z).val) ?_ ?_
    · rintro w ⟨u, rfl⟩
      exact htangent z u
    · have h1 : Module.finrank ℝ (LinearMap.range (d z)) = k :=
        (LinearMap.finrank_range_of_inj (f := d z) (hinj z)).trans
          (SmoothManifolds.tangent_dimension V z).2
      have h2 : Module.finrank ℝ (E.fiber (f z).val) = k := by
        let D := differential U S Subtype.val hU.1 (f z)
        have hDi := isometric_linearMap_injective j g (f z) (f z).val D (hmetric (f z))
        exact (congrArg (fun H : Submodule ℝ (TangentSpace S (f z).val) =>
          Module.finrank ℝ H) (leaf_differential_range hU hU.1 (f z))).symm.trans
            ((LinearMap.finrank_range_of_inj (f := D) hDi).trans
              (SmoothManifolds.tangent_dimension U (f z)).2)
      exact h1.trans h2.symm
  have hint :=
    (Geo06.DistributionInvolutivity.smooth_integral_immersion_iff V (tangentDistribution E)
      (Subtype.val ∘ f) hsm).mpr (fun z => ⟨hinj z, heqrange z⟩)
  obtain ⟨φ, hφ, _⟩ := leaf_factorization (tangentDistribution E) A hA y U hUA hU
    (Subtype.val ∘ f) hint x₀ (f x₀).property
  have hφf : φ = f := funext fun z => Subtype.ext (hφ.1 z)
  have hs : IsSmoothMap V U f := hφf ▸
    (hφ.2.2.2 ⊤ ⊤ V.smoothStructure.property.1 (by simp) le_rfl hsm).1
  have hcomp (z : X) :
      (differential U S Subtype.val hU.1 (f z)).comp (differential V U f hs z) = d z := by
    obtain ⟨D, _, hD⟩ := SmoothManifolds.differential_exists V S (Subtype.val ∘ f) hsm z
    change _ = differential V S (Subtype.val ∘ f) hsm z
    rw [hD _ (SmoothManifolds.differential_spec V S _ hsm z)]
    exact hD _ (SmoothManifolds.differential_comp V U S f Subtype.val hs hU.1 z _ _
      (SmoothManifolds.differential_spec V U f hs z)
      (SmoothManifolds.differential_spec U S Subtype.val hU.1 (f z)))
  have hcomp' (z : X) (w : TangentSpace V z) :
      differential U S Subtype.val hU.1 (f z) (differential V U f hs z w) = d z w :=
    congrArg (fun L : TangentSpace V z →ₗ[ℝ] TangentSpace S (f z).val => L w) (hcomp z)
  have hbij (z : X) : Function.Bijective (differential V U f hs z) := by
    have hi : Function.Injective (differential V U f hs z) := by
      intro u v he
      apply hinj z
      rw [← hcomp' z u, ← hcomp' z v, he]
    letI := (SmoothManifolds.tangent_dimension V z).1
    letI := (SmoothManifolds.tangent_dimension U (f z)).1
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (V := TangentSpace V z) (V₂ := TangentSpace U (f z))
      ((SmoothManifolds.tangent_dimension V z).2.trans
        (SmoothManifolds.tangent_dimension U (f z)).2.symm)
      (f := differential V U f hs z)).mp hi⟩
  have hd := P202.Geometry.ExponentialPullbackComplete.localDiffeomorphism_of_bijective_differential
    V U f hs (differential V U f hs) (SmoothManifolds.differential_spec V U f hs) hbij
  refine ⟨⟨hd, differential V U f hs, SmoothManifolds.differential_spec V U f hs, ?_⟩, hcomp'⟩
  intro z u v
  rw [← hmetric (f z), hcomp', hcomp']
  exact hambient z u v

private theorem pairing_castTangent (g : RiemannianMetric S) {p q : M}
    (e : p = q) (u v : TangentSpace S p) :
    pairing g q (castTangent S e u) (castTangent S e v) = pairing g p u v := by
  cases e
  rfl

set_option maxHeartbeats 1600000 in
theorem leafShift : LeafShiftStatement.{u} := by
  intro n k l M _ _ S g hg E F hsplit hE hF A hA x v hv y
  letI : TopologicalSpace (leafSet A k x) := leafTopology A k x
  letI : TopologicalSpace (leafSet A k y) := leafTopology A k y
  intro T U h j hConnT hConnU hTA hUA hT hU hmetricT hmetricU b c hb hc
    V W gV gW hV hW hproj hproj'
  letI := hConnT
  letI := hConnU
  have hrange := leaf_differential_range hT hT.1
  obtain ⟨P, f, hP, htrace, hbase, hrep, hphase⟩ :=
    rectangleEndpoints g hg E F hsplit hE hF A hA x v hv T U h hUA hT.1 hrange b hb V hV
  let w₀ : F.fiber b.val :=
    ⟨castTangent S hb.symm v, (castTangent_mem F hb.symm v).mpr hv⟩
  have hsAmbient : IsSmoothMap V S (Subtype.val ∘ f) := by
    have hs := ambient_shift_smooth g hg F Subtype.val b V P hP w₀
    have he : (Subtype.val ∘ f) =
        fun z => geodesicEnd g (projection b z).val (P z w₀).val := funext hphase
    rw [he]
    exact hs
  have hmarked : f (distinguished b).val = c := Subtype.ext (hbase.trans hc.symm)
  obtain ⟨hsc, hs, _, _, _, _, _⟩ := UniversalCover.smoothCover T b
  obtain ⟨hsc', hs', _, _, _, _, _⟩ := UniversalCover.smoothCover U c
  letI := hsc
  letI := hsc'
  have hcover : Covering (projection b) :=
    (covering_iff _).mpr ⟨hV.1, hs⟩
  have hcover' : Covering (projection c) :=
    (covering_iff _).mpr ⟨hW.1, hs'⟩
  have hh := LeafCompleteness.intrinsicLeaf_complete g E hE hg A hA x T h hConnT
    hTA hT hT.1 hmetricT
  have hcomplete := (componentwiseComplete_iff gV).mp
    (P202.Geometry.CoveringMetricCompleteness.componentwiseComplete_of_covering
      gV h (projection b) hcover hproj ((componentwiseComplete_iff h).mpr hh))
  suffices hlocal : ∃ hf : IsLocalIsometry gV j f,
      ∀ z : Total b,
        ∃ β : BasedPath S 0 1 (projection b z).val (f z).val,
          (∀ (q : leafSet A k x) (α : BasedPath T 0 1 b q)
              (γ : BasedPath S 0 1 b.val q.val),
            IsImagePath Subtype.val α γ → SubgroupCover.mk ⊥ α.toPath = z →
            ∀ s : UnitTime, β.val s =
              (rectanglePhase g γ.val
                (castTangent S (hb.symm.trans γ.property.1.symm) v) (1, s)).1) ∧
          ∀ w : TangentSpace V z,
            differential U S Subtype.val hU.1 (f z)
              (differential V U f hf.1.1 z w) =
            basedTransportValue (leviCivitaConnectionValue g) β
              (differential T S Subtype.val hT.1 (projection b z)
                (differential V T (projection b) hproj.1.1 z w)) by
    obtain ⟨hf, hdiff⟩ := hlocal
    obtain ⟨hfcover, hsurj, _⟩ := completeLocalIsometry hf hcomplete
    refine ⟨f, hf, hmarked, htrace, hdiff, hfcover, hsurj, ?_⟩
    exact basedIsometricLift gV gW j f (projection c) (distinguished b).val
      (distinguished c).val hf hproj' ((covering_iff _).mpr ⟨hfcover, hsurj⟩) hcover' hmarked
  let Amap : Total b → M := Subtype.val ∘ f
  let dA := differential V S Amap hsAmbient
  have hD := ambient_differential g hg E F hsplit hE hF Subtype.val hT.1 hrange b V hV
    gV hcomplete P hrep w₀ Amap hsAmbient hphase
  have hTan (z : Total b) (w : TangentSpace V z) : dA z w ∈ E.fiber (f z).val :=
    (hD z w).1
  obtain ⟨L, hL, hm⟩ := hproj.2
  have hprojMetric : IsMetricPreserving gV h (projection b)
      (differential V T (projection b) hproj.1.1) := by
    have he (z : Total b) : differential V T (projection b) hproj.1.1 z = L z := by
      obtain ⟨K, _, hK⟩ := SmoothManifolds.differential_exists V T (projection b) hproj.1.1 z
      rw [hK _ (SmoothManifolds.differential_spec V T _ hproj.1.1 z), hK _ (hL z)]
    intro z u v
    rw [he]
    exact hm z u v
  have hambient : IsMetricPreserving gV g Amap dA := by
    intro z u v
    let β := verticalPath g hg (projection b z).val (P z w₀).val
    let dproj (w : TangentSpace V z) :=
      differential T S Subtype.val hT.1 (projection b z)
        (differential V T (projection b) hV.2.1 z w)
    have he (w : TangentSpace V z) :
        dA z w = castTangent S (hphase z).symm
          (basedTransportValue (leviCivitaConnectionValue g) β (dproj w)) := (hD z w).2
    change pairing g (f z).val (dA z u) (dA z v) = pairing gV z u v
    rw [he u, he v, pairing_castTangent, basedTransport_tangent_pairing]
    exact (hmetricT (projection b z) _ _).trans (hprojMetric z u v)
  obtain ⟨hf, hcomp⟩ := intrinsic_localIsometry E A hA y V gV (distinguished b).val
    U g j f hUA hU hmetricU hsAmbient hTan hambient
  refine ⟨hf, ?_⟩
  intro z
  let β := verticalPath g hg (projection b z).val (P z w₀).val
  refine ⟨⟨β.val, β.property.1, β.property.2.trans (hphase z).symm⟩, ?_, ?_⟩
  · intro q α γ hγ hz s
    rw [TransverseTransport.eq_imagePath hT.1 α γ hγ]
    let δ := imagePath hT.1 α
    let Q (z' : Total b) : Phase S := ⟨(projection b z').val, (P z' w₀).val⟩
    have hend : β.val s = ((riemannianGeodesicFamilyValue g).curve
        ⟨q.val, basedTransportValue (leviCivitaConnectionValue g) δ w₀.val⟩ s).1 := by
      change ((riemannianGeodesicFamilyValue g).curve (Q z) s).1 = _
      rw [← hz]
      change ((riemannianGeodesicFamilyValue g).curve
        ⟨q.val, (P (SubgroupCover.mk ⊥ α.toPath) w₀).val⟩ s).1 = _
      rw [hrep α w₀]
    have hcast : castTangent S δ.property.1.symm w₀.val =
        castTangent S (hb.symm.trans δ.property.1.symm) v :=
      castTangent_trans hb.symm δ.property.1.symm v
    exact hend.trans ((congrArg Sigma.fst (terminal_rectangle g δ w₀.val s)).symm.trans
      (congrArg (fun u => (rectanglePhase g δ.val u (1, s)).1) hcast))
  · intro w
    rw [hcomp z w, (hD z w).2]
    unfold basedTransportValue
    simp only [castTangent_eq_fiberCast, fiberCastValue_trans]
    rfl

end Shift

end Geo0702.Holonomy.LeafShift
