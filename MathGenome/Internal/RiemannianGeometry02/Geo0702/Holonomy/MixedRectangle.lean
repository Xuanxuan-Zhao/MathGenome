import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.MixedRectangle
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Complete
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Normal
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Transport
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.LocalProduct
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ParallelCriterion
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.JacobiVariation

set_option autoImplicit false
noncomputable section

namespace Geo0702.Holonomy.MixedRectangle

open Set Filter
open scoped Topology ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.PathIntegrationData
  SmoothManifolds.MaximalFlowData SmoothManifolds.FrobeniusData SmoothManifolds.LeafData
open Geo0702.BundleData (SmoothSubbundle IsParallelSubbundle)
open P202.ConnectionData P202.MetricData P202.GeodesicData P202.ExponentialData
  P202.ExponentialJacobiData P202.CurvatureData P202.JacobiData P202.CurveConnectionData
  P202.JacobiVariationData
open Specs.Geo0702.Core.Geodesics (leviCivitaConnectionValue riemannianGeodesicFamilyValue
  exponentialAtValue)
open Specs.Geo0702.Core.TransportData (transportAtValue)
open Specs.Geo0702.Holonomy.MixedRectangle
open Specs.Geo0702.Holonomy.SplittingLeaves (IsTangentPath tangentDistribution)
open Specs.Geo0702.Holonomy.LocalProduct (IsOrthogonalSplitting)

universe u
variable {n k l : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem rectanglePhase_on (g : RiemannianMetric S) (α : PiecewiseSmoothPath S 0 1)
    (v : TangentSpace S (α firstTime)) (t : UnitTime) (s : ℝ) :
    rectanglePhase g α v (t, s) = (riemannianGeodesicFamilyValue g).curve
      (initialPhase g α v t) s := by
  unfold rectanglePhase
  rw [projIcc_of_mem _ t.property]

theorem rectangle_exponential [ConnectedSpace M] (g : RiemannianMetric S)
    (hg : P202.CompletenessData.LengthMetricComplete g) (α : PiecewiseSmoothPath S 0 1)
    (v : TangentSpace S (α firstTime)) (t : UnitTime) (s : ℝ) :
    ∃ h : (⟨α t, s • (initialPhase g α v t).2⟩ : Phase S) ∈
        P202.ExponentialData.exponentialDomain (riemannianGeodesicFamilyValue g),
      (rectanglePhase g α v (t, s)).1 = exponentialAtValue (riemannianGeodesicFamilyValue g)
        (α t) ⟨s • (initialPhase g α v t).2, h⟩ := by
  obtain ⟨hdom, hrad⟩ := riemannianExponential_radial g (α t) (initialPhase g α v t).2 s
  have ht : s ∈ ((riemannianGeodesicFamilyValue g).interval (initialPhase g α v t)).carrier := by
    rw [complete_geodesicDomain g hg]
    trivial
  have hs := hdom.mp ht
  refine ⟨hs, ?_⟩
  rw [rectanglePhase_on]
  exact (hrad hs).symm

private theorem rectangle_geodesic [ConnectedSpace M] (g : RiemannianMetric S)
    (hg : P202.CompletenessData.LengthMetricComplete g) (α : PiecewiseSmoothPath S 0 1)
    (v : TangentSpace S (α firstTime)) (t : ℝ) :
    IsGeodesicOn S (leviCivitaConnectionValue g) univ
      (fun s => rectanglePhase g α v (t, s)) := by
  let w := initialPhase g α v (projIcc 0 1 (by norm_num) t)
  have h := (riemannianGeodesicFamily_spec g w).2.2.1
  rw [complete_geodesicDomain g hg w] at h
  exact h

private theorem rectangle_initial (g : RiemannianMetric S)
    (α : PiecewiseSmoothPath S 0 1) (v : TangentSpace S (α firstTime)) (t : UnitTime) :
    rectanglePhase g α v (t, 0) = initialPhase g α v t := by
  rw [rectanglePhase_on]
  exact (riemannianGeodesicFamily_spec g (initialPhase g α v t)).2.1

/-- Local smooth extensions of a curve supply the one-sided germs at both
endpoints of a closed interval. -/
private theorem smoothOnInterval_of_local_extensions (c : ℝ → M) {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Icc a b, ∃ d : ℝ → M,
      d =ᶠ[𝓝[Icc a b] t] c ∧ ContinuousAt d t ∧
      ∀ e ∈ S.smoothStructure.val, d t ∈ e.source →
        ∃ W : Set ℝ, IsOpen W ∧ t ∈ W ∧ ContDiffOn ℝ ∞ (fun r => (e (d r)).val) W) :
    SmoothOnInterval S c a b := by
  refine ⟨hab, fun t ht => ?_, fun t ht hab' => ?_⟩
  · obtain ⟨d, heq, hd, _⟩ := h t ht
    exact hd.continuousWithinAt.congr_of_eventuallyEq_of_mem heq.symm ht
  · obtain ⟨d, heq, hd, hs⟩ := h t ht
    let shift : ℝ → ℝ := fun r => t + r
    have hshift : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
    have h0 : shift 0 = t := add_zero t
    have hlim : Tendsto shift (𝓝[curveParameterSet (sideAt a b t)] 0) (𝓝[Icc a b] t) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · rw [← h0]
        exact hshift.continuous.continuousWithinAt
      · have hnear : Tendsto shift (𝓝[curveParameterSet (sideAt a b t)] 0) (𝓝 t) := by
          rw [← h0]
          exact hshift.continuous.continuousWithinAt
        have hlo : ∀ᶠ r in 𝓝[curveParameterSet (sideAt a b t)] 0, a ≤ shift r := by
          by_cases ha : t = a
          · filter_upwards [self_mem_nhdsWithin] with r hr
            have hr' : 0 ≤ r := by simpa [sideAt, ha, curveParameterSet] using hr
            simpa [shift, ha] using hr'
          · filter_upwards [hnear (Ioi_mem_nhds (lt_of_le_of_ne ht.1 (Ne.symm ha)))] with r hr
            exact (show a < shift r from hr).le
        have hhi : ∀ᶠ r in 𝓝[curveParameterSet (sideAt a b t)] 0, shift r ≤ b := by
          by_cases hb : t = b
          · have hba : b ≠ a := by linarith
            filter_upwards [self_mem_nhdsWithin] with r hr
            have hr' : r ≤ 0 := by simpa [sideAt, hba, hb, curveParameterSet] using hr
            simpa [shift, hb] using hr'
          · filter_upwards [hnear (Iio_mem_nhds (lt_of_le_of_ne ht.2 hb))] with r hr
            exact (show shift r < b from hr).le
        filter_upwards [hlo, hhi] with r hr₁ hr₂
        exact ⟨hr₁, hr₂⟩
    have hdt := heq.eq_of_nhdsWithin ht
    refine ⟨congrArg c h0, ?_, ?_⟩
    · have hc : ContinuousWithinAt c (Icc a b) t :=
        hd.continuousWithinAt.congr_of_eventuallyEq_of_mem heq.symm ht
      change Tendsto (c ∘ shift) _ (𝓝 (c (shift 0)))
      rw [h0]
      exact (show Tendsto c (𝓝[Icc a b] t) (𝓝 (c t)) from hc).comp hlim
    · intro e he hc
      obtain ⟨W, hW, htW, hDW⟩ := hs e he (hdt.symm ▸ hc)
      refine ⟨shift ⁻¹' W, hW.preimage hshift.continuous, by simpa [h0] using htW,
        (fun r => (e (d r)).val) ∘ shift, hDW.comp hshift.contDiffOn (fun _ hr => hr), ?_⟩
      exact (heq.symm.comp_tendsto hlim).fun_comp (fun p => (e p).val)

private theorem preserves_subbundle (g : RiemannianMetric S)
    (E : SmoothSubbundle (tangentBundle S) k)
    (hE : IsParallelSubbundle (leviCivitaConnectionValue g) E)
    {a b : ℝ} (α : PiecewiseSmoothPath S a b) (s t : Icc a b)
    (x : TangentSpace S (α s)) (hx : x ∈ E.fiber (α s)) :
    transportAtValue (leviCivitaConnectionValue g) α s t x ∈ E.fiber (α t) := by
  have hc := (leviCivitaConnection_spec g).2
  have he := (ParallelCriterion.parallelSubbundle_iff_transport
    (leviCivitaConnectionValue g) g hc (D := E)).mp hE (γ := α) s t
  have hm : transportAtValue (leviCivitaConnectionValue g) α s t x ∈
      transportAtValue (leviCivitaConnectionValue g) α s t ''
        (E.fiber (α s) : Set (TangentSpace S (α s))) := ⟨x, hx, rfl⟩
  change transportAtValue (leviCivitaConnectionValue g) α s t x ∈
    (E.fiber (α t) : Set (TangentSpace S (α t)))
  exact he ▸ hm

private theorem initialPhase_mem (g : RiemannianMetric S)
    (E : SmoothSubbundle (tangentBundle S) k)
    (hE : IsParallelSubbundle (leviCivitaConnectionValue g) E)
    (α : PiecewiseSmoothPath S 0 1) (v : TangentSpace S (α firstTime))
    (hv : v ∈ E.fiber (α firstTime)) (t : UnitTime) :
    (initialPhase g α v t).2 ∈ E.fiber (α t) :=
  preserves_subbundle g E hE α firstTime t v hv

private theorem endpoint_path_lift (E : SmoothSubbundle (tangentBundle S) k)
    (γ : PiecewiseSmoothPath S 0 1)
    (hγ : IsTangentPath (tangentDistribution E) γ) :
    ∀ (A : Set (SmoothManifolds.ModelData.ModelChart n .euclidean M)),
      IsCountableAdaptedAtlas (tangentDistribution E) A →
      letI := leafTopology A k (γ firstTime)
      ∀ T : SmoothManifold k .euclidean (leafSet A k (γ firstTime)),
        HasPlaqueCharts A (γ firstTime) T →
        ∃! η : PiecewiseSmoothPath T 0 1, ∀ t : UnitTime, (η t).val = γ t := by
  intro A hA T hT
  exact SplittingLeaves.tangent_path_lift (tangentDistribution E) A hA γ hγ T hT

/-- A parallel field with zero mixed curvature solves the Jacobi IVP. -/
private theorem variation_eq_parallel (g : RiemannianMetric S)
    (R : CurvatureTensor S) (hR : RepresentsCurvature (leviCivitaConnectionValue g) R)
    (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S)
    (hq : IsGeodesicOn S (leviCivitaConnectionValue g) I.carrier q)
    (h0 : (0 : ℝ) ∈ I.carrier)
    (V : GeodesicVariation (leviCivitaConnectionValue g) q I.carrier)
    (J K : (s : ℝ) → TangentSpace S (q s).1)
    (hJ : IsVariationField V J) (hjet : HasInitialVelocityJet V 0 0)
    (hinit : K 0 = J 0)
    (hK : ∀ s ∈ I.carrier, HasCovariantDerivativeAt (leviCivitaConnectionValue g)
      (fun t => (q t).1) K s 0)
    (hcurv : ∀ s ∈ I.carrier, R.val (q s).1 (K s) (q s).2 (q s).2 = 0) :
    ∀ s ∈ I.carrier, J s = K s := by
  let C := leviCivitaConnectionValue g
  have hc := leviCivitaConnection_spec g
  have hJ' := jacobi_geodesicVariation S g C hc R hR _ I.isOpen q V J hJ
  have hJ₀ := P202.Geometry.JacobiVariation.variation_initial_derivative g C hc I.isOpen
    V J hJ 0 h0 0 hjet
  have hK' : IsJacobiField C R I.carrier q K := by
    refine ⟨fun _ => 0, ?_⟩
    intro s hs
    refine ⟨hK s hs, ?_⟩
    rw [hcurv s hs]
    suffices hz : HasCovariantDerivativeAt C (fun t => (q t).1) (fun _ => 0) s 0 by
      exact Eq.mp (congrArg (fun D : TangentSpace S (q s).1 =>
        HasCovariantDerivativeAt C (fun t => (q t).1) (fun _ => 0) s D)
        (neg_zero (G := TangentSpace S (q s).1)).symm) hz
    obtain ⟨U, hU, hp, ⟨b⟩⟩ :=
      SmoothManifolds.ConstantRankBundles.exists_localFrame (tangentBundle S) (q s).1
    refine ⟨(q s).2, (hq s hs).1, U, hU, b, hp, 0, ?_, ?_⟩
    · simpa only [funext (P202.Geometry.ParallelTransport.coefficientsAlong_zero b
        (fun t => (q t).1))] using
        hasDerivWithinAt_const s univ (0 : SmoothManifolds.ModelData.Euclidean n)
    · simp [frameDerivative, P202.Geometry.ParallelTransport.coefficientsAlong_zero]
  obtain ⟨L, _, _, _, huniq⟩ :=
    jacobi_initialValue S g C hc R hR I q hq 0 h0 (J 0) 0
  intro s hs
  exact (huniq J hJ' rfl hJ₀ s hs).trans (huniq K hK' hinit (hK 0 h0) s hs).symm


private theorem variation_eq_parallel_of_splitting (g : RiemannianMetric S)
    (E₁ : SmoothSubbundle (tangentBundle S) k) (E₂ : SmoothSubbundle (tangentBundle S) l)
    (hsplit : IsOrthogonalSplitting g E₁ E₂)
    (h₁ : IsParallelSubbundle (leviCivitaConnectionValue g) E₁)
    (h₂ : IsParallelSubbundle (leviCivitaConnectionValue g) E₂)
    (R : CurvatureTensor S) (hR : RepresentsCurvature (leviCivitaConnectionValue g) R)
    (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S)
    (hq : IsGeodesicOn S (leviCivitaConnectionValue g) I.carrier q)
    (h0 : (0 : ℝ) ∈ I.carrier)
    (V : GeodesicVariation (leviCivitaConnectionValue g) q I.carrier)
    (J K : (s : ℝ) → TangentSpace S (q s).1)
    (hJ : IsVariationField V J) (hjet : HasInitialVelocityJet V 0 0) (hinit : K 0 = J 0)
    (hK : ∀ s ∈ I.carrier, HasCovariantDerivativeAt (leviCivitaConnectionValue g)
      (fun t => (q t).1) K s 0)
    (hK₁ : ∀ s ∈ I.carrier, K s ∈ E₁.fiber (q s).1)
    (hq₂ : ∀ s ∈ I.carrier, (q s).2 ∈ E₂.fiber (q s).1) :
    ∀ s ∈ I.carrier, J s = K s := by
  refine variation_eq_parallel g R hR I q hq h0 V J K hJ hjet hinit hK (fun s hs => ?_)
  exact LocalProduct.mixed_curvature g (leviCivitaConnectionValue g) E₁ E₂
    (leviCivitaConnection_spec g) hsplit h₁ h₂ R hR (q s).1 (K s) (q s).2 (q s).2
    (Or.inl ⟨hK₁ s hs, hq₂ s hs⟩)

/-- A coordinate extension for a constant family of paths on a selected piece. -/
private theorem constantPathFamily_smoothPiece (α : PiecewiseSmoothPath S 0 1)
    {a b : ℝ} (hab : a < b) (hα : SmoothOnInterval S (IccExtend α.ordered α.toFun) a b) :
    Specs.Geo0702.Core.Transport.SmoothFamilyPiece (fun _ : ℝ => α) univ a b := by
  intro p _ t ht c hc hp
  obtain ⟨W, hW, h0, F, hF, heq⟩ := (hα.2.2 t ht hab).2.2 c hc hp
  let shift : ℝ × ℝ → ℝ := fun q => q.2 - t
  have hshift : ContDiff ℝ ∞ shift := contDiff_snd.sub contDiff_const
  have hshift0 : shift (p, t) = 0 := sub_self t
  have hlim : Tendsto shift (𝓝[(univ : Set ℝ) ×ˢ Icc a b] (p, t))
      (𝓝[curveParameterSet (sideAt a b t)] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · rw [← hshift0]
      exact hshift.continuous.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact SmoothManifolds.PathIntegration.sub_mapsTo_side ht hq.2
  refine ⟨shift ⁻¹' W, hW.preimage hshift.continuous, ?_, F ∘ shift,
    hF.comp hshift.contDiffOn (fun _ h => h), ?_⟩
  · change shift (p, t) ∈ W
    rwa [hshift0]
  · simpa only [Function.comp_def, shift, add_sub_cancel] using (heq.comp_tendsto hlim).symm

private theorem transportedCoordinates_extension (g : RiemannianMetric S)
    (α : PiecewiseSmoothPath S 0 1) (v : TangentSpace S (α firstTime))
    (d : Subdivision 0 1)
    (hα : ∀ i < d.count, SmoothOnInterval S (IccExtend α.ordered α.toFun)
      (d.point i) (d.point (i + 1)))
    (i : ℕ) (hi : i < d.count) (t : UnitTime)
    (ht : (t : ℝ) ∈ Icc (d.point i) (d.point (i + 1)))
    (c : SmoothManifolds.BundleOperationsData.TangentIndex S)
    (hc : α t ∈ (tangentBundle S).baseSet c) :
    Specs.Geo0702.Core.Transport.HasSmoothExtensionAt
      (fun r : ℝ => (((tangentBundle S).trivialization c)
        ⟨(initialPhase g α v (projIcc 0 1 (by norm_num) r)).1,
          (initialPhase g α v (projIcc 0 1 (by norm_num) r)).2⟩).2)
      (Icc (d.point i) (d.point (i + 1))) t := by
  have hd : 0 < d.count := Nat.zero_lt_of_lt hi
  let m := d.count - 1
  have hm : m + 1 = d.count := by dsimp [m]; omega
  let node : Fin (m + 2) → ℝ := fun i => d.point i
  have hmono : Monotone node := by
    intro j k hjk
    exact SmoothManifolds.PathIntegration.Subdivision.point_le_point d
      (by have := j.isLt; omega) (by have := k.isLt; omega) hjk
  have hlast : node (Fin.last (m + 1)) = 1 := by
    change d.point (m + 1) = 1
    rw [hm, d.last]
  have hpiece : ∀ i' : Fin (m + 1), Specs.Geo0702.Core.Transport.SmoothFamilyPiece
      (fun _ : ℝ => α) univ (node i'.castSucc) (node i'.succ) := by
    intro i'
    have hi' : i'.val < d.count := hm ▸ i'.isLt
    exact constantPathFamily_smoothPiece α
      (SmoothManifolds.PathIntegration.Subdivision.start_lt_end d hi') (hα i' hi')
  let C := leviCivitaConnectionValue g
  let B := tangentBundle S
  obtain ⟨j, hj⟩ := B.covers (α firstTime)
  let x := B.fiberCoordinates j (α firstTime) hj v
  have hx : (B.trivialization j).symm (α firstTime) x = v := by
    rw [← B.fiberCoordinates_symm_apply j (α firstTime) hj x]
    exact (B.fiberCoordinates j (α firstTime) hj).symm_apply_apply _
  let i' : Fin (m + 1) := ⟨i, by omega⟩
  obtain ⟨W, hW, htw, F, hF, heq⟩ := parallelTransportAt_smooth C (fun _ : ℝ => α)
    univ isOpen_univ (α.continuous.comp continuous_snd).continuousOn node hmono
    d.first hlast hpiece firstTime i' j c 0 (mem_univ _) t ht hj hc x
  let embed : ℝ → (ℝ × ℝ) × Euclidean n := fun r => ((0, r), x)
  have he : ContDiff ℝ ∞ embed := (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
  have hlim : Tendsto embed (𝓝[Icc (d.point i) (d.point (i + 1))] (t : ℝ))
      (𝓝[(univ ×ˢ Icc (d.point i) (d.point (i + 1))) ×ˢ univ] (embed t)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact he.continuous.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact ⟨⟨mem_univ _, hr⟩, mem_univ _⟩
  refine ⟨embed ⁻¹' W, hW.preimage he.continuous, htw, F ∘ embed,
    hF.comp he.contDiffOn (fun _ hr => hr), ?_⟩
  filter_upwards [heq.comp_tendsto hlim] with r hr
  dsimp only [embed, Function.comp_apply] at hr
  exact hr.trans (by rw [hx]; rfl)

/-- Extend the actual initial phase curve in a tangent chart on each closed piece. -/
private theorem initialPhase_extension (g : RiemannianMetric S)
    (α : PiecewiseSmoothPath S 0 1) (v : TangentSpace S (α firstTime))
    (d : Subdivision 0 1)
    (hα : ∀ i < d.count, SmoothOnInterval S (IccExtend α.ordered α.toFun)
      (d.point i) (d.point (i + 1)))
    (i : ℕ) (hi : i < d.count) (t : UnitTime)
    (ht : (t : ℝ) ∈ Icc (d.point i) (d.point (i + 1))) :
    ∃ (U : Set ℝ) (w : ℝ → Phase S)
      (e : ModelChart (n + n) .euclidean (Phase S)),
      e ∈ (phaseManifold S).smoothStructure.val ∧ IsOpen U ∧ (t : ℝ) ∈ U ∧
      (w =ᶠ[𝓝[Icc (d.point i) (d.point (i + 1))] (t : ℝ)]
        fun r => initialPhase g α v (projIcc 0 1 (by norm_num) r)) ∧
      ∀ r ∈ U, w r ∈ e.source ∧ ContinuousAt w r ∧
        ContDiffAt ℝ ∞ (fun y => (e (w y)).val) r := by
  let B := tangentStructure S
  let b : ℝ → Phase S := fun r => initialPhase g α v (projIcc 0 1 (by norm_num) r)
  let K := Icc (d.point i) (d.point (i + 1))
  have hb : b t = initialPhase g α v t := by simp only [b, projIcc_of_mem _ t.property]
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 (α t)
  let e := B.chart c hc
  have he := SmoothManifolds.TangentBundle.chart_mem S B c hc
  have hbase : α t ∈ (tangentBundle S).baseSet ⟨c, hc⟩ := by
    rw [(tangentRealization S).baseSet]
    exact hp
  obtain ⟨V, hV, htV, F, hF, hf⟩ :=
    transportedCoordinates_extension g α v d hα i hi t ht ⟨c, hc⟩ hbase
  obtain ⟨W, hW, h0, G, hG, hg⟩ := ((hα i hi).2.2 t ht
    (SmoothManifolds.PathIntegration.Subdivision.start_lt_end d hi)).2.2 c hc
      (by simpa only [IccExtend_val] using hp)
  let shift : ℝ → ℝ := fun r => r - t
  have hshift : ContDiff ℝ ∞ shift := contDiff_id.sub contDiff_const
  have hshift0 : shift t = 0 := sub_self _
  have hlim : Tendsto shift (𝓝[K] (t : ℝ))
      (𝓝[curveParameterSet (sideAt (d.point i) (d.point (i + 1)) t)] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · rw [← hshift0]
      exact hshift.continuous.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact SmoothManifolds.PathIntegration.sub_mapsTo_side ht hq
  have hcoord : (fun r => (c (b r).1).val) =ᶠ[𝓝[K] (t : ℝ)] (G ∘ shift) := by
    simpa only [b, initialPhase, IccExtend, Function.comp_def, shift, add_sub_cancel] using
      hg.comp_tendsto hlim
  have hbct : (b t).1 ∈ c.source := by simpa only [hb, initialPhase] using hp
  have hnear : ∀ᶠ r in 𝓝[K] (t : ℝ), (b r).1 ∈ c.source := by
    have hcont : Continuous (fun r => (b r).1) :=
      α.continuous.comp (continuous_projIcc (h := by norm_num))
    exact nhdsWithin_le_nhds (hcont.continuousAt (x := (t : ℝ))
      (c.open_source.mem_nhds hbct))
  let L := B.productCoordinates.linearEquiv.toContinuousLinearEquiv
  let H : ℝ → Euclidean (n + n) := fun r => L (G (shift r), F r)
  let h : ℝ → modelSet (n + n) .euclidean := fun r => ⟨H r, mem_univ _⟩
  have hH : ContDiffOn ℝ ∞ H ((shift ⁻¹' W) ∩ V) := by
    exact L.contDiff.contDiffOn.comp
      (((hG.comp hshift.contDiffOn (fun _ hx => hx)).mono inter_subset_left).prodMk
        (hF.mono inter_subset_right)) (mapsTo_univ _ _)
  have hchart : ∀ᶠ r in 𝓝[K] (t : ℝ), b r ∈ e.source ∧ h r = e (b r) := by
    filter_upwards [hf, hcoord, hnear] with r hr₁ hr₂ hr₃
    refine ⟨by rwa [B.chart_source], Subtype.ext ?_⟩
    change L (G (shift r), F r) = (e (b r)).val
    rw [B.chart_apply c hc (b r) hr₃, ← (tangentRealization S).coordinates ⟨c, hc⟩ _ hr₃,
      hr₂, hr₁]
    rfl
  have hAt : b t ∈ e.source ∧ h t = e (b t) := hchart.self_of_nhdsWithin ht
  let U := ((shift ⁻¹' W) ∩ V) ∩ h ⁻¹' e.target
  have hopen : IsOpen ((shift ⁻¹' W) ∩ V) := (hW.preimage hshift.continuous).inter hV
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr (fun r hr => by
    have hd := hH.contDiffAt (hopen.mem_nhds hr.1)
    exact inter_mem (hopen.mem_nhds hr.1)
      ((ContinuousAt.codRestrict (fun _ => mem_univ _) hd.continuousAt : ContinuousAt h r) (e.open_target.mem_nhds hr.2)))
  have htU : (t : ℝ) ∈ U :=
    ⟨⟨by simpa only [mem_preimage, hshift0] using h0, htV⟩,
      show h t ∈ e.target by rw [hAt.2]; exact e.map_source hAt.1⟩
  refine ⟨U, e.symm ∘ h, e, he, hU, htU, ?_, ?_⟩
  · filter_upwards [hchart] with r hr
    exact (congrArg e.symm hr.2).trans (e.left_inv hr.1)
  · intro r hr
    have hd := hH.contDiffAt (hopen.mem_nhds hr.1)
    refine ⟨e.map_target hr.2, (e.symm.continuousAt hr.2).comp
      ((ContinuousAt.codRestrict (fun _ => mem_univ _) hd.continuousAt : ContinuousAt h r)), ?_⟩
    apply hd.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hr] with y hy
    exact congrArg Subtype.val (e.right_inv hy.2)

private theorem rectangle_smooth_piece [ConnectedSpace M] (g : RiemannianMetric S)
    (hg : P202.CompletenessData.LengthMetricComplete g) (α : PiecewiseSmoothPath S 0 1)
    (v : TangentSpace S (α firstTime)) (d : Subdivision 0 1)
    (hα : ∀ i < d.count, SmoothOnInterval S (IccExtend α.ordered α.toFun)
      (d.point i) (d.point (i + 1)))
    (i : ℕ) (hi : i < d.count) :
    SmoothRectanglePiece (rectanglePhase g α v) (d.point i) (d.point (i + 1)) := by
  let K := Icc (d.point i) (d.point (i + 1))
  have hsub : K ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (SmoothManifolds.PathIntegration.Subdivision.point_mem d hi.le).1
      (SmoothManifolds.PathIntegration.Subdivision.point_mem d (by omega : i + 1 ≤ d.count)).2
  intro z hz
  obtain ⟨U, w, e, he, hU, hzU, heq, hreg⟩ :=
    initialPhase_extension g α v d hα i hi ⟨z.1, hsub hz.1⟩ hz.1
  have hev := eventually_nhdsWithin_iff.mp heq
  obtain ⟨W, hW, hWo, hzW⟩ := mem_nhds_iff.mp hev
  let F := riemannianGeodesicFamilyValue g
  let P : ℝ × ℝ → Phase S := fun q => F.curve (w q.1) q.2
  refine ⟨Prod.fst ⁻¹' (U ∩ W), P, (hU.inter hWo).preimage continuous_fst,
    ⟨hzU, hzW⟩, ?_, ?_⟩
  · intro q hq
    change F.curve (w q.1) q.2 = _
    rw [hW hq.1.2 hq.2.1]
    rfl
  · intro q hq
    obtain ⟨hwe, hwc, hwd⟩ := hreg q.1 hq.1
    have hdom : (q.2 - 0, w q.1) ∈ flowDomain F := by
      change q.2 - 0 ∈ (F.interval (w q.1)).carrier
      rw [complete_geodesicDomain g hg]
      trivial
    simpa only [P, sub_zero] using
      P202.Geometry.JacobiVariation.positionSmoothAt_flow_comp _ F
        (riemannianGeodesicFamily_spec g) w 0 q.1 q.2 hwc e he hwe hwd hdom

private theorem smooth_vertical [ConnectedSpace M] (g : RiemannianMetric S)
    (hg : P202.CompletenessData.LengthMetricComplete g) (w : Phase S)
    {a b : ℝ} (hab : a ≤ b) :
    SmoothOnInterval S (fun s => ((riemannianGeodesicFamilyValue g).curve w s).1) a b := by
  let F := riemannianGeodesicFamilyValue g
  let c : ℝ → M := fun s => (F.curve w s).1
  apply smoothOnInterval_of_local_extensions c hab
  intro t _
  have hdom : (t, w) ∈ flowDomain F := by
    change t ∈ (F.interval w).carrier
    rw [complete_geodesicDomain g hg]
    trivial
  have hsm := ((P202.Geometry.GeodesicIVP.domain_open_smooth S _
    F (riemannianGeodesicFamily_spec g)).2 (t, w) hdom).2
  let inc : ℝ → ℝ × Phase S := fun s => (s, w)
  have hi : Continuous inc := continuous_id.prodMk continuous_const
  refine ⟨c, EventuallyEq.rfl, hsm.1.comp (f := inc) hi.continuousAt, ?_⟩
  intro e he hce
  obtain ⟨d, hd, hwd⟩ := (phaseManifold S).smoothStructure.property.1.1 w
  obtain ⟨U, hU, htU, H, hH, heq⟩ := hsm.2 d hd e he hwd hce
  let j : ℝ → ℝ × Euclidean (n + n) := fun s => (s, (d w).val)
  have hj : ContDiff ℝ ∞ j := contDiff_id.prodMk contDiff_const
  have hev := heq.comp_tendsto (hi.continuousAt (x := t))
  obtain ⟨W, hW, hWo, htW⟩ := mem_nhds_iff.mp hev
  refine ⟨(j ⁻¹' U) ∩ W, (hU.preimage hj.continuous).inter hWo, ⟨htU, htW⟩, ?_⟩
  exact ((hH.comp hj.contDiffOn (fun _ hs => hs)).mono inter_subset_left).congr
    (fun s hs => (hW hs.2).symm)

/-- Restrict an ambient smooth curve on a compact interval to a one-piece path. -/
private def pathOfSmoothOnInterval (c : ℝ → M) {a b : ℝ} (hab : a < b)
    (hc : SmoothOnInterval S c a b) : PiecewiseSmoothPath S a b := by
  let d := SmoothManifolds.PeriodCriterion.singleSubdivision a b hab
  have hd : PiecewiseSmoothOn S c a b := by
    refine ⟨hab.le, hc.2.1, d, ?_⟩
    intro i hi
    have hi0 : i = 0 := by change i < 1 at hi; omega
    subst i
    simpa [d, SmoothManifolds.PeriodCriterion.singleSubdivision] using hc
  exact ⟨hab.le, fun t => c t, Geo0702.piecewiseSmoothOn_congr
    hd (fun _ ht => IccExtend_of_mem hab.le _ ht)⟩

private theorem castTangent_eq_fiberCast {p q : M} (h : p = q) (x : TangentSpace S p) :
    castTangent S h x = Specs.Geo0702.Core.TransportData.fiberCastValue h x := by
  cases h
  rfl

open P202.CurveData P202.ParallelData P202.Geometry.JacobiIVP P202.Geometry.ParallelTransport in
private theorem restriction_transport_of_parallel
    (C : Connection (tangentBundle S)) (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S)
    (hq : IsGeodesicOn S C I.carrier q)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ I.carrier)
    (β : PiecewiseSmoothPath S a b) (hβ : ∀ s : Icc a b, β s = (q s).1)
    (K : (s : ℝ) → TangentSpace S (q s).1)
    (hK : ∀ s ∈ I.carrier, HasCovariantDerivativeAt C (fun t => (q t).1) K s 0)
    (s t : Icc a b) :
    castTangent S (hβ t) (transportAtValue C β s t (castTangent S (hβ s).symm (K s))) =
      K t := by
  have hci := geodesic_coordinateC1 C I q hq
  have hco : ContinuousOn (fun r => (q r).1) I.carrier := fun r hr =>
    ((hq r hr).1.1.continuousAt (by simp)).continuousWithinAt
  let node : Fin 2 → ℝ := Fin.cases a (fun _ => b)
  let c : PiecewiseC1Curve S a b :=
    { ordered := hab.le
      toFun := fun r => (q r).1
      continuousOn := hco.mono hsub
      pieces := 1
      node := node
      monotone_node := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [node]
        exact hab.le
      first_node := rfl
      last_node := rfl
      regular := by
        intro i
        fin_cases i
        exact P202.Geometry.PiecewiseCurves.CoordinateC1On.mono hci hsub }
  obtain ⟨f, hfc, hfc1, hfs, hfd⟩ := parallel_exists_on_piece C hab.le
    (P202.Geometry.PiecewiseCurves.CoordinateC1On.mono hci hsub) (hco.mono hsub)
    s.property (K s)
  have hfp : ParallelField C c f := by
    refine ⟨hfc, ?_, ?_⟩
    · intro i
      fin_cases i
      exact hfc1
    · intro i hi r hr
      fin_cases i
      exact hfd hab r hr
  have hKt : f t = K t := compact_parallel_eq C hci hco hsub hsub hfc
    (fun r hr => (covariantDerivative_continuousAt C (hK r (hsub hr))).continuousWithinAt)
    (hfd hab) (fun r hr => covariantDerivative_mono (hK r (hsub hr)) (subset_univ _))
    s.property s.property t.property t.property hfs
  have htransport : transport C c s t (K s) = K t := by
    rw [← hfs, ← hKt]
    exact parallel_ext C c (selectedField_parallel C c s (f s)).1 hfp s
      (selectedField_initial C c s (f s)) t t.property
  let cβ := Specs.Geo0702.Core.TransportData.representative β
  have heq : EqOn c cβ (Icc a b) := fun r hr =>
    (hβ ⟨r, hr⟩).symm.trans
      (Specs.Geo0702.Core.TransportData.representative_apply β ⟨r, hr⟩).symm
  have htβ := transport_subdivision_independent C c cβ heq s t (K s)
  rw [htransport] at htβ
  simp only [castTangent_eq_fiberCast, transportAtValue]
  -- The two consecutive transports of fibers are the cast for their composite.
  have hcast {p q r : M} (h₁ : p = q) (h₂ : q = r) (x : TangentSpace S p) :
      Specs.Geo0702.Core.TransportData.fiberCastValue h₂
          (Specs.Geo0702.Core.TransportData.fiberCastValue h₁ x) =
        Specs.Geo0702.Core.TransportData.fiberCastValue (h₁.trans h₂) x := by
    cases h₁
    cases h₂
    rfl
  have hs := hcast (hβ s).symm
    (Specs.Geo0702.Core.TransportData.representative_apply β s).symm (K s)
  have ht := hcast (Specs.Geo0702.Core.TransportData.representative_apply β t) (hβ t)
    (transport C cβ s t (Specs.Geo0702.Core.TransportData.fiberCastValue (heq s.property) (K s)))
  have he : transport C cβ s t
      (Specs.Geo0702.Core.TransportData.fiberCastValue (heq s.property) (K s)) =
      Specs.Geo0702.Core.TransportData.fiberCastValue (heq t.property) (K t) := htβ
  calc
    _ = Specs.Geo0702.Core.TransportData.fiberCastValue (hβ t)
        (Specs.Geo0702.Core.TransportData.fiberCastValue (Specs.Geo0702.Core.TransportData.representative_apply β t)
          (transport C cβ s t (Specs.Geo0702.Core.TransportData.fiberCastValue (heq s.property) (K s)))) :=
      congrArg (fun x => Specs.Geo0702.Core.TransportData.fiberCastValue (hβ t)
        (Specs.Geo0702.Core.TransportData.fiberCastValue
          (Specs.Geo0702.Core.TransportData.representative_apply β t) (transport C cβ s t x))) hs
    _ = K t := ht.trans (by
      rw [he]
      exact hcast (heq t.property) _ (K t))

private theorem hasVelocity_on_smoothInterior {c : ℝ → M} {a b t : ℝ}
    (h : SmoothOnInterval S c a b) (ht : t ∈ Ioo a b) :
    HasVelocityWithinAt S c univ t (velocity S c .twoSided t) := by
  let K := tangentStructure S
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (c t)
  have hab := ht.1.trans ht.2
  have htc : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hnear := Icc_mem_nhds ht.1 ht.2
  have hcoord := (SmoothManifolds.PathIntegration.curve_coordinates_contDiffWithinAt
    S c hab h htc e he hp).contDiffAt hnear
  refine ⟨(h.2.1.continuousAt hnear).continuousWithinAt, e, he, hp, ?_⟩
  rw [hasDerivWithinAt_univ, hasDerivAt_pi]
  intro j
  have hj := SmoothManifolds.PathIntegration.velocity_coordinates_within
    S c hab h htc K.fiberCoordinates e he hp j
  rw [show sideAt a b t = .twoSided by simp [sideAt, ht.1.ne', ht.2.ne],
    derivWithin_of_mem_nhds hnear] at hj
  rw [hj]
  exact ((differentiableAt_apply j _).comp t
    (hcoord.differentiableAt (by simp))).hasDerivAt

private theorem castTangent_eq_cast {p q : M} (h : p = q) (x : TangentSpace S p) :
    castTangent S h x = cast (congrArg (TangentSpace S) h) x := by
  cases h
  rfl

private theorem hasVelocity_congr {c d : ℝ → M} {t : ℝ}
    (heq : c =ᶠ[𝓝 t] d) {v : TangentSpace S (c t)}
    (hv : HasVelocityWithinAt S c univ t v) :
    HasVelocityWithinAt S d univ t (castTangent S heq.eq_of_nhds v) := by
  rw [castTangent_eq_cast]
  exact P202.Geometry.CurveCovariantDerivative.ordinary_velocity_iff.mpr
    (P202.Geometry.PiecewiseCurves.HasVelocityAt.congr
      (P202.Geometry.CurveCovariantDerivative.ordinary_velocity_iff.mp hv) heq)

private theorem smooth_horizontal {Q : ℝ × ℝ → Phase S} {a b : ℝ} (hab : a ≤ b)
    (h : SmoothRectanglePiece Q a b) (s : ℝ) :
    SmoothOnInterval S (fun r => (Q (r, s)).1) a b := by
  apply smoothOnInterval_of_local_extensions _ hab
  intro t ht
  obtain ⟨U, P, hU, htU, heq, hP⟩ := h (t, s) ⟨ht, mem_univ _⟩
  let inc : ℝ → ℝ × ℝ := fun r => (r, s)
  let d : ℝ → M := fun r => (P (inc r)).1
  have hi : ContDiff ℝ ∞ inc := contDiff_id.prodMk contDiff_const
  have hd (r : ℝ) (hr : inc r ∈ U) : ContinuousAt d r :=
    (hP (inc r) hr).1.comp (f := inc) hi.continuous.continuousAt
  refine ⟨d, ?_, hd t htU, ?_⟩
  · filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (hi.continuous.continuousAt (x := t) (hU.mem_nhds htU))]
      with r hrc hrU
    exact congrArg Sigma.fst (heq (show inc r ∈ _ from ⟨hrU, hrc, mem_univ s⟩))
  · intro e he hpe
    let W := (inc ⁻¹' U) ∩ (d ⁻¹' e.source)
    have hW : IsOpen W := isOpen_iff_mem_nhds.mpr fun r hr =>
      inter_mem (hi.continuous.continuousAt (x := r) (hU.mem_nhds hr.1))
        (hd r hr.1 (e.open_source.mem_nhds hr.2))
    refine ⟨W, hW, ⟨htU, hpe⟩, ?_⟩
    intro r hr
    exact (((hP (inc r) hr.1).2 e he hr.2).comp r hi.contDiffAt).contDiffWithinAt

private theorem castTangent_mem (E : SmoothSubbundle (tangentBundle S) k)
    {p q : M} (h : p = q) (x : TangentSpace S p) :
    castTangent S h x ∈ E.fiber q ↔ x ∈ E.fiber p := by
  cases h
  rfl

private theorem parallel_vertical_mem [ConnectedSpace M] (g : RiemannianMetric S)
    (hg : P202.CompletenessData.LengthMetricComplete g)
    (E : SmoothSubbundle (tangentBundle S) k)
    (hE : IsParallelSubbundle (leviCivitaConnectionValue g) E)
    (w : Phase S) (K : (s : ℝ) → TangentSpace S ((riemannianGeodesicFamilyValue g).curve w s).1)
    (hK : ∀ s, HasCovariantDerivativeAt (leviCivitaConnectionValue g)
      (fun t => ((riemannianGeodesicFamilyValue g).curve w t).1) K s 0)
    (hK0 : K 0 ∈ E.fiber ((riemannianGeodesicFamilyValue g).curve w 0).1) (s : ℝ) :
    K s ∈ E.fiber ((riemannianGeodesicFamilyValue g).curve w s).1 := by
  let q := (riemannianGeodesicFamilyValue g).curve w
  let a := min 0 s - 1
  let b := max 0 s + 1
  have ha0 : a < 0 := by dsimp [a]; linarith [min_le_left (0 : ℝ) s]
  have hb0 : 0 < b := by dsimp [b]; linarith [le_max_left (0 : ℝ) s]
  have hab := ha0.trans hb0
  let β := pathOfSmoothOnInterval (fun r => (q r).1) hab (smooth_vertical g hg w hab.le)
  let z : Icc a b := ⟨0, ha0.le, hb0.le⟩
  let y : Icc a b := ⟨s, by dsimp [a]; linarith [min_le_right (0 : ℝ) s],
    by dsimp [b]; linarith [le_max_right (0 : ℝ) s]⟩
  have hβ (r : Icc a b) : β r = (q r).1 := rfl
  let I := D13Unified.OpenTimeInterval.whole
  have hq := (riemannianGeodesicFamily_spec g w).2.2.1
  rw [complete_geodesicDomain g hg w] at hq
  have heq := restriction_transport_of_parallel (leviCivitaConnectionValue g) I q hq hab
    (subset_univ _) β hβ K (fun r _ => hK r) z y
  have hmem := preserves_subbundle g E hE β z y _ ((castTangent_mem E (hβ z).symm _).mpr hK0)
  have hmem' := (castTangent_mem E (hβ y) _).mpr hmem
  exact heq ▸ hmem'

open private coordinateC1 from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.TransportData

open P202.CurveData P202.ParallelData P202.Geometry.JacobiIVP P202.Geometry.ParallelTransport in
private theorem horizontal_initial_jet (g : RiemannianMetric S)
    (α : PiecewiseSmoothPath S 0 1) (v : TangentSpace S (α firstTime))
    (d : Subdivision 0 1)
    (hα : ∀ i < d.count, SmoothOnInterval S (IccExtend α.ordered α.toFun)
      (d.point i) (d.point (i + 1)))
    (i : ℕ) (hi : i < d.count) (t : ℝ)
    (ht : t ∈ Ioo (d.point i) (d.point (i + 1))) :
    HasCovariantDerivativeAt (leviCivitaConnectionValue g)
      (fun r => (rectanglePhase g α v (r, 0)).1)
      (fun r => (rectanglePhase g α v (r, 0)).2) t 0 := by
  let C := leviCivitaConnectionValue g
  let cβ := Specs.Geo0702.Core.TransportData.representative α
  let c : PiecewiseC1Curve S 0 1 :=
    { ordered := α.ordered
      toFun := IccExtend α.ordered α.toFun
      continuousOn := α.piecewiseSmooth.2.1
      pieces := d.count
      node := fun j => d.point j.val
      monotone_node := fun j k hjk => SmoothManifolds.PathIntegration.Subdivision.point_le_point d
        (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ k.isLt) hjk
      first_node := d.first
      last_node := d.last
      regular := fun j => coordinateC1 (hα j.val j.isLt)
        (SmoothManifolds.PathIntegration.Subdivision.start_lt_end d j.isLt) }
  have hcβ : EqOn c cβ (Icc (0 : ℝ) 1) := fun _ _ => rfl
  have hc (s : UnitTime) : c s = α s := Specs.Geo0702.Core.TransportData.representative_apply α s
  let v' : TangentSpace S (c firstTime) := castTangent S (hc firstTime).symm v
  let K := selectedField C c firstTime v'
  have hK : ParallelField C c K := (selectedField_parallel C c firstTime v').1
  have hval (s : UnitTime) :
      transportAtValue C α firstTime s v = castTangent S (hc s) (K s) := by
    have hs := transport_subdivision_independent C c cβ hcβ firstTime s v'
    simp only [transportAtValue, castTangent_eq_fiberCast]
    change transport C cβ firstTime s v' = transport C c firstTime s v' at hs
    have hv' : v' = Specs.Geo0702.Core.TransportData.fiberCastValue (hc firstTime).symm v :=
      castTangent_eq_fiberCast _ _
    exact congrArg (Specs.Geo0702.Core.TransportData.fiberCastValue (hc s))
      ((congrArg (transport C cβ firstTime s) hv'.symm).trans hs)
  let f := fun r : ℝ => (rectanglePhase g α v (r, 0)).1
  let J : (r : ℝ) → TangentSpace S (f r) := fun r => (rectanglePhase g α v (r, 0)).2
  have hrect (r : UnitTime) :
      rectanglePhase g α v (r, 0) = initialPhase g α v r :=
    rectangle_initial g α v r
  let A := Icc (d.point i) (d.point (i + 1))
  have hsub : A ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (SmoothManifolds.PathIntegration.Subdivision.point_mem d hi.le).1
      (SmoothManifolds.PathIntegration.Subdivision.point_mem d (by omega : i + 1 ≤ d.count)).2
  have heq : EqOn c f A := by
    intro r hr
    exact (hc ⟨r, hsub hr⟩).trans (congrArg Sigma.fst (hrect ⟨r, hsub hr⟩)).symm
  have heqJ : ∀ r ∈ A, HEq (K r) (J r) := by
    intro r hr
    have h := hval ⟨r, hsub hr⟩
    have h' : HEq (K r) (initialPhase g α v ⟨r, hsub hr⟩).2 :=
      (by rw [castTangent_eq_cast]; exact (cast_heq _ _).symm :
        HEq (K r) (castTangent S (hc ⟨r, hsub hr⟩) (K r))).trans (heq_of_eq h.symm)
    exact h'.trans (Sigma.mk.inj_iff.mp (hrect ⟨r, hsub hr⟩)).2.symm
  have ht' := Ioo_subset_Icc_self ht
  have hKd : HasCovariantDerivativeWithinAt C c K A t 0 :=
    hK.2.2 ⟨i, hi⟩ (SmoothManifolds.PathIntegration.Subdivision.start_lt_end d hi) t ht'
  exact covariantDerivativeAt_of_mem_nhds C (Icc_mem_nhds ht.1 ht.2)
    (P202.Geometry.GeodesicCriticalityCorners.parallelWithinAt_congr_eqOn C ht' heq heqJ hKd)

private theorem rectangle_smooth_at_interior {Q : ℝ × ℝ → Phase S} {a b t s : ℝ}
    (h : SmoothRectanglePiece Q a b) (ht : t ∈ Ioo a b) :
    P202.JacobiVariationData.PositionSmoothAt Q (t, s) := by
  obtain ⟨U, P, hU, hz, heq, hp⟩ := h (t, s) ⟨Ioo_subset_Icc_self ht, mem_univ _⟩
  apply P202.Geometry.JacobiVariation.positionSmoothAt_congr _ (hp _ hz)
  filter_upwards [hU.mem_nhds hz, continuous_fst.continuousAt (x := (t, s))
    (Ioo_mem_nhds ht.1 ht.2)] with r hr hr'
  exact (heq (show r ∈ _ from ⟨hr, Ioo_subset_Icc_self hr', mem_univ _⟩)).symm

private theorem rectangle_variation [ConnectedSpace M] (g : RiemannianMetric S)
    (hg : P202.CompletenessData.LengthMetricComplete g)
    (α : PiecewiseSmoothPath S 0 1) (v : TangentSpace S (α firstTime))
    {a b t : ℝ} (hs : SmoothRectanglePiece (rectanglePhase g α v) a b)
    (ht : t ∈ Ioo a b) :
    ∃ V : GeodesicVariation (leviCivitaConnectionValue g)
        (fun s => rectanglePhase g α v (t, s)) univ,
      V.phase = fun z => rectanglePhase g α v (t + z.1, z.2) := by
  let Q := rectanglePhase g α v
  let w := min (t - a) (b - t)
  have hw : 0 < w := lt_min (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)
  let shift : ℝ × ℝ → ℝ × ℝ := fun z => (t + z.1, z.2)
  have hshift : ContDiff ℝ ∞ shift := (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  refine ⟨⟨w, hw, Q ∘ shift, fun s => by simp [shift, Q], ?_, ?_⟩, rfl⟩
  · intro r hr s _
    have hx : t + r ∈ Ioo a b := by
      exact ⟨by linarith [hr.1, min_le_left (t - a) (b - t)],
        by linarith [hr.2, min_le_right (t - a) (b - t)]⟩
    obtain ⟨hc, hd⟩ := rectangle_smooth_at_interior (s := s) hs hx
    have hc' : ContinuousAt (fun z => (Q z).1) (shift (r, s)) := hc
    refine ⟨hc'.comp (f := shift) hshift.continuous.continuousAt, ?_⟩
    intro e he hp
    have hd' : ContDiffAt ℝ ∞ (fun z => (e (Q z).1).val) (shift (r, s)) := hd e he hp
    exact hd'.comp (r, s) hshift.contDiffAt
  · intro r _
    exact rectangle_geodesic g hg α v (t + r)

private theorem variation_velocities {Q : ℝ × ℝ → Phase S} {t : ℝ}
    {C : Connection (tangentBundle S)}
    {V : GeodesicVariation C (fun s => Q (t, s)) univ}
    (hV : V.phase = fun z => Q (t + z.1, z.2))
    {J : (s : ℝ) → TangentSpace S (Q (t, s)).1}
    (hJ : IsVariationField V J) (s : ℝ) :
    HasVelocityWithinAt S (fun r => (Q (r, s)).1) univ t (J s) := by
  let c := fun r => (V.phase (r, s)).1
  let d := fun r => (Q (r, s)).1
  let φ := fun r : ℝ => r - t
  have hφ : φ t = 0 := sub_self t
  have hcd : c ∘ φ = d := by
    funext r
    simp [c, φ, d, hV]
  have hvel := hJ s (mem_univ s)
  suffices h : ∃ (x : TangentSpace S ((c ∘ φ) t)),
      HasVelocityWithinAt S (c ∘ φ) univ t x ∧ HEq x (J s) by
    rw [hcd] at h
    obtain ⟨x, hx, hxy⟩ := h
    cases eq_of_heq hxy
    exact hx
  let x := Eq.mp (congrArg (fun z : Phase S => TangentSpace S z.1) (V.central s)).symm (J s)
  let xt : TangentSpace S (c (φ t)) := castTangent S (congrArg c hφ).symm x
  have hxt : HasVelocityWithinAt S c univ (φ t) xt := by
    exact Eq.recOn (motive := fun r e => HasVelocityWithinAt S c univ r
      (castTangent S (congrArg c e) x)) hφ.symm hvel
  have hp : HasDerivAt φ 1 t := (hasDerivAt_id t).sub_const t
  have hv := P202.Geometry.CurveCovariantDerivative.velocity_reparam hxt hp.hasDerivWithinAt
    (mapsTo_univ φ univ)
  refine ⟨xt, ?_, ?_⟩
  · simpa only [one_smul] using hv
  · change HEq (castTangent S (congrArg c hφ).symm x) (J s)
    rw [castTangent_eq_cast]
    exact (cast_heq _ _).trans (cast_heq _ _)

private theorem rectangle_initial_base (g : RiemannianMetric S) (α : PiecewiseSmoothPath S 0 1)
    (v : TangentSpace S (α firstTime)) (t : ℝ) :
    (rectanglePhase g α v (t, 0)).1 = IccExtend α.ordered α.toFun t := by
  exact congrArg Sigma.fst ((riemannianGeodesicFamily_spec g
    (initialPhase g α v (projIcc 0 1 (by norm_num) t))).2.1)

private theorem rectangle_variation_jet {Q : ℝ × ℝ → Phase S} {t : ℝ}
    {C : Connection (tangentBundle S)}
    {V : GeodesicVariation C (fun s => Q (t, s)) univ}
    (hV : V.phase = fun z => Q (t + z.1, z.2))
    (h : HasCovariantDerivativeAt C (fun r => (Q (r, 0)).1) (fun r => (Q (r, 0)).2) t 0) :
    HasInitialVelocityJet V 0 0 := by
  let φ := fun r : ℝ => t + r
  have hφ : φ 0 = t := add_zero _
  have h0 : HasCovariantDerivativeAt C (fun r => (Q (r, 0)).1) (fun r => (Q (r, 0)).2) (φ 0) 0 :=
    hφ.symm ▸ h
  have hD := P202.Geometry.CurveCovariantDerivative.ordinary_reparam C h0
    ((hasDerivAt_id (0 : ℝ)).const_add t : HasDerivAt φ 1 0)
  have hz : (1 : ℝ) • (0 : TangentSpace S (Q (φ 0, 0)).1) = 0 := smul_zero _
  have hd := Eq.mp (congrArg (fun D : TangentSpace S (Q (φ 0, 0)).1 =>
    HasCovariantDerivativeAt C ((fun r => (Q (r, 0)).1) ∘ φ)
      (fun r => (Q (φ r, 0)).2) 0 D) hz) hD
  let eqPhase (r : ℝ) : Q (φ r, 0) = V.phase (r, 0) := (congrFun hV (r, 0)).symm
  have hactual := P202.Geometry.GeodesicCriticalityCorners.parallelWithinAt_congr_eqOn C
    (mem_univ (0 : ℝ)) (fun r _ => congrArg Sigma.fst (eqPhase r))
    (fun r _ => (Sigma.mk.inj_iff.mp (eqPhase r)).2) hd
  have hz' : Eq.mp (congrArg (fun z : Phase S => TangentSpace S z.1) (V.central (0 : ℝ))).symm
      (0 : TangentSpace S (Q (t, 0)).1) = 0 := by
    have eqZero (p q : Phase S) (h : p = q) :
        Eq.mp (congrArg (fun z : Phase S => TangentSpace S z.1) h) (0 : TangentSpace S p.1) =
          (0 : TangentSpace S q.1) := by cases h; rfl
    exact eqZero _ _ (V.central 0).symm
  unfold HasInitialVelocityJet
  rw [hz']
  exact hactual

private theorem rectangle_horizontal_derivative [ConnectedSpace M] (g : RiemannianMetric S)
    (hg : P202.CompletenessData.LengthMetricComplete g)
    (E₁ : SmoothSubbundle (tangentBundle S) k) (E₂ : SmoothSubbundle (tangentBundle S) l)
    (hsplit : IsOrthogonalSplitting g E₁ E₂)
    (h₁ : IsParallelSubbundle (leviCivitaConnectionValue g) E₁)
    (h₂ : IsParallelSubbundle (leviCivitaConnectionValue g) E₂)
    (α : PiecewiseSmoothPath S 0 1)
    (v : TangentSpace S (α firstTime)) (hv : v ∈ E₂.fiber (α firstTime))
    (d : Subdivision 0 1)
    (hα : ∀ i < d.count, SmoothOnInterval S (IccExtend α.ordered α.toFun)
      (d.point i) (d.point (i + 1)))
    (i : ℕ) (hi : i < d.count) (t : ℝ) (ht : t ∈ Ioo (d.point i) (d.point (i + 1)))
    (htan : velocity S (IccExtend α.ordered α.toFun) .twoSided t ∈
      E₁.fiber (IccExtend α.ordered α.toFun t)) :
    let C := leviCivitaConnectionValue g
    let Q := rectanglePhase g α v
    let f := IccExtend α.ordered α.toFun
    ∃ (β : PiecewiseSmoothPath S 0 1) (hβ : ∀ s : UnitTime, β s = (Q (t, s)).1)
      (h₀ : f t = β firstTime),
    ∃ J : (s : ℝ) → TangentSpace S (Q (t, s)).1,
      (∀ s : ℝ, HasVelocityWithinAt S (fun r => (Q (r, s)).1) univ t (J s)) ∧
      HasCovariantDerivativeAt C (fun s => (Q (t, s)).1) J 0 0 ∧
      ∀ s : UnitTime,
        J s = castTangent S (hβ s)
          (transportAtValue C β firstTime s (castTangent S h₀ (velocity S f .twoSided t))) ∧
        J s ∈ E₁.fiber (Q (t, s)).1 := by
  let C := leviCivitaConnectionValue g
  let Q := rectanglePhase g α v
  let f := IccExtend α.ordered α.toFun
  let F := riemannianGeodesicFamilyValue g
  let τ := projIcc 0 1 (by norm_num) t
  let w := initialPhase g α v τ
  let q := F.curve w
  let I := D13Unified.OpenTimeInterval.whole
  have hq : IsGeodesicOn S C I.carrier q := rectangle_geodesic g hg α v t
  let β := pathOfSmoothOnInterval (fun s => (q s).1) zero_lt_one
    (smooth_vertical g hg w zero_le_one)
  have hβ (s : UnitTime) : β s = (Q (t, s)).1 := rfl
  have h₀ : f t = β firstTime := (rectangle_initial_base g α v t).symm
  let u := castTangent S h₀ (velocity S f .twoSided t)
  obtain ⟨V, hV⟩ := rectangle_variation g hg α v (rectangle_smooth_piece g hg α v d hα i hi) ht
  obtain ⟨J, hJ⟩ := P202.Geometry.JacobiVariation.variation_field_exists C V
  have hJv := variation_velocities hV hJ
  have hJet := rectangle_variation_jet hV (horizontal_initial_jet g α v d hα i hi t ht)
  have hJd := P202.Geometry.JacobiVariation.variation_initial_derivative g C
    (leviCivitaConnection_spec g) isOpen_univ V J hJ 0 (mem_univ _) 0 hJet
  have hJu : J 0 = u := by
    have hf := hasVelocity_on_smoothInterior (hα i hi) ht
    have heq : f =ᶠ[𝓝 t] fun r => (Q (r, 0)).1 :=
      Eventually.of_forall fun r => (rectangle_initial_base g α v r).symm
    exact P202.Geometry.CurveCovariantDerivative.velocity_unique (mem_univ t)
      uniqueDiffWithinAt_univ (hJv 0) (hasVelocity_congr heq hf)
  obtain ⟨K, hKi, hKd, _⟩ := P202.Geometry.JacobiIVP.global_parallel_ivp C I q hq 0
    (mem_univ _) u
  have hvel₀ : (q 0).2 ∈ E₂.fiber (q 0).1 := by
    have hq0 : q 0 = w := (riemannianGeodesicFamily_spec g w).2.1
    rw [hq0]
    exact initialPhase_mem g E₂ h₂ α v hv τ
  have hq₂ (r : ℝ) : (q r).2 ∈ E₂.fiber (q r).1 :=
    parallel_vertical_mem g hg E₂ h₂ w (fun s => (q s).2) (fun s => (hq s (mem_univ _)).2) hvel₀ r
  have hK₀ : K 0 ∈ E₁.fiber (q 0).1 := hKi.symm ▸ (castTangent_mem E₁ h₀ _).mpr htan
  have hK₁ (r : ℝ) : K r ∈ E₁.fiber (q r).1 :=
    parallel_vertical_mem g hg E₁ h₁ w K (fun s => hKd s (mem_univ _)) hK₀ r
  obtain ⟨R, hR, _⟩ := P202.Geometry.CurvatureAlgebra.tensor_exists_unique C
  have hJK := variation_eq_parallel_of_splitting g E₁ E₂ hsplit h₁ h₂ R hR I q hq
    (mem_univ _) V J K hJ hJet (hKi.trans hJu.symm) hKd (fun r _ => hK₁ r) (fun r _ => hq₂ r)
  refine ⟨β, hβ, h₀, J, hJv, hJd, fun s => ?_⟩
  refine ⟨?_, (hJK s (mem_univ _)).symm ▸ hK₁ s⟩
  have hs := restriction_transport_of_parallel C I q hq zero_lt_one (subset_univ _)
    β hβ K hKd firstTime s
  change castTangent S (hβ s) (transportAtValue C β firstTime s
    (castTangent S (hβ firstTime).symm (K 0))) = K s at hs
  rw [hKi] at hs
  exact (hJK s (mem_univ _)).trans hs.symm

/-- A geodesic in the second direction can be moved along a first-leaf path
by transporting its initial velocity. The resulting first-direction velocities
are parallel on the vertical geodesics. -/
theorem mixed_rectangle : MixedRectangleStatement.{u} := by
  intro n k l M _ _ S g hg E₁ E₂ hs h₁ h₂ α _ v hv C F Q f
  refine ⟨fun t s => rectangle_exponential g hg α v t s, ?_, ?_⟩
  · have hself : (initialPhase g α v firstTime).2 = v :=
      parallelTransportAt_self C α firstTime v
    have heq : (1 : ℝ) • (initialPhase g α v firstTime).2 = v := (one_smul _ _).trans hself
    have hstart := rectangle_exponential g hg α v firstTime 1
    simp only [heq] at hstart
    exact hstart
  intro d hα htan
  have hsm := rectangle_smooth_piece g hg α v d hα
  have hder (i : ℕ) (hi : i < d.count) (t : ℝ) (ht : t ∈ Ioo (d.point i) (d.point (i + 1))) :=
    rectangle_horizontal_derivative g hg E₁ E₂ hs h₁ h₂ α v hv d hα i hi t ht (htan i hi t ht)
  refine ⟨hsm, hder, ?_⟩
  let c := fun t : ℝ => (Q (t, 1)).1
  have hc (i : ℕ) (hi : i < d.count) : SmoothOnInterval S c (d.point i) (d.point (i + 1)) :=
    smooth_horizontal (SmoothManifolds.PathIntegration.Subdivision.start_lt_end d hi).le (hsm i hi) 1
  have hcp := SmoothManifolds.PathIntegration.piecewiseSmoothOn_of_smoothPieces S c d hc
  let γ : PiecewiseSmoothPath S 0 1 :=
    ⟨zero_le_one, fun t => c t, Geo0702.piecewiseSmoothOn_congr hcp
      (fun _ hr => IccExtend_of_mem zero_le_one _ hr)⟩
  let c' := IccExtend γ.ordered γ.toFun
  have heq : EqOn c' c (Icc (0 : ℝ) 1) :=
    fun r hr => IccExtend_of_mem zero_le_one _ hr
  have hsub (i : ℕ) (hi : i < d.count) :
      Icc (d.point i) (d.point (i + 1)) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (SmoothManifolds.PathIntegration.Subdivision.point_mem d hi.le).1
      (SmoothManifolds.PathIntegration.Subdivision.point_mem d (by omega : i + 1 ≤ d.count)).2
  have hc' (i : ℕ) (hi : i < d.count) :
      SmoothOnInterval S c' (d.point i) (d.point (i + 1)) :=
    SmoothManifolds.PathIntegration.smoothOnInterval_congr S c c' (hc i hi)
      (heq.mono (hsub i hi))
  have htanγ : IsTangentPath (tangentDistribution E₁) γ := by
    refine ⟨d, hc', ?_⟩
    intro i hi t ht
    obtain ⟨β, hβ, h₀, J, hJ, _, hmem⟩ := hder i hi t ht
    have hlocal : c' =ᶠ[𝓝 t] c := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
      exact heq (hsub i hi hr)
    have hv' := hasVelocity_congr hlocal (hasVelocity_on_smoothInterior (hc' i hi) ht)
    have hvel := P202.Geometry.CurveCovariantDerivative.velocity_unique
      (mem_univ t) uniqueDiffWithinAt_univ hv' (hJ 1)
    exact (castTangent_mem E₁ hlocal.eq_of_nhds _).mp (hvel.symm ▸ (hmem lastTime).2)
  refine ⟨γ, fun _ => rfl, htanγ, endpoint_path_lift E₁ γ htanγ, ?_⟩
  have hinv := SplittingLeaves.parallel_involutive C E₁ (leviCivitaConnection_spec g).1 h₁
  obtain ⟨_, A, hA, _, _, _, hleaf⟩ :=
    SplittingLeaves.riemannian_leaves.{u,u} (tangentDistribution E₁) g hinv
  refine ⟨A, hA, ?_⟩
  obtain ⟨T, _, hT, _, _, _⟩ := hleaf (Q (0, 1)).1
  exact ⟨T, hT, endpoint_path_lift E₁ γ htanγ A hA T hT⟩

end Geo0702.Holonomy.MixedRectangle
