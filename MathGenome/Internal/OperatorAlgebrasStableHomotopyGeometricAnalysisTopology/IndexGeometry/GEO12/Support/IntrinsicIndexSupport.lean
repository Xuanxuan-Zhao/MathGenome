import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.HadamardLocal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.IntrinsicIndexSupport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Geodesics
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.MyersDiameterCompact

noncomputable section
open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData SmoothManifolds.TangentData
open P202.ConnectionData P202.LeviCivitaData P202.GeodesicData P202.ExponentialData
open P202.CompletenessData P202.CompleteExponentialData P202.CurvatureData P202.RicciData
open P202.MetricData P202.FirstVariationData P202.SecondVariationData
open P202.Geometry
open Set Filter MeasureTheory
open scoped Topology
namespace IndexGeometry.GEO12.Support
namespace IntrinsicIndex
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {X : Type} [TopologicalSpace X] {S : SmoothManifold n .euclidean X}
  (m : P202.MetricData.RiemannianMetric S) (C : Connection (tangentBundle S))
  (T : CurvatureTensor S) (F : CurveFamily (Phase S))

theorem unitSegment [ConnectedSpace X] (hc : LengthMetricComplete m)
    (hC : IsLeviCivita m C) (hF : P202.GeodesicData.IsMaximalFamily S C F)
    (x y : X) {l : ℝ} (hl : 0 < l) (hd : lengthDistance m x y = l) :
    ∃ (J : D13Unified.OpenTimeInterval) (u : ℝ → Phase S),
      IsGeodesicOn S C J.carrier u ∧ Icc 0 l ⊆ J.carrier ∧
      (u 0).1 = x ∧ (u l).1 = y ∧
      ∀ s ∈ J.carrier, tangentNorm m (u s).1 (u s).2 = 1 := by
  have H := HopfRinow.hopf_rinow S m C hC
  obtain ⟨v,_,_,_,he,_,_,_,hv,hd',_⟩ := H.2.2.1 hc F hF x y
  have hdom : (⟨x,v⟩ : Phase S) ∈ exponentialDomain F := by
    change (1 : ℝ) ∈ (F.interval ⟨x,v⟩).carrier
    rw [H.1.mp hc _ _ _ (hF ⟨x,v⟩)]
    trivial
  obtain ⟨J,u,_,hu,hs,hx,hy,hunit,_⟩ :=
    CompleteExponentialMinimizers.shifted_unit_segment m C hC F hF x v l 0 hl
      (hv.symm.trans (hd'.trans hd)) hdom
  rw [zero_add] at hs hy
  exact ⟨J,u,hu,hs,congrArg (fun z : Phase S => z.1) hx,hy.trans he,hunit⟩

open P202.ParallelData P202.CurveConnectionData P202.CurveData P202.CriticalityData
open scoped ContDiff

variable {J : D13Unified.OpenTimeInterval} {u : ℝ → Phase S} {l : ℝ}

structure ParallelBasis (u : ℝ → Phase S) (l : ℝ) where
  field : Fin n → (t : ℝ) → TangentSpace S (u t).1
  parallel : ∀ i t, t ∈ Icc 0 l →
    HasCovariantDerivativeWithinAt C (fun r => (u r).1) (field i) (Icc 0 l) t 0
  basis : ∀ t ∈ Icc 0 l, ∃ B : Module.Basis (Fin n) ℝ (TangentSpace S (u t).1),
    IsOrthonormalBasis m (u t).1 B ∧ ∀ i, B i = field i t

/-- Transport from the terminal fiber. We construct it on a larger segment so the
energy integrands are smooth on an open neighborhood of the integration interval. -/
structure BackTransport (u : ℝ → Phase S) (l : ℝ) where
  P : ∀ t, TangentSpace S (u l).1 →ₗ[ℝ] TangentSpace S (u t).1
  refl : ∀ v, P l v = v
  parallel : ∀ v t, t ∈ Icc 0 l →
    HasCovariantDerivativeWithinAt C (fun r => (u r).1) (fun r => P r v) (Icc 0 l) t 0
  basis : ∀ E : Module.Basis (Fin n) ℝ (TangentSpace S (u l).1), IsOrthonormalBasis m (u l).1 E →
    ∀ t ∈ Icc 0 l, ∃ B : Module.Basis (Fin n) ℝ (TangentSpace S (u t).1),
      IsOrthonormalBasis m (u t).1 B ∧ ∀ i, B i = P t (E i)

  wider : ∃ r s : ℝ, r < 0 ∧ l < s ∧ ∀ v,
    SmoothFieldAlongOn S (fun t => (u t).1) (fun t => P t v) (Icc r s)

theorem backTransport_exists (hC : IsLeviCivita m C) (hu : IsGeodesicOn S C J.carrier u)
    (hl : 0 < l) (hs : Icc 0 l ⊆ J.carrier) :
    Nonempty (BackTransport m C u l) := by
  classical
  obtain ⟨r,hr,hr0⟩ : ∃ r ∈ J.carrier, r < 0 := by
    apply Filter.Eventually.exists (f := 𝓝[<] (0:ℝ))
    exact Filter.Eventually.and (nhdsWithin_le_nhds (J.isOpen.mem_nhds (hs (left_mem_Icc.mpr hl.le)))) self_mem_nhdsWithin
  obtain ⟨s,hs',hls⟩ : ∃ s ∈ J.carrier, l < s := by
    apply Filter.Eventually.exists (f := 𝓝[>] l)
    exact Filter.Eventually.and (nhdsWithin_le_nhds (J.isOpen.mem_nhds (hs (right_mem_Icc.mpr hl.le)))) self_mem_nhdsWithin
  have hrs : r < s := hr0.trans (hl.trans hls)
  have hsub : Icc 0 l ⊆ Icc r s := Icc_subset_Icc hr0.le hls.le
  have hj : Icc r s ⊆ J.carrier := J.ordConnected.out hr hs'
  have hg := MyersDiameterCompact.affineSegment_of_geodesic C J u hu hrs hj
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  let c := FirstVariation.variationSlice hg.1 h0 hrs.le
  let p : Icc r s := ⟨l, (hr0.trans hl).le, hls.le⟩
  let e (t : Icc r s) : TangentSpace S (u l).1 ≃ₗ[ℝ] TangentSpace S (u t).1 :=
    Classical.choose (ParallelTransport.transport_equiv C c p t)
  let P (t : ℝ) : TangentSpace S (u l).1 →ₗ[ℝ] TangentSpace S (u t).1 :=
    if h : t ∈ Icc r s then (e ⟨t,h⟩).toLinearMap else 0
  have eq (v : TangentSpace S (u l).1) (t : ℝ) (ht : t ∈ Icc r s) :
      P t v = selectedField C c p v t := by
    dsimp only [P]
    rw [dite_eq_left ht]
    exact (Classical.choose_spec (ParallelTransport.transport_equiv C c p ⟨t,ht⟩)).1 v
  have par (v : TangentSpace S (u l).1) (t : ℝ) (ht : t ∈ Icc r s) :
      HasCovariantDerivativeWithinAt C (fun r => (u r).1) (fun r => P r v) (Icc r s) t 0 := by
    have hd := (ParallelTransport.selectedField_parallel C c p v).1.2.2
      ⟨0, by change 0 < 1; norm_num⟩
    dsimp only [c, FirstVariation.variationSlice] at hd
    exact SecondVariation.hasCovariantDerivativeWithinAt_congr_field C ht (hd hrs t ht) (eq v)
  refine ⟨⟨P, ?_, ?_, ?_, ?_⟩⟩
  · intro v
    exact (eq v l p.property).trans (ParallelTransport.selectedField_parallel C c p v).2
  · intro v t ht
    obtain ⟨w,⟨hc,e,he,hp,hv⟩,U,ho,f,hf,y,hw,eq'⟩ := par v t (hsub ht)
    exact ⟨w,⟨hc.mono hsub,e,he,hp,hv.mono hsub⟩,U,ho,f,hf,y,hw.mono hsub,eq'⟩
  · intro E he t ht'
    have ht := hsub ht'
    have hv (i : Fin n) : E.map (e ⟨t,ht⟩) i = P t (E i) := by
      dsimp only [P]
      rw [dite_eq_left ht]
      rfl
    refine ⟨E.map (e ⟨t,ht⟩), ?_, hv⟩
    intro i j
    rw [hv, hv, eq _ _ ht, eq _ _ ht]
    exact (ParallelTransport.transport_isometry C m hC.2 c p ⟨t,ht⟩ (E i) (E j)).trans (he i j)

  · exact ⟨r,s,hr0,hls,fun v => MyersRegularity.parallel_field_smooth C hrs
      (GeodesicCriticalityCorners.geodesic_position_smoothCurveOn C J u hu hj) (par v)⟩

def BackTransport.frame (A : BackTransport m C u l)
    (E : Module.Basis (Fin n) ℝ (TangentSpace S (u l).1)) (he : IsOrthonormalBasis m (u l).1 E) :
    ParallelBasis m C u l :=
  ⟨fun i t => A.P t (E i), fun i => A.parallel (E i), A.basis E he⟩

variable {b d : ℝ}

theorem ParallelBasis.restrict (B : ParallelBasis m C u l) (sub : Icc b d ⊆ Icc 0 l)
    (i : Fin n) (t : ℝ) (ht : t ∈ Icc b d) :
    HasCovariantDerivativeWithinAt C (fun r => (u r).1) (B.field i) (Icc b d) t 0 := by
  obtain ⟨v,⟨hc,e,he,hp,hv⟩,U,ho,f,hf,w,hw,eq⟩ := B.parallel i t (sub ht)
  exact ⟨v,⟨hc.mono sub,e,he,hp,hv.mono sub⟩,U,ho,f,hf,w,hw.mono sub,eq⟩

def weighted (B : ParallelBasis m C u l) (w : ℝ → ℝ) (i : Fin n) (t : ℝ) :
    TangentSpace S (u t).1 := w t • B.field i t

theorem trace_piece (hu : IsGeodesicOn S C J.carrier u) (hs : Icc 0 l ⊆ J.carrier)
    (B : ParallelBasis m C u l) (hbd : b < d) (sub : Icc b d ⊆ Icc 0 l)
    (w : ℝ → ℝ) (k : ℝ) (hw : ContDiff ℝ ∞ w) (hk : ∀ t, HasDerivAt w k t) :
    (∑ i, indexForm m C T (fun r => (u r).1) b d (weighted m C B w i) (weighted m C B w i)) =
      ∫ t in b..d, (n:ℝ) * k^2 - w t ^ 2 * P202.RicciData.ricci T (u t).1 (u t).2 (u t).2 := by
  have hd := sub.trans hs
  have hg := MyersDiameterCompact.affineSegment_of_geodesic C J u hu hbd hd
  have hγ := GeodesicCriticalityCorners.geodesic_position_smoothCurveOn C J u hu hd
  have hV (i : Fin n) : SmoothFieldAlongOn S (fun r => (u r).1) (weighted m C B w i) (Icc b d) :=
    GeodesicCriticalityCorners.smooth_field_smul
      (MyersRegularity.parallel_field_smooth C hbd hγ (B.restrict m C sub i)) hw
  have hint (i : Fin n) := SecondVariation.indexIntegrand_intervalIntegrable m C T hbd hg.1
    (GeodesicCriticalityCorners.smooth_field_c1 (hV i))
    (GeodesicCriticalityCorners.smooth_field_c1 (hV i))
  unfold indexForm
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hint i)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hbd.le]
  intro t ht
  obtain ⟨A,hA,hB⟩ := B.basis t (sub ht)
  have htangent := MyersDiameterCompact.segmentTangent_eq_phase C J u hu hbd hd ht
  have hi (i : Fin n) :
      indexIntegrand m C T (fun r => (u r).1) b d (weighted m C B w i) (weighted m C B w i) t =
      k^2 - w t ^ 2 * P202.CurvatureData.curvatureForm m T (u t).1 (A i) (u t).2 (u t).2 (A i) := by
    have hder := CurveCovariantDerivative.derivative_smul C (B.restrict m C sub i t ht)
      (hk t).hasDerivWithinAt
    simp only [smul_zero, add_zero] at hder
    have hD := CurveCovariantDerivative.covariantDerivativeWithin_eq C ht
      (uniqueDiffOn_Icc hbd t ht) hder
    have hn := hA i i
    simp only [ite_true] at hn
    unfold indexIntegrand weighted
    rw [hD, htangent, ← hB i]
    simp only [P202.CurvatureData.curvatureForm, map_smul, LinearMap.smul_apply, smul_eq_mul, hn]
    ring
  simp_rw [hi]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← (RicciScalarBianchi.orthonormal_contractions m T _ A hA).1]
  simp

open P202.Geometry.MinimizingIndexForm

theorem geodesicAcceleration {c : ℝ → X} (h : ∃ v : ℝ → Phase S,
    IsGeodesicOn S C univ v ∧ c = fun r => (v r).1) :
    covariantDerivative C c (fun r => velocity S c r) 0 = 0 := by
  obtain ⟨v,hv,rfl⟩ := h
  have eq : (fun r => velocity S (fun s => (v s).1) r) = fun r => (v r).2 := by
    funext r
    apply PiecewiseCurves.velocity_eq
    obtain ⟨hc,e,he,hp,hd⟩ := (hv r (mem_univ _)).1
    exact ⟨hc.continuousAt univ_mem,e,he,hp,hasDerivWithinAt_univ.mp hd⟩
  rw [eq]
  exact CurveCovariantDerivative.covariantDerivativeWithin_eq C (mem_univ _)
    (uniqueDiffOn_univ _ (mem_univ _)) (hv 0 (mem_univ _)).2

def expVariation (γ : ℝ → X) (V : (t : ℝ) → TangentSpace S (γ t)) (z : ℝ × ℝ) :=
  exponential F (scaledField γ V z)

theorem expVariation_smooth [ConnectedSpace X] (hc : LengthMetricComplete m)
    (hC : IsLeviCivita m C) (hF : P202.GeodesicData.IsMaximalFamily S C F)
    {γ : ℝ → X} {V : (t : ℝ) → TangentSpace S (γ t)} (hv : SmoothFieldAlongOn S γ V (Icc b d))
    (ε : ℝ) : SmoothVariationOn S (expVariation F γ V) ε b d := by
  have allTime (p : Phase S) : (F.interval p).carrier = univ :=
    (HopfRinow.hopf_rinow S m C hC).1.mp hc _ _ _ (hF p)
  exact
    smoothVariationOn_comp (G := scaledField γ V) (H := exponential F) (ExponentialNormalCoordinates.smooth S C F hF)
      (scaledField_smoothVariationOn hv.1 (by
        intro t ht
        obtain ⟨e,he,hp,x,hx,hxt,heq⟩ := hv.2 t ht
        exact ⟨e,he,hp,x,hx,hxt.symm,heq⟩))
      (fun z _ => show 1 ∈ (F.interval (scaledField γ V z)).carrier by rw [allTime]; trivial)

theorem expVariation_second [ConnectedSpace X] (hc : LengthMetricComplete m)
    (hC : IsLeviCivita m C) (hT : RepresentsCurvature C T)
    (hF : P202.GeodesicData.IsMaximalFamily S C F)
    {γ : ℝ → X} (hbd : b < d) (hg : IsAffineGeodesicSegment C γ b d)
    {V : (t : ℝ) → TangentSpace S (γ t)} (hv : SmoothFieldAlongOn S γ V (Icc b d)) :
    HasDerivAt (deriv (variedEnergy m (expVariation F γ V) b d))
      (indexForm m C T γ b d V V) 0 := by
  let G := expVariation F γ V
  have allTime (p : Phase S) : (F.interval p).carrier = univ :=
    (HopfRinow.hopf_rinow S m C hC).1.mp hc _ _ _ (hF p)
  have hcenter : (fun t => G (0,t)) = γ := by
    funext t
    simpa only [G,expVariation,fiberExponential,scaledField,tangentScale,zero_smul] using
      (ExponentialNormalCoordinates.zero_section S C F hF (γ t)).2
  have hacc (t : ℝ) : variationAcceleration C G t = 0 := by
    refine geodesicAcceleration C (c := fun r => G (r,t)) ?_
    let p : Phase S := ⟨γ t,V t⟩
    refine ⟨F.curve p, allTime p ▸ (hF p).2.2.1, ?_⟩
    funext r
    exact (ExponentialNormalCoordinates.radial_identity_at C F hF (γ t) (V t) r
      (show r ∈ (F.interval p).carrier by rw [allTime]; trivial)).2
  have hbound : accelerationBoundary m C G b d = 0 := by
    simp [accelerationBoundary,hacc]
  have hvar := expVariation_smooth m C F hc hC hF hv 1
  have ha : IsAffineGeodesicSegment C (fun t => G (0,t)) b d := hcenter.symm ▸ hg
  have H := Geo0701.C0207.smooth m C hC T hT G 1 b d one_pos hbd.le hvar ha
  have he := funext (fun t => PiecewiseCurves.velocity_eq
    (exponential_variation_velocity C F hF γ V hcenter t))
  change variationField S G = _ at he
  rw [hbound,add_zero,he,indexForm_transport m C T hcenter b d V] at H
  exact H

def pieceAction (u : ℝ → Phase S) (B : ParallelBasis m C u l)
    (b d : ℝ) (w : ℝ → ℝ) (i : Fin n) : ℝ → ℝ :=
  variedEnergy m (expVariation F (fun r => (u r).1) (weighted m C B w i)) b d

theorem trace_action [ConnectedSpace X] (hc : LengthMetricComplete m)
    (hC : IsLeviCivita m C) (hT : RepresentsCurvature C T)
    (hF : P202.GeodesicData.IsMaximalFamily S C F)
    (hu : IsGeodesicOn S C J.carrier u) (hs : Icc 0 l ⊆ J.carrier)
    (B : ParallelBasis m C u l) (hbd : b ≤ d) (sub : Icc b d ⊆ Icc 0 l)
    (w : ℝ → ℝ) (k : ℝ) (hw : ContDiff ℝ ∞ w) (hk : ∀ t, HasDerivAt w k t) :
    (∑ i, deriv (deriv (pieceAction m C F u B b d w i)) 0) =
      ∫ t in b..d, (n:ℝ) * k^2 - w t ^ 2 * P202.RicciData.ricci T (u t).1 (u t).2 (u t).2 := by
  rcases hbd.eq_or_lt with rfl | hlt
  · have hz (i : Fin n) : pieceAction m C F u B b b w i = fun _ => 0 := by
      funext r
      simp [pieceAction,variedEnergy]
    simp [hz]
  rw [← trace_piece m C T hu hs B hlt sub w k hw hk]
  apply Finset.sum_congr rfl
  intro i _
  have hd := sub.trans hs
  have hg := MyersDiameterCompact.affineSegment_of_geodesic C J u hu hlt hd
  have hγ := GeodesicCriticalityCorners.geodesic_position_smoothCurveOn C J u hu hd
  have hV : SmoothFieldAlongOn S (fun r => (u r).1) (weighted m C B w i) (Icc b d) :=
    GeodesicCriticalityCorners.smooth_field_smul
      (MyersRegularity.parallel_field_smooth C hlt hγ (B.restrict m C sub i)) hw
  exact (expVariation_second m C T F hc hC hT hF hlt hg hV).deriv

/-- Both pieces use the full frame. The stationary weight on the second piece
leaves only the negative Ricci term, also valid on a collapsed interval. -/
theorem trace_two_actions [ConnectedSpace X] (hc : LengthMetricComplete m)
    (hC : IsLeviCivita m C) (hT : RepresentsCurvature C T)
    (hF : P202.GeodesicData.IsMaximalFamily S C F)
    (hu : IsGeodesicOn S C J.carrier u) (hs : Icc 0 l ⊆ J.carrier)
    (B : ParallelBasis m C u l) {a : ℝ} (ha : 0 < a) (hal : a ≤ l) :
    let R := fun t => P202.RicciData.ricci T (u t).1 (u t).2 (u t).2
    (∑ i, (deriv (deriv (pieceAction m C F u B 0 a (fun t => t/a) i)) 0 +
      deriv (deriv (pieceAction m C F u B a l (fun _ => 1) i)) 0)) =
      (∫ t in (0:ℝ)..a, (n:ℝ)/a^2 - (t/a)^2 * R t) + (∫ t in a..l, -R t) := by
  dsimp only
  rw [Finset.sum_add_distrib,
    trace_action m C T F hc hC hT hF hu hs B ha.le (Icc_subset_Icc le_rfl hal)
      (fun t => t/a) (1/a) (contDiff_id.div_const a) (fun t => (hasDerivAt_id t).div_const a),
    trace_action m C T F hc hC hT hF hu hs B hal (Icc_subset_Icc ha.le le_rfl)
      (fun _ => 1) 0 contDiff_const (fun t => hasDerivAt_const t (1:ℝ))]
  simp [div_eq_mul_inv]


theorem action_distance (G : ℝ × ℝ → X) {ε s : ℝ}
    (hG : SmoothVariationOn S G ε b d) (hs : s ∈ Ioo (-ε) ε) (hbd : b ≤ d) :
    lengthDistance m (G (s,b)) (G (s,d)) ≤ variedEnergy m G b d s + (d-b)/2 := by
  rcases hbd.eq_or_lt with rfl | hlt
  · simp [CompleteExponentialMinimizers.lengthDistance_self, variedEnergy]
  let c := FirstVariation.variationSlice hG hs hlt.le
  refine (CompleteExponentialMinimizers.lengthDistance_le_length m c).trans ?_
  change P202.CurveData.length m c ≤ P202.CurveData.energy m c + (d-b)/2
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  nlinarith [FirstVariation.length_sq_le_energy m c,
    sq_nonneg (P202.CurveData.length m c - (d-b))]

theorem action_center (hF : P202.GeodesicData.IsMaximalFamily S C F)
    (hu : IsGeodesicOn S C J.carrier u)
    (hunit : ∀ t ∈ J.carrier, tangentNorm m (u t).1 (u t).2 = 1)
    (hs : Icc b d ⊆ J.carrier) (hbd : b ≤ d)
    (V : (t : ℝ) → TangentSpace S (u t).1) :
    variedEnergy m (expVariation F (fun t => (u t).1) V) b d 0 = (d-b)/2 := by
  have eq : (fun r => expVariation F (fun t => (u t).1) V (0,r)) = fun t => (u t).1 := by
    funext t
    simpa only [expVariation,fiberExponential,scaledField,tangentScale,zero_smul] using
      (ExponentialNormalCoordinates.zero_section S C F hF (u t).1).2
  unfold variedEnergy
  rw [eq]
  have he : ∀ t ∈ Icc b d, speed m (fun r => (u r).1) t ^ 2 = 1 := by
    intro t ht
    have hv : HasVelocityAt S (fun r => (u r).1) t (u t).2 := by
      obtain ⟨hc,e,he,hp,hd⟩ := (hu t (hs ht)).1
      exact ⟨hc.continuousAt univ_mem,e,he,hp,hasDerivWithinAt_univ.mp hd⟩
    unfold speed
    rw [PiecewiseCurves.velocity_eq hv, hunit t (hs ht), one_pow]
  rw [intervalIntegral.integral_congr (g := fun _ => (1:ℝ))
    (by rw [uIcc_of_le hbd]; exact he), intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

variable (A : BackTransport m C u l)

def variation (v : TangentSpace S (u l).1) (w : ℝ → ℝ) :=
  expVariation F (fun t => (u t).1) (fun t => w t • A.P t v)

/-- The two varied curves meet at time a. On each piece the energy plus half
the duration bounds length, with equality on the original unit speed curve. -/
def action (a : ℝ) (v : TangentSpace S (u l).1) :=
  variedEnergy m (variation m C F A v (fun t => t/a)) 0 a 1 +
  variedEnergy m (variation m C F A v (fun _ => 1)) a l 1 + l/2

theorem variation_smooth [ConnectedSpace X] (hc : LengthMetricComplete m)
    (hC : IsLeviCivita m C) (hF : P202.GeodesicData.IsMaximalFamily S C F)
    (hu : IsGeodesicOn S C J.carrier u) (hs : Icc 0 l ⊆ J.carrier)
    (hl : 0 < l) (v : TangentSpace S (u l).1) (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) :
    SmoothVariationOn S (variation m C F A v w) 2 0 l := by
  have hg := GeodesicCriticalityCorners.geodesic_position_smoothCurveOn C J u hu hs
  exact expVariation_smooth m C F hc hC hF
    (GeodesicCriticalityCorners.smooth_field_smul
      (MyersRegularity.parallel_field_smooth C hl hg (A.parallel v)) hw) 2

theorem action_upper [ConnectedSpace X] (hc : LengthMetricComplete m)
    (hC : IsLeviCivita m C) (hF : P202.GeodesicData.IsMaximalFamily S C F)
    (hu : IsGeodesicOn S C J.carrier u) (hs : Icc 0 l ⊆ J.carrier)
    {a : ℝ} (ha : 0 < a) (hal : a ≤ l) (v : TangentSpace S (u l).1) :
    lengthDistance m (u 0).1 (fiberExponential F (u l).1 v) ≤ action m C F A a v := by
  have hv := variation_smooth m C F A hc hC hF hu hs (ha.trans_le hal) v
  have h1 : (1:ℝ) ∈ Ioo (-2:ℝ) 2 := by constructor <;> norm_num
  have hleft := action_distance m _ (SecondVariation.smoothVariationOn_mono_interval
    (hv (w := fun t => t/a) (contDiff_id.div_const a)) le_rfl hal) h1 ha.le
  have hright := action_distance m _ (SecondVariation.smoothVariationOn_mono_interval
    (hv (w := fun _ => 1) contDiff_const) ha.le le_rfl) h1 hal
  let z := fiberExponential F (u a).1 (A.P a v)
  have hstart : variation m C F A v (fun t => t/a) (1,0) = (u 0).1 := by
    simpa only [variation,expVariation,scaledField,tangentScale,zero_div,zero_smul,one_smul,
      fiberExponential] using (ExponentialNormalCoordinates.zero_section S C F hF (u 0).1).2
  have hj : variation m C F A v (fun t => t/a) (1,a) = z := by
    simp [variation,expVariation,scaledField,tangentScale,div_self ha.ne',z,fiberExponential]
  have hk : variation m C F A v (fun _ => 1) (1,a) = z := by
    simp [variation,expVariation,scaledField,tangentScale,z,fiberExponential]
  have hend : variation m C F A v (fun _ => 1) (1,l) = fiberExponential F (u l).1 v := by
    simp [variation,expVariation,scaledField,tangentScale,A.refl,fiberExponential]
  rw [hstart,hj] at hleft
  rw [hk,hend] at hright
  refine (CompleteExponentialMinimizers.lengthDistance_triangle m _ z _).trans ?_
  unfold action
  linarith

theorem action_ray (a : ℝ) (v : TangentSpace S (u l).1) (r : ℝ) :
    action m C F A a (r • v) =
      variedEnergy m (variation m C F A v (fun t => t/a)) 0 a r +
      variedEnergy m (variation m C F A v (fun _ => 1)) a l r + l/2 := by
  simp only [action,variedEnergy,variation,expVariation,scaledField,tangentScale,
    one_smul,map_smul,smul_comm r]

theorem action_zero (hF : P202.GeodesicData.IsMaximalFamily S C F)
    (hu : IsGeodesicOn S C J.carrier u) (hs : Icc 0 l ⊆ J.carrier)
    (hunit : ∀ t ∈ J.carrier, tangentNorm m (u t).1 (u t).2 = 1)
    {a : ℝ} (ha : 0 < a) (hal : a ≤ l) : action m C F A a 0 = l := by
  have h := action_ray m C F A a 0 0
  rw [zero_smul] at h
  rw [h]
  unfold variation
  rw [action_center m C F hF hu hunit ((Icc_subset_Icc le_rfl hal).trans hs) ha.le,
      action_center m C F hF hu hunit ((Icc_subset_Icc ha.le le_rfl).trans hs) hal]
  ring

theorem energy_regular {G : ℝ × ℝ → X} (hG : SmoothVariationOn S G 2 b d) (hbd : b ≤ d) :
    (∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ (variedEnergy m G b d) s) ∧
    DifferentiableAt ℝ (deriv (variedEnergy m G b d)) 0 := by
  rcases hbd.eq_or_lt with rfl | hlt
  · have hz : variedEnergy m G b b = fun _ => 0 := by funext s; simp [variedEnergy]
    rw [hz]
    exact ⟨Eventually.of_forall fun _ => differentiableAt_const _, by simp⟩
  refine ⟨?_, SecondVariation.variedEnergy_twice_differentiable m hG (by norm_num) hlt⟩
  filter_upwards [Ioo_mem_nhds (show (-2:ℝ) < 0 by norm_num) (show (0:ℝ) < 2 by norm_num)]
    with s hs
  exact (SecondVariation.variedEnergy_hasDerivAt_density m hG hlt hs).differentiableAt

theorem action_trace [ConnectedSpace X] (hc : LengthMetricComplete m)
    (hC : IsLeviCivita m C) (hT : RepresentsCurvature C T)
    (hF : P202.GeodesicData.IsMaximalFamily S C F)
    (hu : IsGeodesicOn S C J.carrier u) (hs : Icc 0 l ⊆ J.carrier)
    {a : ℝ} (ha : 0 < a) (hal : a ≤ l)
    (E : Module.Basis (Fin n) ℝ (TangentSpace S (u l).1)) (he : IsOrthonormalBasis m (u l).1 E) :
    let R := fun t => P202.RicciData.ricci T (u t).1 (u t).2 (u t).2
    (∑ i, deriv (deriv (fun r : ℝ => action m C F A a (r • E i))) 0) =
      (∫ t in (0:ℝ)..a, (n:ℝ)/a^2 - (t/a)^2 * R t) + (∫ t in a..l, -R t) := by
  refine Eq.trans ?_ (trace_two_actions m C T F hc hC hT hF hu hs (A.frame m C E he) ha hal)
  apply Finset.sum_congr rfl
  intro i _
  have hv := variation_smooth m C F A hc hC hF hu hs (ha.trans_le hal) (E i)
  obtain ⟨df,df'⟩ := energy_regular m (SecondVariation.smoothVariationOn_mono_interval
    (hv (w := fun t => t/a) (contDiff_id.div_const a)) le_rfl hal) ha.le
  obtain ⟨dg,dg'⟩ := energy_regular m (SecondVariation.smoothVariationOn_mono_interval
    (hv (w := fun _ => 1) contDiff_const) ha.le le_rfl) hal
  simp_rw [action_ray]
  rw [deriv_add_const']
  refine Eq.trans (Filter.EventuallyEq.deriv_eq ?_) (deriv_fun_add df' dg')
  filter_upwards [df,dg] with s hf hg
  exact deriv_fun_add hf hg

open SmoothManifolds.ModelData

/-- Smooth dependence of the action in fixed Euclidean coordinates. -/
def ActionRegularity : Prop :=
  ∀ {n : ℕ} {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (S : SmoothManifold n .euclidean X) (m : P202.MetricData.RiemannianMetric S),
    LengthMetricComplete m → ∀ (C : Connection (tangentBundle S)), IsLeviCivita m C →
    ∀ F : CurveFamily (Phase S), P202.GeodesicData.IsMaximalFamily S C F →
    ∀ (J : D13Unified.OpenTimeInterval) (u : ℝ → Phase S) (l a : ℝ),
    IsGeodesicOn S C J.carrier u → Icc 0 l ⊆ J.carrier → 0 < a → a ≤ l →
    ∀ (A : BackTransport m C u l) (e : TangentSpace S (u l).1 ≃ₗ[ℝ] Euclidean n),
    ∃ U : Set (Euclidean n), IsOpen U ∧ 0 ∈ U ∧
      ContDiffOn ℝ ∞ (fun x => action m C F A a (e.symm x)) U

theorem of_smooth_action (reg : ActionRegularity) :
    Specs.IndexGeometry.GEO12.intrinsicIndexSupport := by
  intro n X top con S m hc C hC T hT F hF q y l a hd ha hal
  obtain ⟨J,u,hu,hs,hq,hy,hunit⟩ := unitSegment m C F hc hC hF q y (ha.trans_le hal) hd
  refine ⟨J,u,hu,hs,hq,hy,hunit,?_⟩
  subst q
  subst y
  obtain ⟨A⟩ := backTransport_exists m C hC hu (ha.trans_le hal) hs
  obtain ⟨e,he⟩ := ExponentialNormalCoordinates.orthonormal_coordinates_exist m (u l).1
  obtain ⟨ρ,c,hc'⟩ := ExponentialNormalCoordinates.normal_chart_exists S m C hC F hF (u l).1 e he
  let h := fun z => action m C F A a (e.symm (c z).val)
  refine ⟨h, ?_, ?_, ?_, ?_⟩
  · obtain ⟨U,ho,h0,hsmooth⟩ := reg S m hc C hC F hF J u l a hu hs ha hal A e
    exact SmoothManifolds.BundleOperations.vectorSmoothAt_of_chart S h _ c hc'.2.1 hc'.2.2.1
      U ho (hc'.2.2.2.1.symm ▸ h0) _ hsmooth (Eventually.of_forall fun _ => rfl)
  · unfold h
    rw [hc'.2.2.2.1,map_zero,action_zero m C F A hF hu hs hunit ha hal]
  · filter_upwards [c.open_source.mem_nhds hc'.2.2.1] with z hz
    have hz' := c.map_source hz
    rw [hc'.2.2.2.2.1] at hz'
    have hlog := (hc'.2.2.2.2.2 (c z) hz').2.trans (c.left_inv hz)
    have hle := action_upper m C F A hc hC hF hu hs ha hal (e.symm (c z).val)
    rw [hlog] at hle
    exact hle
  · intro E hE
    refine le_of_eq (Eq.trans ?_ (action_trace m C T F A hc hC hT hF hu hs ha hal E hE))
    apply Finset.sum_congr rfl
    intro i _
    apply Filter.EventuallyEq.deriv_eq
    apply Filter.EventuallyEq.deriv
    filter_upwards [ExponentialNormalCoordinates.normal_chart_ray_germ F m (u l).1 e ρ c hc'
      (E i)] with r hr
    unfold h
    rw [hr, map_smul, LinearEquiv.symm_apply_apply]


open SmoothManifolds.TangentBundleData

theorem cont_of_chart {Z : Type} [TopologicalSpace Z] {f : Z → X} {z : Z}
    (e : ModelChart n .euclidean X) (h : ∀ᶠ y in 𝓝 z, f y ∈ e.source)
    (hc : ContinuousAt (fun y => (e (f y)).val) z) : ContinuousAt f z := by
  have ht : ContinuousAt (fun y => e (f y)) z := tendsto_subtype_rng.mpr hc
  exact ((e.continuousAt_symm (e.map_source h.self_of_nhds)).comp
    (f := fun y => e (f y)) ht).congr (h.mono fun _ hy => e.left_inv hy)

theorem field_coord {γ : ℝ → X} {V : (t : ℝ) → TangentSpace S (γ t)}
    {I : Set ℝ} {t : ℝ} (hf : SmoothFieldAlongOn S γ V I) (ht : I ∈ 𝓝 t)
    (e : ModelChart n .euclidean X) (he : e ∈ S.smoothStructure.val) (hp : γ t ∈ e.source) :
    ContDiffAt ℝ ∞ (fun r => (((tangentStructure S).chart e he) ⟨γ r,V r⟩).val) t := by
  let B := tangentStructure S
  let f := fun r => (⟨γ r,V r⟩ : Phase S)
  have hc : ContinuousAt f t := (hf.1 t (mem_of_mem_nhds ht)).continuousAt ht
  obtain ⟨d,hd,hq,x,hx,hxt,heq⟩ := hf.2 t (mem_of_mem_nhds ht)
  rw [nhdsWithin_eq_nhds.mpr ht] at heq
  have hm := fun c h => SmoothManifolds.TangentBundle.chart_mem S B c h
  have hp' : f t ∈ (B.chart e he).source := by rw [B.chart_source]; exact hp
  have hq' : f t ∈ (B.chart d hd).source := by rw [B.chart_source]; exact hq
  obtain ⟨W,hW,hw,K,hK,hk⟩ := SmoothManifolds.chartContDiffAt_of_compatible
    (B.manifold.smoothStructure.property.1.2 _ (hm d hd) _ (hm e he)) hq' hp'
  have hh : ContDiffAt ℝ ∞ (fun r => ((B.chart d hd) (f r)).val) t := hx.congr_of_eventuallyEq heq
  exact ((hK.contDiffAt (hW.mem_nhds hw)).comp t hh).congr_of_eventuallyEq
    (hk.comp_tendsto hc).symm

theorem smooth_phase (e : TangentSpace S (u l).1 ≃ₗ[ℝ] Euclidean n)
    {I : Set ℝ} (hV : ∀ v, SmoothFieldAlongOn S (fun t => (u t).1) (fun t => A.P t v) I)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (z : Euclidean n × ℝ) (ht : I ∈ 𝓝 z.2) :
    let f := fun y : Euclidean n × ℝ => (⟨(u y.2).1, w y.2 • A.P y.2 (e.symm y.1)⟩ : Phase S)
    ContinuousAt f z ∧ ∃ c ∈ (phaseManifold S).smoothStructure.val, f z ∈ c.source ∧
      ContDiffAt ℝ ∞ (fun y => (c (f y)).val) z := by
  intro f
  obtain ⟨d,hd,hp⟩ := S.smoothStructure.property.1.1 (u z.2).1
  let B := tangentStructure S
  let c := B.chart d hd
  let L := B.productCoordinates.linearEquiv.toContinuousLinearEquiv
  let g := fun (v : TangentSpace S (u l).1) (t : ℝ) =>
    L.symm (c ⟨(u t).1,A.P t v⟩).val
  have hg (v) : ContDiffAt ℝ ∞ (fun y : Euclidean n × ℝ => g v y.2) z :=
    L.symm.contDiff.contDiffAt.comp z ((field_coord (hV v) ht d hd hp).comp z contDiffAt_snd)
  have hc := (GeodesicCriticalityCorners.smooth_field_base_continuous (hV 0)
    z.2 (mem_of_mem_nhds ht)).continuousAt ht
  have hn : ∀ᶠ y : Euclidean n × ℝ in 𝓝 z, (u y.2).1 ∈ d.source :=
    (hc.comp (f := Prod.snd) continuousAt_snd).eventually (d.open_source.mem_nhds hp)
  have hsource : ∀ᶠ y in 𝓝 z, f y ∈ c.source := by
    filter_upwards [hn] with y hy
    unfold c
    rw [B.chart_source]
    exact hy
  let b := Pi.basisFun ℝ (Fin n)
  have hcoord : ContDiffAt ℝ ∞ (fun y => (c (f y)).val) z := by
    have hsum : ContDiffAt ℝ ∞ (fun y : Euclidean n × ℝ =>
        ∑ i, y.1 i • (g (e.symm (b i)) y.2).2) z := by
      apply ContDiffAt.sum
      intro i _
      exact (contDiffAt_pi.mp contDiffAt_fst i).smul (hg _).snd
    apply (L.contDiff.contDiffAt.comp z
      ((hg 0).fst.prodMk ((hw.contDiffAt.comp z contDiffAt_snd).smul hsum))).congr_of_eventuallyEq
    filter_upwards [hn] with y hy
    have hv : ∑ i, y.1 i • b i = y.1 := b.sum_equivFun y.1
    let D := B.fiberCoordinates.equiv d hd (u y.2).1 hy
    have gv (v) : g v y.2 = ((d (u y.2).1).val,D (A.P y.2 v)) := by
      unfold g c
      rw [B.chart_apply d hd ⟨(u y.2).1,A.P y.2 v⟩ hy]
      exact L.symm_apply_apply _
    change (B.chart d hd (f y)).val = L ((g 0 y.2).1,
      w y.2 • ∑ i, y.1 i • (g (e.symm (b i)) y.2).2)
    rw [B.chart_apply d hd (f y) hy]
    simp_rw [gv]
    change L ((d (u y.2).1).val,D (w y.2 • A.P y.2 (e.symm y.1))) =
      L ((d (u y.2).1).val,w y.2 • ∑ i, y.1 i • D (A.P y.2 (e.symm (b i))))
    have H := congrArg (fun x => D (A.P y.2 (e.symm x))) hv
    simp only [map_sum,map_smul] at H
    rw [H,map_smul]
  exact ⟨cont_of_chart c hsource hcoord.continuousAt,c,
    SmoothManifolds.TangentBundle.chart_mem S B d hd,hsource.self_of_nhds,hcoord⟩

/-- In a chart the velocity is the partial derivative in the second factor.
Use the tangent chart to pull the metric square back to the parameter space. -/
theorem speed_smooth (f : Euclidean n × ℝ → X) (z : Euclidean n × ℝ)
    (hc : ∀ᶠ y in 𝓝 z, ContinuousAt f y)
    (e : ModelChart n .euclidean X) (he : e ∈ S.smoothStructure.val) (hp : f z ∈ e.source)
    (hd : ContDiffAt ℝ ∞ (fun y => (e (f y)).val) z) :
    ContDiffAt ℝ ∞ (fun y : Euclidean n × ℝ => speed m (fun t => f (y.1,t)) y.2 ^ 2) z := by
  let B := tangentStructure S
  let c := B.chart e he
  let L := B.productCoordinates.linearEquiv.toContinuousLinearEquiv
  let x := fun y => (e (f y)).val
  let v := fun y => fderiv ℝ x y (0,1)
  let q : Euclidean n × ℝ → Phase S := fun y => ⟨f y, velocity S (fun t => f (y.1,t)) y.2⟩
  have hn := hc.self_of_nhds.eventually (e.open_source.mem_nhds hp)
  have hs : ∀ᶠ y in 𝓝 z, q y ∈ c.source := by
    filter_upwards [hn] with y hy
    unfold c
    rw [B.chart_source]
    exact hy
  have hv : ContDiffAt ℝ ∞ v z :=
    (hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hcoord : ContDiffAt ℝ ∞ (fun y => (c (q y)).val) z := by
    apply (L.contDiff.contDiffAt.comp z (hd.prodMk hv)).congr_of_eventuallyEq
    filter_upwards [hn,hc,(hd.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually
      (by simp)] with y hy hcy hdy
    let D := B.fiberCoordinates.equiv e he (f y) hy
    have hvel : HasVelocityAt S (fun t => f (y.1,t)) y.2 (D.symm (v y)) := by
      refine ⟨hcy.comp (f := fun t => (y.1,t)) (continuousAt_const.prodMk continuousAt_id),
        e,he,hy,?_⟩
      change HasDerivAt _ (D (D.symm (v y))) _
      rw [LinearEquiv.apply_symm_apply]
      exact (hdy.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt y.2
        (f := fun t => (y.1,t)) ((hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id _))
    change (B.chart e he (q y)).val = L (x y,v y)
    rw [B.chart_apply e he (q y) hy]
    change L (x y,D (velocity S (fun t => f (y.1,t)) y.2)) = _
    rw [PiecewiseCurves.velocity_eq hvel,LinearEquiv.apply_symm_apply]
  have hq := cont_of_chart c hs hcoord.continuousAt
  obtain ⟨W,hW,hw,G,hG,hg⟩ := (GeodesicCriticalityCorners.metric_square_phase_smooth m (q z)).2
    c (SmoothManifolds.TangentBundle.chart_mem S B e he) hs.self_of_nhds
  apply ((hG.contDiffAt (hW.mem_nhds hw)).comp z hcoord).congr_of_eventuallyEq
  filter_upwards [hg.comp_tendsto hq] with y hy
  exact (SmoothMetrics.tangentNorm_sq m (q y).1 (q y).2).trans hy.symm

theorem smooth_energy_integral {r s : ℝ} (hbd : b ≤ d) (hr : r < b) (hs : d < s)
    (f : Euclidean n × ℝ → ℝ)
    (hf : ∀ z : Euclidean n × ℝ, z.2 ∈ Ioo r s → ContDiffAt ℝ ∞ f z) :
    ContDiffOn ℝ ∞ (fun x => (1/2:ℝ) * ∫ t in b..d, f (x,t)) univ := by
  let p := fun t : ℝ => (d-b)*t+b
  let a := fun z : Euclidean n × ℝ => (z.1,p z.2)
  let W := (p ∘ Prod.snd : Euclidean n × ℝ → ℝ) ⁻¹' Ioo r s
  have hp : ContDiff ℝ ∞ p := (contDiff_const.mul contDiff_id).add contDiff_const
  have ho : IsOpen W := isOpen_Ioo.preimage (hp.continuous.comp continuous_snd)
  have hi : ContDiffOn ℝ ∞ (f ∘ a) W := by
    intro z hz
    exact ((hf (a z) hz).comp z (contDiffAt_fst.prodMk
      (hp.contDiffAt.comp z contDiffAt_snd))).contDiffWithinAt
  have hsub : ∀ x ∈ (univ : Set (Euclidean n)), ∀ t ∈ Icc (0:ℝ) 1, (x,t) ∈ W := by
    intro x _ t ht
    change r < (d-b)*t+b ∧ (d-b)*t+b < s
    constructor <;> nlinarith [ht.1,ht.2]
  have H := SmoothManifolds.Hadamard.contDiffOn_integral W ho (f ∘ a) hi univ isOpen_univ hsub
  apply contDiffOn_const.mul
  apply ((contDiffOn_const (c := d-b)).smul H).congr
  intro x _
  have he := intervalIntegral.smul_integral_comp_mul_add (fun t => f (x,t))
    (a := 0) (b := 1) (d-b) b
  change (∫ t in b..d, f (x,t)) = (d-b) • ∫ t in (0:ℝ)..1, f (x,(d-b)*t+b)
  simpa only [mul_zero,zero_add,mul_one,sub_add_cancel] using he.symm

theorem piece_smooth [ConnectedSpace X] (hc : LengthMetricComplete m)
    (hC : IsLeviCivita m C) (hF : P202.GeodesicData.IsMaximalFamily S C F)
    (e : TangentSpace S (u l).1 ≃ₗ[ℝ] Euclidean n)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hb : 0 ≤ b) (hbd : b ≤ d) (hd : d ≤ l) :
    ContDiffOn ℝ ∞ (fun x => variedEnergy m (variation m C F A (e.symm x) w) b d 1) univ := by
  obtain ⟨r,s,hr,hs,hV⟩ := A.wider
  let g := fun y : Euclidean n × ℝ => (⟨(u y.2).1, w y.2 • A.P y.2 (e.symm y.1)⟩ : Phase S)
  let f := exponential F ∘ g
  have he : (fun x => variedEnergy m (variation m C F A (e.symm x) w) b d 1) =
      fun x => (1/2:ℝ) * ∫ t in b..d, speed m (fun t => f (x,t)) t ^ 2 := by
    simp only [variedEnergy,variation,expVariation,scaledField,tangentScale,one_smul,
      f,g,Function.comp_apply]
  rw [he]
  apply smooth_energy_integral hbd (hr.trans_le hb) (hd.trans_lt hs)
    (fun z => speed m (fun t => f (z.1,t)) z.2 ^ 2)
  intro z hz
  have hexp (p : Phase S) := ExponentialNormalCoordinates.smooth S C F hF p
    (show p ∈ exponentialDomain F by
      change 1 ∈ (F.interval p).carrier
      rw [(HopfRinow.hopf_rinow S m C hC).1.mp hc _ _ _ (hF p)]
      trivial)
  have hcont : ∀ᶠ y in 𝓝 z, ContinuousAt f y := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hz)]
      with y hy
    exact (hexp (g y)).1.comp (f := g) (smooth_phase m C A e hV hw y
      (Icc_mem_nhds hy.1 hy.2)).1
  obtain ⟨d',hd',hp⟩ := S.smoothStructure.property.1.1 (f z)
  refine speed_smooth m f z hcont d' hd' hp ?_
  obtain ⟨hg,c,hc',hq,hg'⟩ := smooth_phase m C A e hV hw z (Icc_mem_nhds hz.1 hz.2)
  obtain ⟨W,hW,hw',K,hK,heq⟩ := (hexp (g z)).2 c hc' d' hd' hq hp
  exact ((hK.contDiffAt (hW.mem_nhds hw')).comp z hg').congr_of_eventuallyEq
    (heq.comp_tendsto hg).symm

theorem regular : ActionRegularity := by
  intro n X t con S m hc C hC F hF J u l a hu hs ha hal A e
  refine ⟨univ,isOpen_univ,mem_univ _,?_⟩
  exact ((piece_smooth m C F A hc hC hF e (w := fun t => t/a)
    (contDiff_id.div_const a) le_rfl ha.le hal).add
    (piece_smooth m C F A hc hC hF e (w := fun _ => 1)
      contDiff_const ha.le hal le_rfl)).add contDiffOn_const

end IntrinsicIndex

theorem intrinsicIndexSupport : Specs.IndexGeometry.GEO12.intrinsicIndexSupport :=
  IntrinsicIndex.of_smooth_action IntrinsicIndex.regular

end IndexGeometry.GEO12.Support
