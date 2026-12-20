import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.RadialIsometry
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.RadialJacobi
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LocalSpaceFormDevelopment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Geo0702.Holonomy.RadialIsometry

open Set Filter
open scoped Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.MetricData P202.GeodesicData P202.CurveConnectionData
  P202.ExponentialData P202.ExponentialJacobiData P202.LocalDevelopmentData
open P202.Geometry P202.Geometry.LocalSpaceFormDevelopment P202.Geometry.JacobiIVP
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Holonomy.RadialIsometry

universe u

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}

/-- The target exponential only needs to be defined at the velocity under
consideration, since its domain is open. -/
private theorem development_jet
    (D : Connection (tangentBundle T)) (G : CurveFamily (Phase T))
    (hG : IsMaximalFamily T D G) (x : M) (y : N)
    (A : TangentSpace S x ≃ₗ[ℝ] TangentSpace T y)
    (E : TangentSpace S x ≃ₗ[ℝ] Euclidean n)
    (d : ModelChart n .euclidean M) (hd : d ∈ S.smoothStructure.val)
    (p : M) (hp : p ∈ d.source)
    (hv : (⟨y, A (E.symm (d p).val)⟩ : Phase T) ∈ exponentialDomain G) :
    let f := development G x y A E d
    let K := (tangentStructure S).fiberCoordinates.equiv d hd p hp
    let L := (fiberDifferential T G y (A (E.symm (d p).val))).comp
      (A.toLinearMap.comp (E.symm.toLinearMap.comp K.toLinearMap))
    ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f p ∧
      IsDifferential S T f p L := by
  intro f K L
  let B : TangentSpace T y ≃ₗ[ℝ] Euclidean n := A.symm.trans E
  let i : Euclidean n → Phase T := fun a => ⟨y, B.symm a⟩
  let U := i ⁻¹' exponentialDomain G
  have hi : Continuous i := ExponentialNormalCoordinates.fiberInclusion_continuous_basis y B
  have hU : IsOpen U := (ExponentialNormalCoordinates.domain_open T D G hG).preimage hi
  have hpU : (d p).val ∈ U := hv
  let b : Euclidean n → N := fun a => fiberExponential G y (B.symm a)
  have hb (a : Euclidean n) (ha : a ∈ U) : ContinuousAt b a :=
    (ExponentialNormalCoordinates.exponential_smooth D G hG _ ha).1.comp hi.continuousAt
  have hf : ContinuousAt f p := (hb _ hpU).comp
    (f := fun q : M => (d q).val)
    ((continuous_subtype_val.continuousAt : ContinuousAt
      (Subtype.val : ModelSpace n .euclidean → Euclidean n) (d p)).comp (d.continuousAt hp))
  obtain ⟨e, he, hfe⟩ := T.smoothStructure.property.1.1 (f p)
  let V := U ∩ b ⁻¹' e.source
  have hV : IsOpen V := (continuousOn_of_forall_continuousAt hb).isOpen_inter_preimage hU e.open_source
  have hpV : (d p).val ∈ V := ⟨hpU, hfe⟩
  let H : Euclidean n → Euclidean n := fun a => (e (b a)).val
  have hH : ContDiffOn ℝ (⊤ : ℕ∞) H V := by
    intro a ha
    exact (ExponentialNormalCoordinates.fiberExponential_contDiffAt_basis D G hG y B
      e he a ha.1 ha.2).contDiffWithinAt
  have hrep : (fun q => H (d q).val) =ᶠ[𝓝 p] (fun q => (e (f q)).val) :=
    Eventually.of_forall (fun _ => rfl)
  have hs := (SmoothManifolds.manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
    S.smoothStructure.property.1 T.smoothStructure.property.1 f p).mpr
    ⟨hf, d, hd, e, he, hp, hfe, V, hV, hpV, H, hH, hrep⟩
  refine ⟨hs, ?_⟩
  obtain ⟨J, hJ, _⟩ := SmoothManifolds.BracketFromFlow.differentialAt_exists S T f p hs
  have hEq : J = L := by
    ext w : 1
    apply ((tangentStructure T).fiberCoordinates.equiv e he (f p) hfe).injective
    have hcoord := local_differential_coordinates f p J hJ d e hd he hp hfe
      V H hV hpV hH hrep w
    have hexp := fiberDifferential_basis D G hG y B (A (E.symm (d p).val))
      (A (E.symm (K w))) hv e he hfe
    have heq (a : Euclidean n) : B (A (E.symm a)) = a := by
      simp [B]
    rw [heq, heq] at hexp
    exact hcoord.trans hexp.symm
  rwa [← hEq]

private theorem parallel_frame_pairing
    (g : RiemannianMetric S) (I : D13Unified.OpenTimeInterval)
    (q : ℝ → Phase S) (hq : IsGeodesicOn S (leviCivitaConnectionValue g) I.carrier q)
    (h0 : 0 ∈ I.carrier) (t : ℝ) (ht : t ∈ I.carrier) (a b : Euclidean n) :
    let P := intervalParallelEquiv (leviCivitaConnectionValue g) I q hq 0 h0
    pairing g (q t).1 (P t a) (P t b) = pairing g (q 0).1 (P 0 a) (P 0 b) := by
  intro P
  let C := leviCivitaConnectionValue g
  let f : ℝ → ℝ := fun s => pairing g (q s).1 (P s a) (P s b)
  have hd (s : ℝ) (hs : s ∈ I.carrier) : HasDerivAt f 0 s := by
    have ha := intervalParallelEquiv_parallel C I q hq 0 h0 a s hs
    have hb := intervalParallelEquiv_parallel C I q hq 0 h0 b s hs
    have hcompat := (Geo0702.leviCivitaConnection_spec g).2
    have hh := ParallelTransport.metric_pairing_deriv C g hcompat
      (mem_univ s) uniqueDiffWithinAt_univ ha hb
    simpa only [hasDerivWithinAt_univ, map_zero, LinearMap.zero_apply, add_zero] using! hh
  exact I.isOpen.is_const_of_deriv_eq_zero I.ordConnected.isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ht h0

private theorem radialMap_pairing
    (g : RiemannianMetric S) (h : RiemannianMetric T)
    (x : M) (y : N) (A : TangentSpace S x ≃ₗ[ℝ] TangentSpace T y)
    (hA : ∀ v w, pairing h y (A v) (A w) = pairing g x v w)
    (a : TangentSpace S x) (t : ℝ)
    (ht : t ∈ ((riemannianGeodesicFamilyValue g).interval ⟨x, a⟩).carrier)
    (ht' : t ∈ ((riemannianGeodesicFamilyValue h).interval ⟨y, A a⟩).carrier)
    (v w : TangentSpace S ((riemannianGeodesicFamilyValue g).curve ⟨x, a⟩ t).1) :
    let L := radialMap g h x y A a t
    pairing h ((riemannianGeodesicFamilyValue h).curve ⟨y, A a⟩ t).1 (L v) (L w) =
      pairing g ((riemannianGeodesicFamilyValue g).curve ⟨x, a⟩ t).1 v w := by
  intro L
  let C := leviCivitaConnectionValue g
  let D := leviCivitaConnectionValue h
  let F := riemannianGeodesicFamilyValue g
  let G := riemannianGeodesicFamilyValue h
  let hF : IsMaximalFamily S C F := Geo0702.riemannianGeodesicFamily_spec g
  let hG : IsMaximalFamily T D G := Geo0702.riemannianGeodesicFamily_spec h
  let q := F.curve ⟨x, a⟩
  let k := G.curve ⟨y, A a⟩
  let I := F.interval ⟨x, a⟩
  let J := G.interval ⟨y, A a⟩
  let P := intervalParallelEquiv C I q (hF ⟨x, a⟩).2.2.1 0 (hF ⟨x, a⟩).1
  let Q := intervalParallelEquiv D J k (hG ⟨y, A a⟩).2.2.1 0 (hG ⟨y, A a⟩).1
  let e := initialIdentification S C F hF x a
  let j := initialIdentification T D G hG y (A a)
  let v₀ := e.symm (P 0 ((P t).symm v))
  let w₀ := e.symm (P 0 ((P t).symm w))
  change pairing h (k t).1 (Q t ((Q 0).symm (j (A v₀))))
    (Q t ((Q 0).symm (j (A w₀)))) = pairing g (q t).1 v w
  have hpairTarget := parallel_frame_pairing h J k (hG ⟨y, A a⟩).2.2.1
    (hG ⟨y, A a⟩).1 t ht' ((Q 0).symm (j (A v₀))) ((Q 0).symm (j (A w₀)))
  change _ = pairing h (k 0).1
    (Q 0 ((Q 0).symm (j (A v₀)))) (Q 0 ((Q 0).symm (j (A w₀)))) at hpairTarget
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hpairTarget
  refine hpairTarget.trans ?_
  have hj (b c : TangentSpace T y) :
      pairing h (k 0).1 (j b) (j c) = pairing h y b c :=
    ConstantCurvaturePolar.pairing_cast h _ b c
  rw [hj, hA]
  have he : pairing g (q 0).1 (e v₀) (e w₀) = pairing g x v₀ w₀ :=
    ConstantCurvaturePolar.pairing_cast g _ v₀ w₀
  rw [← he]
  simp only [v₀, w₀, LinearEquiv.apply_symm_apply]
  have hpair := parallel_frame_pairing g I q (hF ⟨x, a⟩).2.2.1
    (hF ⟨x, a⟩).1 t ht ((P t).symm v) ((P t).symm w)
  change pairing g (q t).1 (P t ((P t).symm v)) (P t ((P t).symm w)) =
    pairing g (q 0).1 (P 0 ((P t).symm v)) (P 0 ((P t).symm w)) at hpair
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hpair
  exact hpair.symm

set_option maxHeartbeats 900000 in
/-- Radial curvature intertwining gives a local isometry on the supplied
source normal ball, with the prescribed value and differential at its center. -/
theorem radialDevelopment_isometry : RadialDevelopmentIsometry.{u} := by
  intro n M N _ _ S T g h R Q hR hQ x y A hA F G E hE r d hd hdom hcurv f
  let C := leviCivitaConnectionValue g
  let D := leviCivitaConnectionValue h
  have hF : IsMaximalFamily S C F := Geo0702.riemannianGeodesicFamily_spec g
  have hG : IsMaximalFamily T D G := Geo0702.riemannianGeodesicFamily_spec h
  have hball (p : M) (hp : p ∈ d.source) : tangentNorm g x (E.symm (d p).val) < r := by
    have hm := d.map_source hp
    rwa [hd.2.2.2.2.1] at hm
  have hjet (p : M) (hp : p ∈ d.source) :=
    development_jet D G hG x y A E d hd.2.1 p hp (hdom _ (hball p hp))
  have hend (a : TangentSpace S x) (ha : tangentNorm g x a < r) :
      let p := fiberExponential F x a
      p ∈ d.source ∧ ∃ e : f p = fiberExponential G y (A a),
        IsDifferential S T f p
          ((castTangent T e).symm.toLinearMap.comp (radialMap g h x y A a 1).toLinearMap) := by
    intro p
    let z : ModelSpace n .euclidean := ⟨E a, by simp [modelSet]⟩
    have hz : tangentNorm g x (E.symm z.val) < r := by simpa [z] using ha
    have hzt : z ∈ d.target := by
      rw [hd.2.2.2.2.1]
      exact hz
    have hspec := hd.2.2.2.2.2 z hz
    have haF : (⟨x, a⟩ : Phase S) ∈ exponentialDomain F := by
      simpa [z] using hspec.1
    have hpz : p = d.symm z := by
      simpa [p, z] using hspec.2
    have hp : p ∈ d.source := hpz.symm ▸ d.map_target hzt
    have hdp : d p = z := by rw [hpz, d.right_inv hzt]
    have haEq : E.symm (d p).val = a := by simp [hdp, z]
    have e : f p = fiberExponential G y (A a) := congrArg (fun v => fiberExponential G y (A v)) haEq
    let K := (tangentStructure S).fiberCoordinates.equiv d hd.2.1 p hp
    let L := (fiberDifferential T G y (A (E.symm (d p).val))).comp
      (A.toLinearMap.comp (E.symm.toLinearMap.comp K.toLinearMap))
    have hL : IsDifferential S T f p L := (hjet p hp).2
    have hEq : L = (castTangent T e).symm.toLinearMap.comp
        (radialMap g h x y A a 1).toLinearMap := by
      ext w : 1
      let b := E.symm (K w)
      have hsource : fiberDifferential S F x a b = w := by
        obtain ⟨_, hcoord⟩ := normal_chart_fiberDifferential g C F hF x E hE r d hd a b ha
        apply K.injective
        exact hcoord.trans (E.apply_symm_apply (K w))
      obtain ⟨_, _, _, _, _, _, _, _, _, hJ⟩ :=
        Geo0702.radialJacobi_intertwining g h R Q hR hQ x y A hA a haF (hdom a ha) (hcurv a ha) b
      have htransport : fiberDifferential T G y (A a) (A b) = radialMap g h x y A a 1 w := by
        change fiberDifferential T G y (A a) (A b) =
          radialMap g h x y A a 1 (fiberDifferential S F x a b) at hJ
        rwa [hsource] at hJ
      have hcast : HEq (L w) (fiberDifferential T G y (A a) (A b)) := by
        change HEq (fiberDifferential T G y (A (E.symm (d p).val)) (A b))
          (fiberDifferential T G y (A a) (A b))
        rw [haEq]
      apply (castTangent T e).injective
      change castTangent T e (L w) =
        castTangent T e ((castTangent T e).symm (radialMap g h x y A a 1 w))
      rw [LinearEquiv.apply_symm_apply, ← htransport]
      exact eq_of_heq ((ExponentialJacobi.castTangent_heq (S := T) e (L w)).trans hcast)
    exact ⟨hp, e, hEq ▸ hL⟩
  refine ⟨⟨d.open_source, ?_⟩, ?_, fun a ha => (hend a ha).2⟩
  · intro p hp
    let a := E.symm (d p).val
    have ha : tangentNorm g x a < r := hball p hp
    have hpEq : fiberExponential F x a = p :=
      (hd.2.2.2.2.2 (d p) ha).2.trans (d.left_inv hp)
    rw [← hpEq]
    let z := fiberExponential F x a
    obtain ⟨hz, e, hL⟩ := hend a ha
    let L := (radialMap g h x y A a 1).trans (castTangent T e).symm
    have hs := (hjet z hz).1
    have hmetric (v w : TangentSpace S z) :
        pairing h (f z) (L v) (L w) = pairing g z v w := by
      have ht : 1 ∈ (F.interval ⟨x, a⟩).carrier := (hd.2.2.2.2.2 (d p) ha).1
      have ht' : 1 ∈ (G.interval ⟨y, A a⟩).carrier := hdom a ha
      let B := radialMap g h x y A a 1
      have hc (b c : TangentSpace T (fiberExponential G y (A a))) :
          pairing h (f z) ((castTangent T e).symm b) ((castTangent T e).symm c) =
            pairing h (fiberExponential G y (A a)) b c := by
        rw [← ConstantCurvaturePolar.pairing_cast h e]
        simp only [LinearEquiv.apply_symm_apply]
      exact (hc (B v) (B w)).trans (radialMap_pairing g h x y A hA a 1 ht ht' v w)
    have hLd : IsDifferential S T f z L.toLinearMap := hL
    exact ⟨hs, inverse_germ_of_bijective_differential f z hs L.toLinearMap hLd L.bijective,
      L.toLinearMap, hLd, hmetric⟩
  · have hv : A (E.symm (d x).val) = 0 := by rw [hd.2.2.2.1, map_zero, map_zero]
    have hzero := (ExponentialNormalCoordinates.zero_section T D G hG y).2
    have hx : f x = y := (congrArg (fiberExponential G y) hv).trans hzero
    let K := (tangentStructure S).fiberCoordinates.equiv d hd.2.1 x hd.2.2.1
    let L := (fiberDifferential T G y (A (E.symm (d x).val))).comp
      (A.toLinearMap.comp (E.symm.toLinearMap.comp K.toLinearMap))
    have hL : IsDifferential S T f x L := (hjet x hd.2.2.1).2
    refine ⟨hx, ?_⟩
    have hEq : L = (castTangent T hx).symm.toLinearMap.comp A.toLinearMap := by
      ext w : 1
      have hKw : E.symm (K w) = w := by
        change E.symm ((tangentStructure S).fiberCoordinates.equiv d hd.2.1 x hd.2.2.1 w) = w
        rw [ExponentialNormalCoordinates.normal_chart_coordinates C F hF g x E r d hd,
          LinearEquiv.symm_apply_apply]
      have hval : HEq (L w) (A w) := by
        change HEq (fiberDifferential T G y (A (E.symm (d x).val)) (A (E.symm (K w)))) (A w)
        rw [hKw, hv, fiberDifferential_zero D G hG y]
        exact ExponentialJacobi.castTangent_heq (S := T) _ (A w)
      apply (castTangent T hx).injective
      change castTangent T hx (L w) = castTangent T hx ((castTangent T hx).symm (A w))
      rw [LinearEquiv.apply_symm_apply]
      exact eq_of_heq ((ExponentialJacobi.castTangent_heq (S := T) hx (L w)).trans hval)
    exact hEq ▸ hL

end Geo0702.Holonomy.RadialIsometry
