import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LocalSymmetry
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.Reflection
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.CurvatureNaturality
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ParallelCurvature
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.RadialIsometry
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Holonomy.LocalSymmetry

open Set
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.DifferentialData
open P202.MetricData P202.CurvatureData P202.SecondBianchiData P202.ConnectionData
  P202.CurveConnectionData P202.GeodesicData P202.ExponentialData P202.ExponentialJacobiData
open P202.Geometry.JacobiIVP P202.LocalDevelopmentData
open Geo0701.Specs.OpenIsometry (OpenIsometryValue)
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Holonomy.RadialJacobi
  Specs.Geo0702.Holonomy.RadialIsometry Specs.Geo0702.Holonomy.LocalSymmetry

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem curvatureDerivative_zero
    (g : RiemannianMetric S) (R : CurvatureTensor S)
    (hR : RepresentsCurvature (leviCivitaConnection g) R)
    (p : M) (h : HasLocalIsometricReflection g p) :
    covariantDerivative (leviCivitaConnection g) R p = 0 := by
  obtain ⟨E, r, c, _, hc, hmaps, hinv, hsmooth, hmetric⟩ := h
  let s := geodesicReflection (riemannianGeodesicFamily g) p E c
  have hpoint (q : M) (hq : q ∈ c.source) := And.intro (hsmooth q hq) (hmetric q hq)
  have hiso : OpenIsometryValue g g c.source c.source s s :=
    ⟨c.open_source, c.open_source, hmaps, hmaps, hinv, hinv, hpoint, hpoint⟩
  obtain ⟨hp, hL⟩ := (geodesicReflection_onNormalBall hc).2.2.2
  refine CurvatureNaturality.curvatureDerivative_zeroAtReflection
    (leviCivitaConnection_spec g) hR hiso p hc.2.2.1 hp _ hL ?_
  intro v
  change cast (congrArg (TangentSpace S) hp) ((castTangent S hp).symm ((-1 : ℝ) • v)) = -v
  have hcast (q : M) (e : q = p) (w : TangentSpace S p) :
      cast (congrArg (TangentSpace S) e) ((castTangent S e).symm w) = w := by
    subst q
    rfl
  rw [hcast]
  exact neg_one_smul ℝ v

private def Intertwines (R : CurvatureTensor S) {p q : M}
    (L : TangentSpace S p ≃ₗ[ℝ] TangentSpace S q) : Prop :=
  ∀ x y z, L (R.val p x y z) = R.val q (L x) (L y) (L z)

private theorem Intertwines.trans {R : CurvatureTensor S} {p q r : M}
    {L : TangentSpace S p ≃ₗ[ℝ] TangentSpace S q}
    {K : TangentSpace S q ≃ₗ[ℝ] TangentSpace S r}
    (hL : Intertwines R L) (hK : Intertwines R K) : Intertwines R (L.trans K) := by
  intro x y z
  simp only [LinearEquiv.trans_apply]
  rw [hL x y z, hK (L x) (L y) (L z)]

private theorem Intertwines.symm {R : CurvatureTensor S} {p q : M}
    {L : TangentSpace S p ≃ₗ[ℝ] TangentSpace S q}
    (hL : Intertwines R L) : Intertwines R L.symm := by
  intro x y z
  apply L.injective
  simpa only [LinearEquiv.apply_symm_apply] using (hL (L.symm x) (L.symm y) (L.symm z)).symm

private theorem cast_intertwines (R : CurvatureTensor S) {p q : M} (h : p = q) :
    Intertwines R (castTangent S h) := by
  subst q
  intro x y z
  rfl

open private tensor_evaluation_parallel from MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ParallelCurvature in
private theorem parallelFrame_intertwines
    (C : Connection (tangentBundle S)) (R : CurvatureTensor S)
    (hR : HasParallelCurvature C R)
    (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S)
    (hq : IsGeodesicOn S C I.carrier q) (h0 : 0 ∈ I.carrier)
    (t : ℝ) (ht : t ∈ I.carrier) :
    let P := intervalParallelEquiv C I q hq 0 h0
    Intertwines R ((P 0).symm.trans (P t)) := by
  intro P x y z
  let a := (P 0).symm x
  let b := (P 0).symm y
  let c := (P 0).symm z
  let f (s : ℝ) := R.val (q s).1 (P s a) (P s b) (P s c)
  have hinit : f 0 = R.val (q 0).1 x y z := by
    simp only [f, a, b, c, LinearEquiv.apply_symm_apply]
  have hparallel : ∀ s ∈ I.carrier,
      HasCovariantDerivativeAt C (fun s => (q s).1) f s 0 := by
    intro s hs
    exact tensor_evaluation_parallel C R hR (mem_univ s) uniqueDiffWithinAt_univ
      (intervalParallelEquiv_parallel C I q hq 0 h0 a s hs)
      (intervalParallelEquiv_parallel C I q hq 0 h0 b s hs)
      (intervalParallelEquiv_parallel C I q hq 0 h0 c s hs)
  let d := (P 0).symm (R.val (q 0).1 x y z)
  let k (s : ℝ) := P s d
  have hk : k 0 = R.val (q 0).1 x y z := LinearEquiv.apply_symm_apply (P 0) _
  have hd := intervalParallelEquiv_parallel C I q hq 0 h0 d
  have hf := globalParallelField_unique C I q hq 0 h0 _ f hinit hparallel t ht
  have hg := globalParallelField_unique C I q hq 0 h0 _ k hk hd t ht
  exact hg.trans hf.symm

private theorem radialMap_intertwines
    (g : RiemannianMetric S) (R : CurvatureTensor S)
    (hR : HasParallelCurvature (leviCivitaConnection g) R)
    (p : M) (A : TangentSpace S p ≃ₗ[ℝ] TangentSpace S p)
    (hA : Intertwines R A) (a : TangentSpace S p)
    (t : ℝ) (ht : t ∈ ((riemannianGeodesicFamily g).interval ⟨p, a⟩).carrier)
    (ht' : t ∈ ((riemannianGeodesicFamily g).interval ⟨p, A a⟩).carrier) :
    Intertwines R (radialMap g g p p A a t) := by
  let C := leviCivitaConnection g
  let F := riemannianGeodesicFamily g
  have hF := riemannianGeodesicFamily_spec g
  let q := F.curve ⟨p, a⟩
  let k := F.curve ⟨p, A a⟩
  let I := F.interval ⟨p, a⟩
  let J := F.interval ⟨p, A a⟩
  let P := intervalParallelEquiv C I q (hF ⟨p, a⟩).2.2.1 0 (hF ⟨p, a⟩).1
  let Q := intervalParallelEquiv C J k (hF ⟨p, A a⟩).2.2.1 0 (hF ⟨p, A a⟩).1
  let e := initialIdentification S C F hF p a
  let j := initialIdentification S C F hF p (A a)
  have he : Intertwines R e := cast_intertwines R _
  have hj : Intertwines R j := cast_intertwines R _
  have hp : Intertwines R ((P 0).symm.trans (P t)) :=
    parallelFrame_intertwines C R hR I q (hF ⟨p, a⟩).2.2.1 (hF ⟨p, a⟩).1 t ht
  have hq : Intertwines R ((Q 0).symm.trans (Q t)) :=
    parallelFrame_intertwines C R hR J k (hF ⟨p, A a⟩).2.2.1 (hF ⟨p, A a⟩).1 t ht'
  have hp' : Intertwines R ((P t).symm.trans (P 0)) := hp.symm
  have h := (hp'.trans ((he.symm.trans hA).trans hj)).trans hq
  intro x y z
  exact h x y z

set_option backward.isDefEq.respectTransparency false in
private theorem localReflection_of_parallelCurvature
    (g : RiemannianMetric S) (R : CurvatureTensor S)
    (hR : RepresentsCurvature (leviCivitaConnection g) R)
    (hparallel : HasParallelCurvature (leviCivitaConnection g) R) (p : M) :
    HasLocalIsometricReflection g p := by
  let F := riemannianGeodesicFamily g
  have hF := riemannianGeodesicFamily_spec g
  obtain ⟨E, hE⟩ := Geo0701.C0106.orthonormal_exists S g p
  obtain ⟨r, c, hc⟩ := Geo0701.C0106.normal_chart_exists S g _ (leviCivitaConnection_spec g)
    F hF p E hE
  let A : TangentSpace S p ≃ₗ[ℝ] TangentSpace S p :=
    { toFun := fun v => -v
      invFun := fun v => -v
      left_inv := fun v => neg_neg v
      right_inv := fun v => neg_neg v
      map_add' := fun v w => neg_add v w
      map_smul' := fun a v => by
        change -(a • v) = a • -v
        exact (smul_neg a v).symm }
  have hA (x y : TangentSpace S p) : pairing g p (A x) (A y) = pairing g p x y := by
    change pairing g p (-x) (-y) = pairing g p x y
    have hx := congrArg (fun L : TangentSpace S p →ₗ[ℝ] ℝ => L (-y))
      (map_neg (pairing g p) x)
    have hy := map_neg (pairing g p x) y
    exact hx.trans ((congrArg Neg.neg hy).trans (neg_neg _))
  have hcurv : Intertwines R A := by
    intro x y z
    change -R.val p x y z = R.val p (-x) (-y) (-z)
    have hminus (v : TangentSpace S p) : (-1 : ℝ) • v = -v := neg_one_smul ℝ v
    have hscalar : R.val p ((-1 : ℝ) • x) ((-1 : ℝ) • y) ((-1 : ℝ) • z) =
        (-1 : ℝ) • R.val p x y z := by
      simp only [map_smul, LinearMap.smul_apply, smul_smul]
      norm_num
    exact (hminus _).symm.trans (hscalar.symm.trans (by rw [hminus x, hminus y, hminus z]))
  have hneg (a : TangentSpace S p) (ha : tangentNorm g p a < r) :
      (⟨p, A a⟩ : Phase S) ∈ exponentialDomain F :=
    (geodesicReflection_exponential hc a ha).1
  have hdom (a : TangentSpace S p) (ha : tangentNorm g p a < r) :
      (⟨p, a⟩ : Phase S) ∈ exponentialDomain F := by
    let z : ModelSpace n .euclidean := ⟨E a, by simp [modelSet]⟩
    have hz : tangentNorm g p (E.symm z.val) < r := by
      simpa only [z, LinearEquiv.symm_apply_apply] using ha
    simpa only [z, LinearEquiv.symm_apply_apply] using (hc.2.2.2.2.2 z hz).1
  have htime (a : TangentSpace S p) (ha : (⟨p, a⟩ : Phase S) ∈ exponentialDomain F)
      (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ (F.interval ⟨p, a⟩).carrier :=
    (F.interval ⟨p, a⟩).ordConnected.out (hF ⟨p, a⟩).1 ha ht
  have hi := (RadialIsometry.radialDevelopment_isometry g g R R hR hR p p A hA E hE r c hc hneg
    (fun a ha t ht => radialMap_intertwines g R hparallel p A hcurv a t
      (htime a (hdom a ha) t ht) (htime (A a) (hneg a ha) t ht))).1
  obtain ⟨hmaps, hinv, hsmooth, _⟩ := geodesicReflection_onNormalBall hc
  exact ⟨E, r, c, hE, hc, hmaps, hinv, hsmooth, fun q hq => (hi.2 q hq).2.2⟩

theorem localSymmetry_iff_parallelCurvature : LocalSymmetryIffParallelCurvature.{u} := by
  intro n M _ S g R hR
  exact ⟨fun h p => curvatureDerivative_zero g R hR p (h p),
    localReflection_of_parallelCurvature g R hR⟩

end Geo0702.Holonomy.LocalSymmetry
