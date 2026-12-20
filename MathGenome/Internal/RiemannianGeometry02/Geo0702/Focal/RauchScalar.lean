import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Focal.RauchScalar
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.RauchLength
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.ShapeModel
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0211
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option linter.style.haveILetI false

noncomputable section

namespace Geo0702.Focal.RauchScalar

open Set SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.ModelData
open P202.MetricData P202.CurveConnectionData P202.GeodesicData P202.LeviCivitaData
open Specs.Geo0702.Core.Geodesics
open Specs.Geo0702.Focal.FocalData Specs.Geo0702.Focal.RauchData
open Specs.Geo0702.Focal.RauchLength Specs.Geo0702.Focal.RauchScalar
open Specs.Geo0702.Index.IndexData Specs.Geo0702.Index.ParallelReduction
open P202.ConstantCurvaturePolarData (s)
open P202.Geometry
open private initial_isometry initial_velocity projection_split represents
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.FocalMatrix
open private radial_mem_iff from MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.FocalTransfer
open private normalProjection_eq_zero tangentSpace_eq_top from MathGenome.Internal.RiemannianGeometry02.Geo0702.Focal.RauchLength
open private dot_single from MathGenome.Internal.RiemannianGeometry02.Geo0702.Index.ParallelReduction

universe u

private def scalarVelocity (k a t : ℝ) : ℝ :=
  -k * s k t - a * P202.ConstantCurvaturePolarData.c k t

private theorem scalar_initial (k a : ℝ) :
    scalarFactor k a 0 = 1 ∧ scalarVelocity k a 0 = -a := by
  obtain ⟨hs, hc, hd, _, _, _⟩ := Geo0701.C0211.scalarModel k
  simp [scalarFactor, scalarVelocity, (hd 0).deriv, hs, hc]

private theorem scalar_derivatives (k a t : ℝ) :
    HasDerivAt (scalarFactor k a) (scalarVelocity k a t) t ∧
    HasDerivAt (scalarVelocity k a) (-(k * scalarFactor k a t)) t := by
  obtain ⟨_, _, hs, hc, _, _⟩ := Geo0701.C0211.scalarModel k
  have eq : deriv (s k) = P202.ConstantCurvaturePolarData.c k :=
    funext fun r => (hs r).deriv
  unfold scalarFactor scalarVelocity
  rw [eq]
  refine ⟨(hc t).sub ((hs t).const_mul a), ?_⟩
  convert ((hs t).const_mul (-k)).sub ((hc t).const_mul a) using 1
  ring

section Geometry

variable {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {f : M → N} {g : RiemannianMetric S} {h : RiemannianMetric T}
  {D : EmbeddedSubmanifold S T f g h} {b : ℝ}

private theorem segment_derivative_smul (c : NormalSegment D b) (W : c.segment.Field)
    (hW : ∀ t ∈ Icc (0 : ℝ) b, HasCovariantDerivativeWithinAt
      D.geometry.ambientLeviCivita (fun s => (c.segment.phaseRepresentative s).1)
      (c.segment.fieldRepresentative W) (Icc 0 b) t 0)
    {r : ℝ → ℝ} {t : Icc (0 : ℝ) b} {v : ℝ} (hr : HasDerivAt r v t.val) :
    HasCovariantDerivativeWithinAt D.geometry.ambientLeviCivita
      (fun s => (c.segment.phaseRepresentative s).1)
      (c.segment.fieldRepresentative (fun z => r z.val • W z)) (Icc 0 b) t.val
      (v • c.segment.fieldRepresentative W t.val) := by
  have hd := CurveCovariantDerivative.derivative_smul D.geometry.ambientLeviCivita
    (hW t.val t.property) hr.hasDerivWithinAt
  rw [smul_zero, add_zero] at hd
  apply SecondVariation.hasCovariantDerivativeWithinAt_congr_field
    D.geometry.ambientLeviCivita t.property hd
  intro x hx
  change r (projIcc 0 b c.segment.ordered.le x).val • _ = r x • _
  exact congrArg (fun y : ℝ => y • c.segment.fieldRepresentative W x)
    (congrArg r (congrArg Subtype.val (projIcc_of_mem c.segment.ordered.le hx)))

private theorem scalar_jet (c : NormalSegment D b) (k a : ℝ)
    (hshape : ∀ x, D.geometry.shape c.point c.normal x = a • x)
    (hcurv : ∀ t (x : c.radialPerpendicular t),
      (ambientCurvature D).val (c.segment.phase t).1 x.val (c.segment.phase t).2
        (c.segment.phase t).2 = k • x.val)
    (W : c.segment.Field) (hperp : ∀ t, W t ∈ c.radialPerpendicular t)
    (htan : c.initialFiber (W c.segment.left) ∈ initialTangent D c.point)
    (hW : ∀ t ∈ Icc (0 : ℝ) b, HasCovariantDerivativeWithinAt
      D.geometry.ambientLeviCivita (fun s => (c.segment.phaseRepresentative s).1)
      (c.segment.fieldRepresentative W) (Icc 0 b) t 0) :
    c.IsNormalJacobiJet (fun t => scalarFactor k a t.val • W t)
      (fun t => scalarVelocity k a t.val • W t) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    let z : Icc (0 : ℝ) b := ⟨t, ht⟩
    refine ⟨?_, ?_⟩
    · have hd := segment_derivative_smul c W hW (t := z) (scalar_derivatives k a t).1
      simpa only [Segment.fieldRepresentative, projIcc_of_mem c.segment.ordered.le ht] using hd
    · let w := projIcc 0 b c.segment.ordered.le t
      have hwt : w.val = t :=
        congrArg Subtype.val (projIcc_of_mem c.segment.ordered.le ht)
      have hd := segment_derivative_smul c W hW (t := z) (scalar_derivatives k a t).2
      change HasCovariantDerivativeWithinAt D.geometry.ambientLeviCivita
        (fun s => (c.segment.phaseRepresentative s).1) _ (Icc 0 b) t
        (-((ambientCurvature D).val (c.segment.phase w).1
          (scalarFactor k a w.val • W w) (c.segment.phase w).2 (c.segment.phase w).2))
      have hc : (ambientCurvature D).val (c.segment.phase w).1 (W w)
          (c.segment.phase w).2 (c.segment.phase w).2 = k • W w :=
        hcurv w ⟨W w, hperp w⟩
      simp only [map_smul, LinearMap.smul_apply, hc, hwt, GaussWeingarten.tangent_neg_as_smul,
        smul_smul, neg_one_mul, mul_comm (scalarFactor k a t) k]
      exact hd
  · apply (Geo0702.Focal.FocalData.NormalSegment.mem_normalFields_iff c _).mpr
    refine ⟨fun t => ?_, ?_⟩
    · have hp : pairing h (c.segment.phase t).1 (c.segment.phase t).2 (W t) = 0 := hperp t
      rw [map_smul, hp, smul_zero]
    · change c.initialFiber (scalarFactor k a 0 • W c.segment.left) ∈ _
      simpa only [(scalar_initial k a).1, one_smul] using htan
  · change c.initialProjection ((scalarVelocity k a 0) • W) =
      -D.geometry.shape c.point c.normal (c.initialProjection ((scalarFactor k a 0) • W))
    rw [(scalar_initial k a).1, (scalar_initial k a).2, one_smul, map_smul, hshape]
    rw [GaussWeingarten.tangent_neg_as_smul, smul_smul, neg_one_mul]

private theorem scalar_model_fields (c : NormalSegment D b) (k a : ℝ)
    (hdim : n + 1 = m) (hm : 2 ≤ m)
    (hshape : ∀ x, D.geometry.shape c.point c.normal x = a • x)
    (hcurv : ∀ t (x : c.radialPerpendicular t),
      (ambientCurvature D).val (c.segment.phase t).1 x.val (c.segment.phase t).2
        (c.segment.phase t).2 = k • x.val)
    (hpos : ∀ t ∈ Icc (0 : ℝ) b, 0 < scalarFactor k a t) :
    (∀ t : Icc (0 : ℝ) b, 0 < t.val → ¬ c.IsFocalAt t) ∧
    ∀ r : ℝ, 0 ≤ r → ∃ J : c.segment.Field, c.IsNormalJacobi J ∧
      fieldLength c J c.segment.left = r ∧
      ∀ t, fieldLength c J t = scalarFactor k a t.val * r := by
  obtain ⟨P, i, A, B, hiso, haxis, hpar, hdata, _, hfields, hfocal, _⟩ :=
    Geo0702.Focal.FocalMatrix.focalMatrix c
  let E := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i).ker
  have hperp (v : E) (t : Icc (0 : ℝ) b) : P t v.val ∈ c.radialPerpendicular t :=
    (radial_mem_iff c (P t) i (hiso t) (haxis t) v.val).mpr v.property
  have htan (v : E) : c.initialFiber (P c.segment.left v.val) ∈ initialTangent D c.point := by
    have hv : (⟨P c.segment.left v.val, hperp v c.segment.left⟩ :
        c.radialPerpendicular c.segment.left) ∈ initialTangentSpace c := by
      rw [tangentSpace_eq_top c hdim]
      trivial
    exact hv
  have hjet (v : E) : c.IsNormalJacobiJet
      (fun t => scalarFactor k a t.val • P t v.val)
      (fun t => scalarVelocity k a t.val • P t v.val) :=
    scalar_jet c k a hshape hcurv (fun t => P t v.val) (hperp v) (htan v) (hpar v.val)
  -- The initial projection is the identity on the perpendicular space.
  have hleft (v : E) : A c.segment.left v = v := by
    let z := c.initialFiber (P c.segment.left v.val)
    have hp : pairing h (f c.point) c.normal.val z = 0 := by
      rw [← initial_velocity c, initial_isometry c]
      exact hperp v c.segment.left
    have hs := projection_split c z
    rw [normalProjection_eq_zero c hdim hp, Submodule.coe_zero, add_zero] at hs
    apply Subtype.ext
    exact (P c.segment.left).injective (c.initialFiber.injective ((hdata v).1.trans hs))
  -- Identify each endpoint column by its normal Jacobi jet.
  have hA (v : E) (t : Icc (0 : ℝ) b) : A t v = scalarFactor k a t.val • v := by
    obtain ⟨w, hw, _⟩ := (hfields _ _).mp (hjet v)
    have h := hw.1 c.segment.left
    change scalarFactor k a 0 • P c.segment.left v.val =
      P c.segment.left (A c.segment.left w).val at h
    rw [(scalar_initial k a).1, one_smul, hleft w] at h
    have he : v = w := Subtype.ext ((P c.segment.left).injective h)
    subst w
    apply Subtype.ext
    apply (P t).injective
    simpa only [Submodule.coe_smul, map_smul] using (hw.1 t).symm
  refine ⟨?_, ?_⟩
  · intro t ht
    apply (hfocal t ht).mp
    have hne := (hpos t.val t.property).ne'
    constructor
    · intro v w hw
      rw [hA v t, hA w t] at hw
      exact (smul_right_injective E hne) hw
    · intro v
      refine ⟨(scalarFactor k a t.val)⁻¹ • v, ?_⟩
      rw [hA, smul_smul, mul_inv_cancel₀ hne, one_smul]
  · intro r hr
    obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ i := by
      by_contra! h
      have h01 := (h (⟨0, by omega⟩ : Fin m)).trans (h ⟨1, by omega⟩).symm
      exact Nat.zero_ne_one (congrArg Fin.val h01)
    let v : E := ⟨Pi.single j 1, by
      change @Pi.single (Fin m) (fun _ => ℝ) _ _ j 1 i = 0
      exact Pi.single_eq_of_ne hj.symm _⟩
    let w : E := r • v
    let J : c.segment.Field := fun t => scalarFactor k a t.val • P t w.val
    have hlen (t : Icc (0 : ℝ) b) :
        fieldLength c J t = scalarFactor k a t.val * r := by
      change Real.sqrt (pairing h (c.segment.phase t).1
        (scalarFactor k a t.val • P t w.val) (scalarFactor k a t.val • P t w.val)) = _
      have hw : pairing h (c.segment.phase t).1 (P t w.val) (P t w.val) = r * r := by
        change pairing h (c.segment.phase t).1 (P t (r • v.val)) (P t (r • v.val)) = _
        rw [map_smul, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hiso]
        change r * (r * dot (Pi.single j 1) (Pi.single j 1)) = _
        rw [dot_single, Pi.single_eq_same, mul_one]
      rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hw]
      calc
        _ = Real.sqrt ((scalarFactor k a t.val * r) ^ 2) := congrArg Real.sqrt (by ring)
        _ = _ := Real.sqrt_sq (mul_nonneg (hpos t.val t.property).le hr)
    refine ⟨J, ⟨_, hjet w⟩, ?_, hlen⟩
    simpa only [show c.segment.left.val = 0 from rfl, (scalar_initial k a).1, one_mul]
      using hlen c.segment.left

end Geometry

theorem rauchScalar : RauchScalar.{u} := by
  intro n m M N _ _ S T f g h D b c k a hk ha hpos J hJ
  let r := fieldLength c J c.segment.left
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  by_cases hz : r = 0
  · intro t
    change scalarFactor k a t.val * r ≤ _
    rw [hz, mul_zero]
    exact Real.sqrt_nonneg _
  have hJ0 : J c.segment.left ≠ 0 := by
    intro he
    apply hz
    simp [r, fieldLength, he]
  have hm : 2 ≤ m := by
    obtain ⟨P, i, A, B, hiso, haxis, _, _, _, hfields, _, _⟩ :=
      Geo0702.Focal.FocalMatrix.focalMatrix c
    obtain ⟨V, hJV⟩ := hJ
    obtain ⟨v, hv, _⟩ := (hfields J V).mp hJV
    by_contra! hm
    have hv0 : (A c.segment.left v).val = 0 := by
      funext j
      have hj : j = i := by
        apply Fin.ext
        have hj := j.isLt
        have hi := i.isLt
        omega
      subst j
      exact (A c.segment.left v).property
    apply hJ0
    rw [hv.1, hv0, map_zero]
  obtain ⟨Q⟩ := Geo0702.Models.spaceForm_exists.{u} m hm k
  letI := Q.topology
  letI := Q.simply_connected
  let p : Q.carrier := Classical.choice inferInstance
  obtain ⟨M', τ, S', f', i', g', G, x, ν, hemb, _, hν, hshape⟩ :=
    Geo0702.Focal.ShapeModel.localScalarShape Q hm a p
  letI := τ
  let D' : EmbeddedSubmanifold S' Q.manifold f' g' Q.metric :=
    ⟨by omega, i', hemb, G⟩
  obtain ⟨q, hq, hq0, hspeed, hcurv⟩ :=
    Geo0702.Focal.ShapeModel.completeUnitRadial Q (f' x) ν.val hν
  have hconn : Q.connection = D'.geometry.ambientLeviCivita :=
    (leviCivita_exists_unique Q.metric).unique Q.leviCivita G.isAmbientLeviCivita
  have hq' : IsGeodesicOn Q.manifold D'.geometry.ambientLeviCivita univ q := hconn ▸ hq
  let γ := restrictSegmentValue D'.geometry.ambientLeviCivita D13Unified.OpenTimeInterval.whole
    q hq' c.segment.ordered (subset_univ _)
  let c' : NormalSegment D' b :=
    { point := x
      normal := ν
      segment := γ
      starts := hq0
      unitSpeed := fun t => by
        have hp := P202.Geometry.SmoothMetrics.tangentNorm_sq Q.metric (q t.val).1 (q t.val).2
        rw [hspeed t.val, one_pow] at hp
        exact hp.symm }
  have hcurvEq : ambientCurvature D' = Q.curvature :=
    (CurvatureAlgebra.tensor_exists_unique Q.connection).unique
      (hconn.symm ▸ represents (D := D')) Q.represents
  have hrad (t : Icc (0 : ℝ) b) (y : c'.radialPerpendicular t) :
      (ambientCurvature D').val (c'.segment.phase t).1 y.val (c'.segment.phase t).2
        (c'.segment.phase t).2 = k • y.val := by
    have hy : pairing Q.metric (q t.val).1 (q t.val).2 y.val = 0 := y.property
    rw [hcurvEq]
    exact hcurv t.val y.val ((Q.metric.symmetric _ _ _).trans hy)
  have hdim : m - 1 + 1 = m := by omega
  have hcomp : IndependentComparison c c' := by
    constructor
    · intro t v w hv hw
      have he : radialCurvature c' t w = k := by
        change pairing Q.metric _ ((ambientCurvature D').val _ w.val _ _) w.val = k
        rw [hrad t w, LinearMap.BilinForm.smul_left]
        change k * radialPairing c' t w w = k
        rw [hw, mul_one]
      rw [he]
      exact hk t v hv
    · intro v w hv hw
      have he : initialShape c' w.val = a := by
        let z := c'.initialFiber w.val.val
        let proj := Specs.Geo0702.Immersion.ImmersionData.tangentProjection
          D'.immersion D'.geometry.ambientMetric D'.geometry.splitting x
        have hperp : pairing Q.metric (f' x) ν.val z = 0 := by
          change pairing Q.metric (f' c'.point) c'.normal.val
            (c'.initialFiber w.val.val) = 0
          rw [← initial_velocity c', initial_isometry c']
          exact w.val.property
        have hs := projection_split c' z
        rw [normalProjection_eq_zero c' hdim hperp, Submodule.coe_zero, add_zero] at hs
        change pairing g' x (G.shape x ν (proj z)) (proj z) = a
        rw [hshape, LinearMap.BilinForm.smul_left, ← G.isometric, hs]
        change a * pairing Q.metric (f' c'.point)
          (c'.initialFiber w.val.val) (c'.initialFiber w.val.val) = a
        rw [initial_isometry c']
        change a * radialPairing c' c'.segment.left w.val w.val = a
        rw [hw, mul_one]
      rw [he]
      simpa only [hv, mul_one] using ha v.val v.property
  obtain ⟨hfree, hex⟩ := scalar_model_fields c' k a hdim hm hshape hrad hpos
  obtain ⟨J', hJ', hinit, hlen⟩ := hex r hr
  intro t
  have hc := Geo0702.Focal.RauchLength.rauchLength c c' hdim hcomp hfree
    J J' hJ hJ' hinit.symm t
  rwa [hlen] at hc

theorem rauchScalarAtZero : RauchScalarAtZero.{u} := by
  intro n m M N _ _ S T f g h D b c k a J _ t
  have ht : t.val = 0 := le_antisymm t.property.2 t.property.1
  rw [ht, (scalar_initial k a).1, one_mul]

end Geo0702.Focal.RauchScalar
