import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.CurvatureNaturality
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Metric
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LocalSpaceFormDevelopment
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.TheoremaEgregium
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SecondBianchi

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

namespace Geo0702.Holonomy.CurvatureNaturality

open SmoothManifolds (ModelKind differential differential_spec differential_exists)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
  SmoothManifolds.DifferentialData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.CurvatureData
  P202.SecondBianchiData P202.LocalDevelopmentData
open P202.Geometry
open Specs.Geo0702.Holonomy.CurvatureNaturality
open Filter
open scoped Topology

universe u

section Local

variable {n m : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N}

/-- The derivative rule for tensor evaluation is natural under local isometries.
Related germs allow the fields on either manifold to be chosen globally smooth. -/
private theorem localIsometry_derivative
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {C : Connection (tangentBundle S)} {K : Connection (tangentBundle T)}
    (hC : IsLeviCivita g C) (hK : IsLeviCivita h K)
    {R : CurvatureTensor S} {Q : CurvatureTensor T}
    (hR : RepresentsCurvature C R) (hQ : RepresentsCurvature K Q)
    {f : M → N} (hi : IsLocalIsometry g h f)
    (L : (p : M) → TangentSpace S p →ₗ[ℝ] TangentSpace T (f p))
    (hL : ∀ p, IsDifferential S T f p (L p)) (p : M)
    (d x y z : TangentSpace S p) :
    L p (covariantDerivative C R p d x y z) =
      covariantDerivative K Q (f p) (L p d) (L p x) (L p y) (L p z) := by
  have he (q : M) : L q = differential S T f hi.1.1 q :=
    (differential_exists S T f hi.1.1 q).unique (hL q) (differential_spec S T f hi.1.1 q)
  have hcurv (q : M) (v w t : TangentSpace S q) :
      L q (R.val q v w t) = Q.val (f q) (L q v) (L q w) (L q t) := by
    rw [he q]
    exact (TheoremaEgregium.localIsometry_tensor g h C K hC hK R Q hR hQ f hi hi.1.1 q v w t).symm
  obtain ⟨A, hA, hm⟩ := hi.2
  have hmL : IsMetricPreserving g h f L := by
    intro q v w
    have hEq : L q = A q := (differential_exists S T f hi.1.1 q).unique (hL q) (hA q)
    rw [hEq]
    exact hm q v w
  obtain ⟨D, rfl⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p d
  obtain ⟨X, rfl⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p x
  obtain ⟨Y, rfl⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p y
  obtain ⟨Z, rfl⟩ := ConnectionForms.section_evaluation_surjective (tangentBundle S) p z
  obtain ⟨D', hD⟩ := LeviCivita.exists_related_germ f hi.1 L hL D p
  obtain ⟨X', hX⟩ := LeviCivita.exists_related_germ f hi.1 L hL X p
  obtain ⟨Y', hY⟩ := LeviCivita.exists_related_germ f hi.1 L hL Y p
  obtain ⟨Z', hZ⟩ := LeviCivita.exists_related_germ f hi.1 L hL Z p
  have hTensor : ∀ᶠ q in 𝓝 p, L q ((tensorSection R X Y Z).val q) =
      (tensorSection Q X' Y' Z').val (f q) := by
    filter_upwards [hX, hY, hZ] with q hXq hYq hZq
    change L q (R.val q (X.val q) (Y.val q) (Z.val q)) =
      Q.val (f q) (X'.val (f q)) (Y'.val (f q)) (Z'.val (f q))
    rw [hcurv, hXq, hYq, hZq]
  have hcov (F : Field S) (F' : Field T)
      (hF : ∀ᶠ q in 𝓝 p, L q (F.val q) = F'.val (f q)) :
      L p ((C.cov D F).val p) = (K.cov D' F').val (f p) :=
    LeviCivita.connection_related_at TorsionAndMetric.torsion_apply f hi.1 L hL
      g h hmL C K hC hK D F D' F' p hD hF
  rw [hD.self_of_nhds, hX.self_of_nhds, hY.self_of_nhds, hZ.self_of_nhds]
  rw [(SecondBianchi.derivative_rule C R p).1 D X Y Z,
    (SecondBianchi.derivative_rule K Q (f p)).1 D' X' Y' Z']
  simp only [tensorDerivativeField, ConnectionForms.section_add_apply,
    ConnectionForms.section_smul_apply, map_add, map_smul]
  rw [hcov _ _ hTensor]
  change _ +
      (-1 : ℝ) • L p (R.val p ((C.cov D X).val p) (Y.val p) (Z.val p)) +
      (-1 : ℝ) • L p (R.val p (X.val p) ((C.cov D Y).val p) (Z.val p)) +
      (-1 : ℝ) • L p (R.val p (X.val p) (Y.val p) ((C.cov D Z).val p)) = _
  simp only [hcurv, hcov _ _ hX, hcov _ _ hY, hcov _ _ hZ, hX.self_of_nhds,
    hY.self_of_nhds, hZ.self_of_nhds]
  rfl

end Local

open Geo0701.Specs.OpenIsometry (OpenIsometryValue)
open P202.Geometry.KillingHopf.Transport (CrossDifferential)

private theorem openIsometry_isLocalIsometryOn
    {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {U : Set M} {V : Set N} {f : M → N} {j : N → M}
    (hi : OpenIsometryValue g h U V f j) :
    IsLocalIsometryOn g h f U := by
  obtain ⟨hU, hV, hUV, _, hjf, hfj, hf, hj⟩ := hi
  refine ⟨hU, fun p hp => ⟨(hf p hp).1, ?_, (hf p hp).2⟩⟩
  exact ⟨j, (hj (f p) (hUV hp)).1, hjf hp,
    Filter.mem_of_superset (hU.mem_nhds hp) fun _ hq => hjf hq,
    Filter.mem_of_superset (hV.mem_nhds (hUV hp)) fun _ hq => hfj hq⟩

theorem openIsometry_curvatureNaturality : OpenIsometryCurvatureNaturality.{u} := by
  intro n M N _ _ S T g h C K hC hK R Q hR hQ U V f j hi p hp L hL
  have hU := hi.1
  obtain ⟨B, _, hB, hinc⟩ := SmoothManifolds.exists_openSubset_smoothManifold S U hU
  choose E hE using SmoothManifolds.OrientedTopDegreeResults.LocalTransport.open_inclusion_differential_equiv
    S U hU B hB hinc
  let i : SmoothImmersion B S Subtype.val :=
    ⟨hinc, fun q => (E q).toLinearMap, hE, fun q => (E q).injective⟩
  obtain ⟨gB, hgB⟩ := P202.Geometry.SmoothMetrics.pullback_metric B S Subtype.val i g
  obtain ⟨CB, hCB, _⟩ := Geo0702.leviCivita_exists_unique gB
  obtain ⟨RB, hRB, _⟩ := Geo0702.curvature_exists_unique CB
  have hincLC : SmoothManifolds.TensorData.IsLocalDiffeomorphism B S Subtype.val := by
    refine ⟨hinc, fun q => ?_⟩
    exact LocalSpaceFormDevelopment.inverse_germ_of_bijective_differential
      Subtype.val q (hinc q) (E q).toLinearMap (hE q) (E q).bijective
  have hincIso : IsLocalIsometry gB g Subtype.val :=
    ⟨hincLC, _, hE, fun q v w => (hgB q v w).symm⟩
  have hfOn := openIsometry_isLocalIsometryOn hi
  have hfIso := LocalSpaceFormDevelopment.Localization.map_restrict_isometry S T g h U hU B hB hinc
    E hE gB hgB f hfOn
  let q : U := ⟨p, hp⟩
  let F := f ∘ (Subtype.val : U → M)
  let A := differential B T F hfIso.1.1
  have hA : A q = L.comp (E q).toLinearMap :=
    (differential_exists B T F hfIso.1.1 q).unique (differential_spec B T F hfIso.1.1 q)
      (LocalSpaceFormDevelopment.Localization.differential_comp_at B S T Subtype.val f q
        (hfOn.2 p hp).1 (E q).toLinearMap L (hE q) hL)
  have hI : differential B S Subtype.val hincLC.1 q = (E q).toLinearMap :=
    (differential_exists B S Subtype.val hincLC.1 q).unique
      (differential_spec B S Subtype.val hincLC.1 q) (hE q)
  constructor
  · intro x y z
    obtain ⟨x, rfl⟩ := (E q).surjective x
    obtain ⟨y, rfl⟩ := (E q).surjective y
    obtain ⟨z, rfl⟩ := (E q).surjective z
    have hs := TheoremaEgregium.localIsometry_tensor gB g CB C hCB hC RB R hRB hR
      Subtype.val hincIso hincLC.1 q x y z
    have ht := TheoremaEgregium.localIsometry_tensor gB h CB K hCB hK RB Q hRB hQ
      F hfIso hfIso.1.1 q x y z
    rw [hI] at hs
    change Q.val (F q) (A q x) (A q y) (A q z) = A q (RB.val q x y z) at ht
    rw [hA] at ht
    exact (congrArg L hs).trans ht.symm
  · intro d x y z
    obtain ⟨d, rfl⟩ := (E q).surjective d
    obtain ⟨x, rfl⟩ := (E q).surjective x
    obtain ⟨y, rfl⟩ := (E q).surjective y
    obtain ⟨z, rfl⟩ := (E q).surjective z
    have hs := localIsometry_derivative hCB hC hRB hR hincIso
      (fun q => (E q).toLinearMap) hE q d x y z
    have ht := localIsometry_derivative hCB hK hRB hQ hfIso A
      (differential_spec B T F hfIso.1.1) q d x y z
    rw [hA] at ht
    exact (congrArg L hs.symm).trans ht

private theorem derivativeZero_of_negIntertwines
    {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {p q : M} (e : q = p) (L : TangentSpace S p →ₗ[ℝ] TangentSpace S q)
    (A : (r : M) → FiberDerivative S r)
    (hn : ∀ d x y z, L (A p d x y z) = A q (L d) (L x) (L y) (L z))
    (hneg : ∀ v, cast (congrArg (TangentSpace S) e) (L v) = -v) : A p = 0 := by
  subst q
  have hminus (v : TangentSpace S p) : L v = (-1 : ℝ) • v := by
    exact (hneg v).trans (neg_one_smul ℝ v).symm
  apply LinearMap.ext
  intro d
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro z
  have hz := hn d x y z
  simp only [hminus] at hz
  simp only [map_smul, LinearMap.smul_apply, smul_smul] at hz
  norm_num at hz
  let v := A p d x y z
  have htwo : (2 : ℝ) • v = 0 := by
    rw [two_smul]
    calc
      v + v = (-1 : ℝ) • v + v := congrArg (· + v) hz.symm
      _ = -v + v := congrArg (· + v) (neg_one_smul ℝ v)
      _ = 0 := neg_add_cancel v
  simpa only [LinearMap.zero_apply] using (smul_eq_zero.mp htwo).resolve_left (by norm_num)

theorem curvatureDerivative_zeroAtReflection : CurvatureDerivativeZeroAtReflection.{u} := by
  intro n M _ S g C hC R hR U V f j hi p hp hfp L hL hneg
  exact derivativeZero_of_negIntertwines hfp L (covariantDerivative C R)
    (openIsometry_curvatureNaturality hC hC hR hR hi p hp L hL).2 hneg

end Geo0702.Holonomy.CurvatureNaturality
