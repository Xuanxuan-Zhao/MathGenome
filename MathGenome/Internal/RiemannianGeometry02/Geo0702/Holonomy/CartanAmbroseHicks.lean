import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.CartanAmbroseHicks
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.PrescribedIsometry
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ParallelCurvature
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.GlobalReflections

set_option autoImplicit false

noncomputable section

namespace Geo0702.Holonomy

open Set Filter
open scoped Topology
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
open P202.ConnectionData P202.CurvatureData P202.MetricData P202.LocalDevelopmentData
open P202.Geometry.KillingHopf (localIsometry_id localIsometry_comp)
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Holonomy.PartnerData
open Specs.Geo0702.Holonomy.CartanAmbroseHicks
open Specs.Geo0702.Holonomy.Reflection

open private transport_preserves_parallel_tensor fiberCast_tensor from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.ParallelCurvature
open private curveTransport from MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.PartnerData

universe u v

theorem brokenGeodesicPartners : BrokenGeodesicPartners.{u,v} := by
  intro n m M N _ _ _ S T g h hh p q I γ hp
  exact partner_existsUnique g h hh I γ hp

theorem cartanAmbroseHicks : PrescribedGlobalIsometry.{u} := by
  intro n m M N _ _ _ _ S T g h hg hh p q I hcurv
  have hdim : n = m :=
    (SmoothManifolds.ConstantRankBundles.finrank_fiber (tangentBundle S) p).symm.trans
      (I.val.finrank_eq.trans
        (SmoothManifolds.ConstantRankBundles.finrank_fiber (tangentBundle T) q))
  subst m
  have hagree : AttainableCurvatureAgreement I := by
    rintro x y A ⟨γ, δ, hp, rfl, rfl, rfl⟩
    exact hcurv γ δ hp
  obtain ⟨F, ⟨hF, hdata⟩, huniq⟩ := prescribedIsometry g h hg hh I hagree
  exact ⟨F, ⟨hF.1, hF.2.1, hF.2.2, hdata⟩,
    fun K hK => huniq K ⟨⟨hK.1, hK.2.1, hK.2.2.1⟩, hK.2.2.2⟩⟩

section Curvature

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}

private theorem pairing_neg_neg {V : Type u} [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (X Y : V) : B (-X) (-Y) = B X Y := by
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

private theorem trilinear_neg_neg_neg {V : Type u} [AddCommGroup V] [Module ℝ V]
    (R : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] V) (X Y Z : V) :
    R (-X) (-Y) (-Z) = -(R X Y Z) := by
  simp only [map_neg, LinearMap.neg_apply, neg_neg]

private def negativeIdentity (g : RiemannianMetric S) (p : M) :
    TangentIsometry g g p p :=
  ⟨LinearEquiv.neg (M := TangentSpace S p) ℝ, fun X Y => by
    change pairing g p (-X) (-Y) = pairing g p X Y
    exact pairing_neg_neg (pairing g p) X Y⟩

private theorem prefixTransport_curvature (R : CurvatureTensor S)
    (hR : HasParallelCurvatureValue (leviCivitaConnectionValue g) R)
    (γ : Broken (leviCivitaConnectionValue g)) (i : Fin (γ.pieces + 1)) :
    let P := (prefixTransportValue g γ i).val
    ∀ X Y Z, P (R.val (γ.point 0) X Y Z) =
      R.val (γ.point i) (P X) (P Y) (P Z) := by
  dsimp only
  induction i using Fin.induction with
  | zero => intro X Y Z; rfl
  | succ i ih =>
    intro X Y Z
    let η := γ.segment i
    let P := (prefixTransportValue g γ i.castSucc).val
    let Q := (TangentIsometry.reindex (segmentTransportValue g η η.left η.right)
      (γ.starts i) (γ.finishes i)).val
    change Q (P (R.val (γ.point 0) X Y Z)) =
      R.val (γ.point i.succ) (Q (P X)) (Q (P Y)) (Q (P Z))
    rw [ih]
    suffices ∀ U V W, Q (R.val (γ.point i.castSucc) U V W) =
        R.val (γ.point i.succ) (Q U) (Q V) (Q W) from this _ _ _
    intro U V W
    simp only [Q, segmentTransportValue, TangentIsometry.reindex_apply, fiberCast_tensor]
    simp only [curveTransport, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      transport_preserves_parallel_tensor _ R hR, fiberCast_tensor]

private theorem negativeIdentity_reindex_curvature (R : CurvatureTensor S)
    {x y p : M} (hx : x = p) (hy : y = p) :
    let A := (TangentIsometry.reindex (negativeIdentity g p) hx.symm hy.symm).val
    ∀ X Y Z, A (R.val x X Y Z) = R.val y (A X) (A Y) (A Z) := by
  subst x
  subst y
  dsimp only
  intro X Y Z
  change -(R.val p X Y Z) = R.val p (-X) (-Y) (-Z)
  exact (trilinear_neg_neg_neg (R.val p) X Y Z).symm

private theorem negativeIdentity_curvature {p : M}
    (hR : HasParallelCurvatureValue (leviCivitaConnectionValue g) (riemannianCurvatureValue g)) :
    AttainableCurvatureAgreement (negativeIdentity g p) := by
  rintro x y A ⟨γ, δ, hp, rfl, rfl, rfl⟩ X Y Z
  let R := riemannianCurvatureValue g
  let P := (prefixTransportValue g γ (Fin.last γ.pieces)).val
  let Q := (prefixTransportValue g δ (Fin.last δ.pieces)).val
  let J := (TangentIsometry.reindex (negativeIdentity g p) hp.source_start.symm hp.target_start.symm).val
  have hP : P (R.val (γ.point 0) (P.symm X) (P.symm Y) (P.symm Z)) =
      R.val _ X Y Z := by
    simpa only [P, LinearEquiv.apply_symm_apply] using
      prefixTransport_curvature R hR γ (Fin.last γ.pieces) (P.symm X) (P.symm Y) (P.symm Z)
  change Q (J (P.symm (R.val _ X Y Z))) =
    R.val _ (Q (J (P.symm X))) (Q (J (P.symm Y))) (Q (J (P.symm Z)))
  calc
    _ = Q (J (R.val (γ.point 0) (P.symm X) (P.symm Y) (P.symm Z))) := by
      rw [← hP, LinearEquiv.symm_apply_apply]
    _ = Q (R.val (δ.point 0) (J (P.symm X)) (J (P.symm Y)) (J (P.symm Z))) :=
      congrArg Q (negativeIdentity_reindex_curvature R hp.source_start hp.target_start _ _ _)
    _ = _ := prefixTransport_curvature R hR δ (Fin.last δ.pieces) _ _ _

end Curvature

theorem parallelCurvature_globalReflections : ParallelCurvatureGlobalReflections.{u} := by
  intro n M _ _ S g hg hR p
  obtain ⟨F, ⟨hF, hdata⟩, _⟩ :=
    prescribedIsometry g g hg hg (negativeIdentity g p) (negativeIdentity_curvature hR)
  let s : Diffeomorph S.smoothStructure.val S.smoothStructure.val :=
    ⟨F.toEquiv, hF.1.1.1, hF.2.1⟩
  have hiso : Specs.Geo0702.Core.Metric.isometryValue g g s := by
    obtain ⟨L, hL, hmetric⟩ := hF.1.2
    intro x X Y
    obtain ⟨D, _, hD⟩ := SmoothManifolds.differential_exists S S s.toEquiv s.contDiff_toFun x
    have heq := (hD _ (SmoothManifolds.differential_spec S S s.toEquiv s.contDiff_toFun x)).trans
      (hD _ (hL x)).symm
    rw [heq]
    exact hmetric x X Y
  have hneg : (negativeIdentity g p).val.toLinearMap =
      LinearMap.lsmul ℝ (TangentSpace S p) (-1) := by
    apply LinearMap.ext
    intro X
    exact (neg_one_smul ℝ X).symm
  have hcenter : HasReflectionCenterValue (S := S) s.toEquiv p := by
    obtain ⟨e, he⟩ := hdata
    have hd := he
    change IsDifferential S S F p
      ((P202.ExponentialJacobiData.castTangent S e).symm.toLinearMap.comp
        (negativeIdentity g p).val.toLinearMap) at hd
    rw [hneg] at hd
    exact ⟨e, hd⟩
  have hglobal := (globalIsometricReflection_iff_center g p s).mpr ⟨hiso, hcenter⟩
  obtain ⟨E, r, c, _, hc, _⟩ := hglobal.2.2
  obtain ⟨hmaps, hinv, _, _⟩ := geodesicReflection_onNormalBall hc
  have hevent : (F ∘ F) =ᶠ[𝓝 p] id := by
    filter_upwards [c.open_source.mem_nhds hc.2.2.1] with x hx
    have he := isometricReflection_onNormalBall hiso hcenter hc hx
    change F x = _ at he
    change F (F x) = x
    rw [he]
    exact (isometricReflection_onNormalBall hiso hcenter hc (hmaps hx)).trans (hinv hx)
  have hsq := Rigidity.global_eq_of_germ (localIsometry_comp g g g hF.1 hF.1)
    (localIsometry_id g) hevent
  exact ⟨s, ⟨hglobal, fun x => congrFun hsq x⟩,
    fun hc => isometricReflection_onNormalBall hiso hcenter hc⟩

end Geo0702.Holonomy
