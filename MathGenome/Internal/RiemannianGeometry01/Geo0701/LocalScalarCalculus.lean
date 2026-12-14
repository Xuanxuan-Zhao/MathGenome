import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LocalScalarCalculus
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ScalarCalculus
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CurveCovariantDerivative

/-! Local scalar calculus, including differentiation on closed parameter segments. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Geo0701.LocalScalarCalculus

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.ModelData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurveConnectionData
open P202.Geometry
open Specs.Geo0701.LocalScalarCalculus
open Specs.Geo0701.LocalScalar
open Set Filter
open scoped Topology

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- Extend a smooth germ by cutting off an ambient smooth representative in one chart. -/
theorem exists_representative_at {f : M → ℝ} {x : M} (hf : SmoothAt (S := S) f x) :
    ∃ v : GlobalSmooth S, v.val =ᶠ[𝓝 x] f := by
  obtain ⟨v, hv, he⟩ := SmoothManifolds.exists_global_representative S x f hf
  exact ⟨⟨v, (SmoothManifolds.mem_globalSmoothAlgebra_iff S v).mpr hv⟩, he⟩

theorem exists_representative : exists_representativeType.{u} := by
  intro n M inst S f U _ hf x hx
  exact exists_representative_at (hf x hx)

private theorem differential_representative {f : M → ℝ} {x : M}
    {v : GlobalSmooth S} (hv : v.val =ᶠ[𝓝 x] f) :
    differentialValue S f x = scalarDerivative S v.val x := by
  ext w
  exact (ConnectionForms.scalarDerivative_representative f v x hv w).trans
    (ConnectionForms.scalarDerivative_representative v.val v x EventuallyEq.rfl w).symm

private theorem global_gradient_eq (g : RiemannianMetric S)
    {v w : GlobalSmooth S} {x : M}
    (h : scalarDerivative S v.val x = scalarDerivative S w.val x) :
    (P202.ScalarData.gradient g v).val x = (P202.ScalarData.gradient g w).val x := by
  apply (P202.ScalarData.musical g x).injective
  ext z
  simp only [ScalarCalculus.musical_apply, ScalarCalculus.gradient_pairing, h]

theorem representative_calculus : representative_calculusType.{u} := by
  intro n M inst S g C f x v hv
  classical
  let h : ∃ w : GlobalSmooth S, w.val =ᶠ[𝓝 x] f := ⟨v, hv⟩
  let w := Classical.choose h
  have hw : w.val =ᶠ[𝓝 x] f := Classical.choose_spec h
  have hchoice : smoothRepresentativeValue S f x = some w := dite_eq_left h
  have he : ∀ᶠ y in 𝓝 x,
      (P202.ScalarData.gradient g w).val y = (P202.ScalarData.gradient g v).val y := by
    filter_upwards [hw.eventuallyEq_nhds, hv.eventuallyEq_nhds] with y hy hy'
    exact global_gradient_eq g ((differential_representative hy).symm.trans
      (differential_representative hy'))
  have hd := ConnectionForms.pointDerivative_congr (tangentBundle S) C
    (P202.ScalarData.gradient g w).val (P202.ScalarData.gradient g v).val x
    ⟨P202.ScalarData.gradient g w, Eventually.of_forall (fun _ => rfl)⟩ he
  change pointDerivative C (P202.ScalarData.gradient g w).val x =
    pointDerivative C (P202.ScalarData.gradient g v).val x at hd
  change differentialValue S f x = _ ∧ gradientValue g f x = _ ∧ gradientDerivativeValue g C f x = _ ∧
    hessianValue g C f x = _ ∧ laplacianValue g C f x = _
  refine ⟨differential_representative hv, ?_, ?_, ?_, ?_⟩
  · unfold gradientValue
    rw [hchoice]
    exact he.self_of_nhds
  · unfold gradientDerivativeValue
    rw [hchoice]
    exact hd
  · unfold hessianValue
    rw [hchoice]
    change P202.ScalarData.hessian g C w x = P202.ScalarData.hessian g C v x
    unfold P202.ScalarData.hessian
    rw [hd]
  · unfold laplacianValue
    rw [hchoice]
    change P202.ScalarData.laplacian g C w x = P202.ScalarData.laplacian g C v x
    unfold P202.ScalarData.laplacian P202.ScalarData.divergence
    rw [hd]

theorem scalar_identities : scalar_identitiesType.{u} := by
  intro n M inst S g C f x hf
  obtain ⟨v, hv⟩ := exists_representative_at hf
  obtain ⟨hd, hg, hD, hH, hl⟩ := representative_calculus g C f x v hv
  rw [hd, hg, hD, hH, hl]
  exact ⟨ScalarCalculus.gradient_pairing g v x, fun _ _ => rfl,
    ScalarCalculus.laplacian_metric_trace g C v x,
    fun hc => ScalarCalculus.hessian_symmetric g C hc v x⟩

theorem hessian_covariant : hessian_covariantType.{u} := by
  intro n M inst S g C f x v hv X Y
  rw [(representative_calculus g C f x v hv).2.2.2.1]
  exact ScalarCalculus.hessian_covariant_apply g C v X Y x

theorem curve_gradient : curve_gradientType.{u} := by
  intro n M inst S g C f c J t ht hf v hV
  obtain ⟨w, hw⟩ := exists_representative_at hf
  have he : ∀ᶠ y in 𝓝 (c t),
      gradientValue g f y = (P202.ScalarData.gradient g w).val y := by
    filter_upwards [hw.eventuallyEq_nhds] with y hy
    exact (representative_calculus g C f y w hy).2.1
  obtain ⟨V, hV', W, hW, b, hq, v', hv, hEq⟩ :=
    CurveCovariantDerivative.derivative_section C (P202.ScalarData.gradient g w) ht hV
  have hc : coefficientsAlong b c (fun s => gradientValue g f (c s)) =ᶠ[𝓝[J] t]
      coefficientsAlong b c (fun s => (P202.ScalarData.gradient g w).val (c s)) := by
    filter_upwards [hV.1 he] with s hs
    change gradientValue g f (c s) = (P202.ScalarData.gradient g w).val (c s) at hs
    simp only [coefficientsAlong, hs]
  refine ⟨V, hV', W, hW, b, hq, v', hv.congr_of_eventuallyEq_of_mem hc ht, ?_⟩
  rw [(representative_calculus g C f (c t) w hw).2.2.1, hEq]
  unfold frameDerivative
  rw [hc.eq_of_nhdsWithin ht]

theorem curve_gradient_eq : curve_gradient_eqType.{u} := by
  intro n M inst S g C f c J t ht hJ hf v hV
  exact CurveCovariantDerivative.covariantDerivativeWithin_eq C ht hJ
    (curve_gradient g C f c J t ht hf v hV)

theorem curve_first_derivative : curve_first_derivativeType.{u} := by
  intro n M inst S f c J t hf v hV
  exact CurveCovariantDerivative.scalar_chain hV f
    ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hf)

theorem geodesic_second_derivative : geodesic_second_derivativeType.{u} := by
  intro n M inst S g C hC f c J v t ht hJ hf hV ha
  have hg := curve_gradient g C f c J t ht (hf t ht) (v t) (hV t ht)
  have hprod := TorsionAndMetric.metric_curve_product (tangentBundle S) g C hC ht
    (hJ t ht) hg ha
  obtain ⟨_, hH, _, _⟩ := scalar_identities g C f (c t) (hf t ht)
  simp only [map_zero, add_zero] at hprod
  rw [hH]
  apply hprod.congr_of_eventuallyEq_of_mem _ ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hd := curve_first_derivative f c J s (hf s hs) (v s) (hV s hs)
  rw [hd.derivWithin (hJ s hs)]
  exact ((scalar_identities g C f (c s) (hf s hs)).1 (v s)).symm

theorem geodesic_derivatives : geodesic_derivativesType.{u} := by
  intro n M inst S g C hC f J q hJ hq hf t ht
  let c : ℝ → M := fun s => (q s).1
  let v : ∀ s, TangentSpace S (c s) := fun s => (q s).2
  have hV (s : ℝ) (hs : s ∈ J) : HasVelocityWithinAt S c J s (v s) := by
    obtain ⟨hc, e, he, hp, hd⟩ := (hq s hs).1
    exact ⟨hc.mono (subset_univ J), e, he, hp, hd.mono (subset_univ J)⟩
  have hA : HasCovariantDerivativeWithinAt C c v J t 0 := by
    obtain ⟨w, hw, U, hU, b, hp, w', hd, ha⟩ := (hq t ht).2
    obtain ⟨hc, e, he, hpe, hde⟩ := hw
    exact ⟨w, ⟨hc.mono (subset_univ J), e, he, hpe, hde.mono (subset_univ J)⟩,
      U, hU, b, hp, w', hd.mono (subset_univ J), ha⟩
  refine ⟨(curve_first_derivative f c J t (hf t ht) (v t) (hV t ht)).hasDerivAt
    (hJ.mem_nhds ht), ?_⟩
  have h := geodesic_second_derivative g C hC f c J v t ht hJ.uniqueDiffOn hf hV hA
  apply (h.hasDerivAt (hJ.mem_nhds ht)).congr_of_eventuallyEq
  filter_upwards [hJ.mem_nhds ht] with s hs
  exact (derivWithin_of_isOpen (f := f ∘ c) hJ hs).symm

theorem add_constant : add_constantType.{u} := by
  intro n M inst S g C f x a hf
  obtain ⟨v, hv⟩ := exists_representative_at hf
  let w : GlobalSmooth S := v + algebraMap ℝ (GlobalSmooth S) a
  have hw : w.val =ᶠ[𝓝 x] (fun y => f y + a) := by
    filter_upwards [hv] with y hy
    change v.val y + a = f y + a
    rw [hy]
  have hd (y : M) : scalarDerivative S w.val y = scalarDerivative S v.val y := by
    ext z
    rw [ConnectionForms.scalarDerivative_representative _ w y EventuallyEq.rfl,
      ConnectionForms.scalarDerivative_representative _ v y EventuallyEq.rfl]
    simp only [w, map_add, AlgHom.commutes]
    rw [Algebra.algebraMap_eq_smul_one, map_smul,
      ScalarCalculus.PointDerivationCalculus.point_one _ z, smul_zero, add_zero]
  refine ⟨(differential_representative hw).trans
    ((hd x).trans (differential_representative hv).symm), ?_⟩
  rw [(representative_calculus g C _ x w hw).2.2.2.1,
    (representative_calculus g C f x v hv).2.2.2.1]
  unfold P202.ScalarData.hessian
  congr 1
  exact ConnectionForms.pointDerivative_congr (tangentBundle S) C
    (P202.ScalarData.gradient g w).val (P202.ScalarData.gradient g v).val x
    ⟨P202.ScalarData.gradient g w, Eventually.of_forall (fun _ => rfl)⟩
    (Eventually.of_forall (fun y => global_gradient_eq g (hd y)))

theorem differential_eq_zero_of_local_extremum : differential_eq_zero_of_local_extremumType.{u} := by
  intro n M inst S f x hf hx
  classical
  obtain ⟨e, he, hxe⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨F, hF⟩ := SmoothManifolds.exists_germChartExtension S x e he hxe (scalarGerm S f x)
  have hrep : (fun y => F (e y).val) =ᶠ[𝓝 x] f := by
    apply Germ.coe_eq.mp
    exact hF.2.trans (by simp only [scalarGerm, dite_eq_left hf])
  let k : Euclidean n ≃ₜ ModelSpace n .euclidean := (Homeomorph.Set.univ _).symm
  let d := e.transHomeomorph k.symm
  have hdx : x ∈ d.source := hxe
  have htarget := d.map_source hdx
  have hc := d.continuousOn_symm.continuousAt (d.open_target.mem_nhds htarget)
  have hleft := d.left_inv hdx
  have hcomp : IsLocalExtr (f ∘ d.symm) (d x) :=
    (show IsLocalExtr f (d.symm (d x)) by rwa [hleft]).comp_continuous hc
  have hne : (f ∘ d.symm) =ᶠ[𝓝 (d x)] F := by
    have hc' : Tendsto d.symm (𝓝 (d x)) (𝓝 x) := by
      simpa only [hleft] using
        (show Tendsto d.symm (𝓝 (d x)) (𝓝 (d.symm (d x))) from hc)
    have h := hrep.comp_tendsto hc'
    filter_upwards [h, d.open_target.mem_nhds htarget] with y hy hy'
    change f (d.symm y) = F y
    change F (d (d.symm y)) = f (d.symm y) at hy
    rw [← hy, d.right_inv hy']
  have hzero : fderiv ℝ F (e x).val = 0 := (hcomp.congr hne).fderiv_eq_zero
  ext z
  change z.val (scalarGerm S f x) = 0
  rw [SmoothManifolds.VectorFields.tangent_action_coordinates S (tangentStructure S).fiberCoordinates
    x e he hxe z _ F hF, hzero]
  rfl

end Geo0701.LocalScalarCalculus
