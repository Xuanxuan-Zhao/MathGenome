import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.OpenCurvatureTransfer
import MathGenome.Internal.RiemannianGeometry01.Geo0701.OpenMetric
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0103
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0201
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0603

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace Geo0701.OpenCurvatureTransfer

open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
open P202.Geometry.KillingHopf P202.Geometry.KillingHopf.Transport
open P202.Geometry.KillingHopf.CurvatureTransport (FieldTransport tensor_related)
open Geo0701.Specs.OpenMetric (RestrictedMetric)

universe u v

private theorem independent_image {A B : Type*} [AddCommMonoid A] [Module ℝ A]
    [AddCommMonoid B] [Module ℝ B] (E : A ≃ₗ[ℝ] B) {a b : A}
    (hab : LinearIndependent ℝ ![a, b]) : LinearIndependent ℝ ![E a, E b] := by
  have h := hab.map_injOn E.toLinearMap E.injective.injOn
  convert h using 1
  ext i
  fin_cases i <;> rfl

private theorem inclusion_sectionalCurvature {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {U : Set M} {hU : IsOpen U} (A : RestrictedMetric g U hU)
    {C : Connection (tangentBundle A.manifold)} {D : Connection (tangentBundle S)}
    (hC : IsLeviCivita A.metric C) (hD : IsLeviCivita g D)
    {R : CurvatureTensor A.manifold} {Q : CurvatureTensor S}
    (hR : RepresentsCurvature C R) (hQ : RepresentsCurvature D Q)
    (p : U) (a b : TangentSpace A.manifold p) (hab : LinearIndependent ℝ ![a, b]) :
    ∃ hImage : LinearIndependent ℝ ![A.inclusion p a, A.inclusion p b],
      sectionalCurvature A.metric R p a b hab =
        sectionalCurvature g Q p.val (A.inclusion p a) (A.inclusion p b) hImage := by
  let hs := A.localIsometry.1.1
  have hDval := (SmoothManifolds.differential_exists A.manifold S Subtype.val hs p).unique
    (SmoothManifolds.differential_spec A.manifold S Subtype.val hs p) (A.inclusionDifferential p)
  have hsec := C0603.localIsometry_curvature.{u} A.metric g C D hC hD R Q hR hQ
    Subtype.val A.localIsometry hs p a b hab
  simpa only [hDval, LinearEquiv.coe_coe] using hsec

private theorem related_sectionalCurvature
    {n : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    (E : FieldTransport S T) {g : RiemannianMetric S} {h : RiemannianMetric T}
    (hm : ∀ p a b, pairing h (E.homeomorph p) (E.linear p a) (E.linear p b) = pairing g p a b)
    {C : Connection (tangentBundle S)} {D : Connection (tangentBundle T)}
    (hC : IsLeviCivita g C) (hD : IsLeviCivita h D)
    {R : CurvatureTensor S} {Q : CurvatureTensor T}
    (hR : RepresentsCurvature C R) (hQ : RepresentsCurvature D Q)
    (p : M) (a b : TangentSpace S p) (hab : LinearIndependent ℝ ![a, b])
    (hImage : LinearIndependent ℝ ![E.linear p a, E.linear p b]) :
    sectionalCurvature g R p a b hab =
      sectionalCurvature h Q (E.homeomorph p) (E.linear p a) (E.linear p b) hImage := by
  have hTensor := tensor_related E g h hm C D hC hD R Q hR hQ p a b b
  unfold sectionalCurvature curvatureForm
  rw [← hTensor, hm p (R.val p a b b) a, hm p a a, hm p b b, hm p a b]

private theorem ambient_sectionalCurvature
    {n : ℕ} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean N}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {U : Set M} {V : Set N} {hU : IsOpen U} {hV : IsOpen V}
    (A : RestrictedMetric g U hU) (B : RestrictedMetric h V hV)
    (E : FieldTransport A.manifold B.manifold)
    (hMetric : ∀ x s t,
      pairing B.metric (E.homeomorph x) (E.linear x s) (E.linear x t) = pairing A.metric x s t)
    {C : Connection (tangentBundle S)} {D : Connection (tangentBundle T)}
    (hC : IsLeviCivita g C) (hD : IsLeviCivita h D)
    {R : CurvatureTensor S} {Q : CurvatureTensor T}
    (hR : RepresentsCurvature C R) (hQ : RepresentsCurvature D Q)
    (x : U) (L : TangentSpace S x.val →ₗ[ℝ] TangentSpace T (E.homeomorph x).val)
    (hSquare : ∀ z : TangentSpace A.manifold x,
      B.inclusion (E.homeomorph x) (E.linear x z) = L (A.inclusion x z))
    (a b : TangentSpace S x.val) (hab : LinearIndependent ℝ ![a, b]) :
    ∃ hImage : LinearIndependent ℝ ![L a, L b],
      sectionalCurvature g R x.val a b hab =
        sectionalCurvature h Q (E.homeomorph x).val (L a) (L b) hImage := by
  obtain ⟨CA, hCA, _⟩ := C0103.exists_unique.{u} A.metric
  obtain ⟨CB, hCB, _⟩ := C0103.exists_unique.{v} B.metric
  obtain ⟨RA, hRA, _⟩ := C0201.curvature_and_commutators.{u}.2.1 CA
  obtain ⟨RB, hRB, _⟩ := C0201.curvature_and_commutators.{v}.2.1 CB
  let a₀ : TangentSpace A.manifold x := (A.inclusion x).symm a
  let b₀ : TangentSpace A.manifold x := (A.inclusion x).symm b
  have hab₀ : LinearIndependent ℝ ![a₀, b₀] :=
    independent_image (A.inclusion x).symm (a := a) (b := b) hab
  have ha₀ : A.inclusion x a₀ = a := (A.inclusion x).apply_symm_apply a
  have hb₀ : A.inclusion x b₀ = b := (A.inclusion x).apply_symm_apply b
  have hSource := inclusion_sectionalCurvature A hCA hC hRA hR x a₀ b₀ hab₀
  rw [ha₀, hb₀] at hSource
  obtain ⟨_, hSource⟩ := hSource
  have hPair : LinearIndependent ℝ ![E.linear x a₀, E.linear x b₀] :=
    independent_image (E.linear x) (a := a₀) (b := b₀) hab₀
  have hMiddle := related_sectionalCurvature E hMetric hCA hCB hRA hRB x a₀ b₀ hab₀ hPair
  have hTarget := inclusion_sectionalCurvature B hCB hD hRB hQ (E.homeomorph x)
    (E.linear x a₀) (E.linear x b₀) hPair
  rw [hSquare a₀, hSquare b₀, ha₀, hb₀] at hTarget
  obtain ⟨hImage, hTarget⟩ := hTarget
  exact ⟨hImage, hSource.symm.trans (hMiddle.trans hTarget)⟩

/-- Sectional curvature is invariant on the two open sets under the differential
of their isometry. The ambient metrics are used at both ends. -/
theorem sectionalCurvature_eq : Specs.OpenCurvatureTransfer.sectionalCurvature_eqType.{u, v} := by
  intro n M N _ _ S T g h U V f j hf C D hC hD R Q hR hQ p hp L hL a b hab
  obtain ⟨A⟩ := OpenMetric.restrictedMetric_exists g U hf.1
  obtain ⟨B⟩ := OpenMetric.restrictedMetric_exists h V hf.2.1
  let F : U → V := fun x => ⟨f x.val, hf.2.2.1 x.property⟩
  let J : V → U := fun y => ⟨j y.val, hf.2.2.2.1 y.property⟩
  obtain ⟨hleft, hright, hF, hJ, hForward, _⟩ := OpenMetric.restrictOpenIsometry hf A B
  let e : U ≃ₜ V :=
    { toFun := F
      invFun := J
      left_inv := hleft
      right_inv := hright
      continuous_toFun := continuous_iff_continuousAt.mpr (fun x => (hF x).1)
      continuous_invFun := continuous_iff_continuousAt.mpr (fun y => (hJ y).1) }
  have he : IsSmoothMap A.manifold B.manifold e := hF
  have hi : IsSmoothMap B.manifold A.manifold e.symm := hJ
  let E := tangentEquiv A.manifold B.manifold e he hi
  have hE : ∀ x, CrossDifferential A.manifold B.manifold e x (E x).toLinearMap :=
    tangentPush_spec A.manifold B.manifold e he
  have hMetric (x : U) (s t : TangentSpace A.manifold x) :
      pairing B.metric (e x) (E x s) (E x t) = pairing A.metric x s t := by
    have hx := hForward x
    rcases hx with ⟨K, hK, hm, _⟩
    have hk := crossDifferential_unique A.manifold B.manifold e he x (E x).toLinearMap K (hE x) hK
    rw [← hk] at hm
    exact hm s t
  let transport : FieldTransport A.manifold B.manifold :=
    { homeomorph := e
      smooth := he
      linear := E
      differential := hE
      fields := cross_pushField e he hi (fun x => (E x).toLinearMap) hE
      fields_apply := cross_pushField_apply e he hi (fun x => (E x).toLinearMap) hE }
  let x : U := ⟨p, hp⟩
  have hSquare (z : TangentSpace A.manifold x) :
      B.inclusion (e x) (E x z) = L (A.inclusion x z) := by
    have hx := hForward x
    rcases hx with ⟨K, hK, _, hcomp⟩
    have hk := crossDifferential_unique A.manifold B.manifold e he x (E x).toLinearMap K (hE x) hK
    have hApply := LinearMap.congr_fun (hcomp L hL) z
    rw [← hk] at hApply
    exact hApply
  exact ambient_sectionalCurvature A B transport hMetric hC hD hR hQ x L hSquare a b hab

end Geo0701.OpenCurvatureTransfer
