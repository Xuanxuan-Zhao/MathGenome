import Mathlib.Analysis.Convex.Contractible
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.ParallelCurvatureIsometry
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D01.ParallelCurvatureTransport
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.CartanAmbroseHicks

set_option autoImplicit false
set_option maxHeartbeats 400000

noncomputable section

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.MapData
open SmoothManifolds.TangentData SmoothManifolds.DifferentialData
open P202.MetricData P202.CompletenessData P202.KillingHopfData P202.ConnectionData
open P202.ExponentialJacobiData (castTangent)
open P202.Geometry.KillingHopf P202.Geometry.KillingHopf.Transport
open P202.Geometry.KillingHopf.CurvatureTransport P202.SecondBianchiData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Holonomy.PartnerData
open Specs.Geo0702.Holonomy.Reflection
open Specs.GeoEleven.ParallelCurvatureTransport Specs.GeoEleven.ParallelCurvatureIsometry
open private transportManifold from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.QuotientBundles

namespace GeoEleven.ParallelCurvatureIsometry

universe u v w
local notation "LC" => leviCivitaConnectionValue
local notation "Riem" => riemannianCurvatureValue
local notation "Parallel" => HasParallelCurvatureValue

/-- A tangent isometry forces the model dimensions to agree, even when the
underlying manifolds live in different universes. -/
theorem dimensions_eq {n m : ℕ} {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y]
    {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean X}
    {T : SmoothManifolds.AtlasData.SmoothManifold m .euclidean Y}
    {g : P202.MetricData.RiemannianMetric S} {h : P202.MetricData.RiemannianMetric T}
    {p : X} {q : Y} (I : TangentIsometry g h p q) : n = m :=
  (SmoothManifolds.tangent_dimension S p).2.symm.trans
    (I.val.finrank_eq.trans (SmoothManifolds.tangent_dimension T q).2)

theorem sameUniverse : sameUniverseType.{u} := by
  intro n m M N _ _ _ _ S T g h gc hc gp hp p q I hi
  apply Geo0702.Holonomy.cartanAmbroseHicks g h gc hc I
  intro γ δ k
  exact GeoEleven.ParallelCurvatureTransport.attainable I gp hp hi _ _ _
    ⟨γ, δ, k, rfl, rfl, rfl⟩

section Transport

variable {n : ℕ} {X : Type u} {Y : Type v}
  [TopologicalSpace X] [TopologicalSpace Y]
  {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean X} {T : SmoothManifolds.AtlasData.SmoothManifold n .euclidean Y}

private def fieldTransport (e : X ≃ₜ Y) (he : IsSmoothMap S T e)
    (hi : IsSmoothMap T S e.symm) : FieldTransport S T where
  homeomorph := e
  smooth := he
  linear := tangentEquiv S T e he hi
  differential := tangentPush_spec S T e he
  fields := cross_pushField e he hi _ (tangentPush_spec S T e he)
  fields_apply := cross_pushField_apply e he hi _ (tangentPush_spec S T e he)

private theorem curvatureNatural (J : FieldTransport S T)
    (g : P202.MetricData.RiemannianMetric S) (h : P202.MetricData.RiemannianMetric T)
    (hm : ∀ p x y, pairing h (J.homeomorph p) (J.linear p x) (J.linear p y) = pairing g p x y)
    (p : X) : Intertwines ((Riem g).val p) ((Riem h).val (J.homeomorph p)) (J.linear p) :=
  tensor_related J g h hm (LC g) (LC h)
    (Geo0702.leviCivitaConnection_spec g) (Geo0702.leviCivitaConnection_spec h)
    (Riem g) (Riem h) (Geo0702.riemannianCurvature_spec g) (Geo0702.riemannianCurvature_spec h) p

private theorem parallelPullback (J : FieldTransport S T)
    (g : P202.MetricData.RiemannianMetric S) (h : P202.MetricData.RiemannianMetric T)
    (hm : ∀ p x y, pairing h (J.homeomorph p) (J.linear p x) (J.linear p y) = pairing g p x y)
    (hp : Parallel (LC h) (Riem h)) : Parallel (LC g) (Riem g) := by
  let C := LC g
  let K := LC h
  let R := Riem g
  let Q := Riem h
  have hc := fields_connection J g h hm C K
    (Geo0702.leviCivitaConnection_spec g) (Geo0702.leviCivitaConnection_spec h)
  have ht (A B D : Field S) :
      J.fields (tensorSection R A B D) =
        tensorSection Q (J.fields A) (J.fields B) (J.fields D) := by
    apply Subtype.ext
    funext y
    obtain ⟨p, rfl⟩ := J.homeomorph.surjective y
    rw [← J.fields_apply]
    change J.linear p (R.val p (A.val p) (B.val p) (D.val p)) =
      Q.val (J.homeomorph p) ((J.fields A).val (J.homeomorph p))
        ((J.fields B).val (J.homeomorph p)) ((J.fields D).val (J.homeomorph p))
    simp only [← J.fields_apply]
    exact curvatureNatural J g h hm p _ _ _
  intro p
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro z
  apply LinearMap.ext
  intro t
  let A := P202.Geometry.CurvatureAlgebra.fieldLift (S := S) p x
  let B := P202.Geometry.CurvatureAlgebra.fieldLift (S := S) p y
  let D := P202.Geometry.CurvatureAlgebra.fieldLift (S := S) p z
  let E := P202.Geometry.CurvatureAlgebra.fieldLift (S := S) p t
  have applyRule := (P202.Geometry.SecondBianchi.derivative_rule C R p).1 A B D E
  simp only [A, B, D, E, P202.Geometry.CurvatureAlgebra.fieldLift_value] at applyRule
  change covariantDerivative C R p x y z t = 0
  rw [applyRule]
  apply (J.linear p).injective
  rw [map_zero]
  have hzero := (P202.Geometry.SecondBianchi.derivative_rule K Q (J.homeomorph p)).1
    (J.fields A) (J.fields B) (J.fields D) (J.fields E)
  have hz := hp (J.homeomorph p)
  change covariantDerivative K Q (J.homeomorph p) = 0 at hz
  rw [hz] at hzero
  simp only [LinearMap.zero_apply] at hzero
  simpa only [tensorDerivativeField, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
    Pi.smul_apply, map_add, map_smul, J.fields_apply, hc, ht] using hzero.symm

end Transport

section Isometries

variable {n : ℕ} {X : Type u} {Y : Type v}
  [TopologicalSpace X] [TopologicalSpace Y]
  {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean X} {T : SmoothManifolds.AtlasData.SmoothManifold n .euclidean Y}
  {g : P202.MetricData.RiemannianMetric S} {h : P202.MetricData.RiemannianMetric T}

private def inverseIsometry (K : CrossIsometry S T g h) : CrossIsometry T S h g where
  homeomorph := K.homeomorph.symm
  smooth := K.smooth_inverse
  smooth_inverse := K.smooth
  linear := tangentPush T S K.homeomorph.symm K.smooth_inverse
  differential := tangentPush_spec T S K.homeomorph.symm K.smooth_inverse
  preserves := cross_inverse_metric_preserving g h K.homeomorph K.smooth K.smooth_inverse
    K.linear K.differential K.preserves
  distance x y := by
    simpa only [Homeomorph.apply_symm_apply] using
      (K.distance (K.homeomorph.symm x) (K.homeomorph.symm y)).symm

private def Jet (K : CrossIsometry S T g h) {p : X} {q : Y}
    (J : TangentSpace S p →ₗ[ℝ] TangentSpace T q) : Prop :=
  ∃ d : K.homeomorph p = q, ∀ x, castTangent T d (K.linear p x) = J x

private theorem map_cast {Z : Type w} [TopologicalSpace Z]
    {U : SmoothManifolds.AtlasData.SmoothManifold n .euclidean Z}
    (f : X → Z) (L : ∀ x, TangentSpace S x →ₗ[ℝ] TangentSpace U (f x))
    {a b : X} (d : a = b) (x : TangentSpace S a) :
    castTangent U (congrArg f d) (L a x) = L b (castTangent S d x) := by
  subst b
  rfl

end Isometries

section Lift

variable {n : ℕ} {X : Type u} [TopologicalSpace X]
  {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean X}

private abbrev liftHomeo : ULift.{w} X ≃ₜ X := Homeomorph.ulift

private def liftManifold (S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean X) :
    SmoothManifolds.AtlasData.SmoothManifold n .euclidean (ULift.{w} X) :=
  transportManifold S liftHomeo.symm

private theorem smoothDown : IsSmoothMap (liftManifold S) S (liftHomeo : ULift.{w} X ≃ₜ X) := by
  have h := (SmoothManifolds.transportAtlas_maps (⊤ : ℕ∞) S.smoothStructure.val
    (liftHomeo : ULift.{w} X ≃ₜ X).symm S.smoothStructure.property.1).2
  rw [Homeomorph.symm_symm] at h
  exact h

private theorem smoothUp : IsSmoothMap S (liftManifold S) (liftHomeo : ULift.{w} X ≃ₜ X).symm :=
  (SmoothManifolds.transportAtlas_maps (⊤ : ℕ∞) S.smoothStructure.val
    (liftHomeo : ULift.{w} X ≃ₜ X).symm S.smoothStructure.property.1).1

private instance liftSimplyConnected [SimplyConnectedSpace X] : SimplyConnectedSpace (ULift.{w} X) :=
  (liftHomeo : ULift.{w} X ≃ₜ X).toHomotopyEquiv.simplyConnectedSpace

private def liftTransport (S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean X) :
    FieldTransport (liftManifold.{u,w} S) S :=
  fieldTransport liftHomeo smoothDown smoothUp

private def liftMetric (g : P202.MetricData.RiemannianMetric S) : P202.MetricData.RiemannianMetric (liftManifold.{u,w} S) :=
  diffeomorphMetric (liftManifold S) S g liftHomeo smoothDown smoothUp

private def liftIsometry [SimplyConnectedSpace X] (g : P202.MetricData.RiemannianMetric S) :
    CrossIsometry (liftManifold.{u,w} S) S (liftMetric g) g :=
  diffeomorphIsometry (liftManifold S) S g liftHomeo smoothDown smoothUp

end Lift

section SameUniverseConversions

variable {n : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean X} {T : SmoothManifolds.AtlasData.SmoothManifold n .euclidean Y}
  {g : P202.MetricData.RiemannianMetric S} {h : P202.MetricData.RiemannianMetric T} {p : X} {q : Y}
  {J : TangentSpace S p →ₗ[ℝ] TangentSpace T q}

private theorem cross_jet_iff (F : X ≃ₜ Y) :
    (IsLocalIsometry g h F ∧ IsSmoothMap T S F.symm ∧
      (∀ x y, P202.CompleteExponentialData.lengthDistance h (F x) (F y) =
        P202.CompleteExponentialData.lengthDistance g x y) ∧
      (∃ d : F p = q, IsDifferential S T F p ((castTangent T d).symm.toLinearMap.comp J))) ↔
    ∃ K : CrossIsometry S T g h, K.homeomorph = F ∧ Jet K J := by
  constructor
  · rintro ⟨⟨⟨hs, _⟩, L, hdL, hm⟩, hi, hdist, d, hd⟩
    refine ⟨⟨F, hs, hi, L, hdL, hm, hdist⟩, rfl, d, fun x => ?_⟩
    have heq := crossDifferential_unique S T F hs p _ _ (hdL p) hd
    change castTangent T d (L p x) = J x
    rw [heq, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  · rintro ⟨K, rfl, d, hd⟩
    refine ⟨⟨⟨K.smooth, fun x => ⟨K.homeomorph.symm, K.smooth_inverse _, by simp, ?_, ?_⟩⟩,
      K.linear, K.differential, K.preserves⟩, K.smooth_inverse, K.distance, d, ?_⟩
    · exact Filter.Eventually.of_forall K.homeomorph.symm_apply_apply
    · exact Filter.Eventually.of_forall K.homeomorph.apply_symm_apply
    · have heq : K.linear p = (castTangent T d).symm.toLinearMap.comp J := by
        apply LinearMap.ext
        intro x
        exact (LinearEquiv.eq_symm_apply _).mpr (hd x)
      rw [← heq]
      exact K.differential p

end SameUniverseConversions


section Jets

variable {n : ℕ} {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean X} {T : SmoothManifolds.AtlasData.SmoothManifold n .euclidean Y}
  {U : SmoothManifolds.AtlasData.SmoothManifold n .euclidean Z}
  {g : P202.MetricData.RiemannianMetric S} {h : P202.MetricData.RiemannianMetric T} {j : P202.MetricData.RiemannianMetric U}

private theorem jet_comp (E : CrossIsometry S T g h) (F : CrossIsometry T U h j)
    {p : X} {q : Y} {r : Z} {A : TangentSpace S p →ₗ[ℝ] TangentSpace T q}
    {B : TangentSpace T q →ₗ[ℝ] TangentSpace U r}
    (hE : Jet E A) (hF : Jet F B) : Jet (crossIsometry_trans E F) (B.comp A) := by
  obtain ⟨e, he⟩ := hE
  obtain ⟨f, hf⟩ := hF
  refine ⟨(congrArg F.homeomorph e).trans f, fun x => ?_⟩
  change castTangent U ((congrArg F.homeomorph e).trans f)
    (F.linear (E.homeomorph p) (E.linear p x)) = B (A x)
  have cast_trans {a b c : Z} (e₁ : a = b) (e₂ : b = c) (z : TangentSpace U a) :
      castTangent U (e₁.trans e₂) z = castTangent U e₂ (castTangent U e₁ z) := by
    subst b
    subst c
    rfl
  rw [cast_trans (congrArg F.homeomorph e) f, map_cast F.homeomorph F.linear e, he, hf]

end Jets

private theorem down_jet {n : ℕ} {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean X} (g : P202.MetricData.RiemannianMetric S) (p : X) :
    Jet (liftIsometry.{u,w} g)
      (((liftTransport.{u,w} S).linear (ULift.up p)).toLinearMap) := by
  exact ⟨rfl, fun _ => rfl⟩

private theorem up_jet {n : ℕ} {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]
    {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean X} (g : P202.MetricData.RiemannianMetric S) (p : X) :
    Jet (inverseIsometry (liftIsometry.{u,w} g))
      (((liftTransport.{u,w} S).linear (ULift.up p)).symm.toLinearMap) := by
  refine ⟨rfl, fun x => ?_⟩
  apply ((liftTransport.{u,w} S).linear (ULift.up p)).injective
  rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  exact cross_forward_inverse (liftIsometry.{u,w} g).homeomorph
    (liftIsometry.{u,w} g).smooth (liftIsometry.{u,w} g).smooth_inverse
    (liftIsometry.{u,w} g).linear (liftIsometry.{u,w} g).differential p x

theorem extension : extensionType.{u,v} := by
  intro n X Y _ _ _ _ S T g h hg hh gp hp p q I hI
  let g' := liftMetric.{u,v} g
  let h' := liftMetric.{v,u} h
  let E := liftIsometry.{u,v} g
  let F := liftIsometry.{v,u} h
  let JE := liftTransport.{u,v} S
  let JF := liftTransport.{v,u} T
  let p' : ULift.{v} X := ULift.up p
  let q' : ULift.{u} Y := ULift.up q
  let A : TangentSpace (liftManifold.{u,v} S) p' ≃ₗ[ℝ] TangentSpace S p := JE.linear p'
  let B : TangentSpace (liftManifold.{v,u} T) q' ≃ₗ[ℝ] TangentSpace T q := JF.linear q'
  have hE : ∀ x a b, pairing g (JE.homeomorph x) (JE.linear x a) (JE.linear x b) =
      pairing g' x a b := fun _ _ _ => rfl
  have hF : ∀ x a b, pairing h (JF.homeomorph x) (JF.linear x a) (JF.linear x b) =
      pairing h' x a b := fun _ _ _ => rfl
  let D := (A.trans I.val).trans B.symm
  have hD (x : TangentSpace (liftManifold.{u,v} S) p') : B (D x) = I.val (A x) :=
    B.apply_symm_apply _
  let I' : TangentIsometry g' h' p' q' := ⟨D, fun x y => by
    exact (hF q' (D x) (D y)).symm.trans <|
      (congrArg₂ (fun a b : TangentSpace T q => pairing h q a b) (hD x) (hD y)).trans <|
        (I.property (A x) (A y)).trans (hE p' x y)⟩
  have hI' : Intertwines ((Riem g').val p') ((Riem h').val q') I'.val := by
    intro x y z
    apply B.injective
    change B (D ((Riem g').val p' x y z)) = B ((Riem h').val q' (D x) (D y) (D z))
    calc
      _ = I.val (A ((Riem g').val p' x y z)) := hD _
      _ = I.val ((Riem g).val p (A x) (A y) (A z)) :=
        congrArg I.val (curvatureNatural JE g' g hE p' x y z)
      _ = (Riem h).val q (I.val (A x)) (I.val (A y)) (I.val (A z)) := hI _ _ _
      _ = (Riem h).val q (B (D x)) (I.val (A y)) (I.val (A z)) :=
        congrArg (fun a => (Riem h).val q a (I.val (A y)) (I.val (A z))) (hD x).symm
      _ = (Riem h).val q (B (D x)) (B (D y)) (I.val (A z)) :=
        congrArg (fun a => (Riem h).val q (B (D x)) a (I.val (A z))) (hD y).symm
      _ = (Riem h).val q (B (D x)) (B (D y)) (B (D z)) :=
        congrArg (fun a => (Riem h).val q (B (D x)) (B (D y)) a) (hD z).symm
      _ = B ((Riem h').val q' (D x) (D y) (D z)) :=
        (curvatureNatural JF h' h hF q' (D x) (D y) (D z)).symm
  obtain ⟨f', hf', hu⟩ := sameUniverse g' h' (crossIsometry_complete E hg)
    (crossIsometry_complete F hh) (parallelPullback JE g' g hE gp)
    (parallelPullback JF h' h hF hp) I' hI'
  obtain ⟨K', hk', hj'⟩ := (cross_jet_iff f').mp hf'
  let K := crossIsometry_trans (crossIsometry_trans (inverseIsometry E) K') F
  have hj : Jet K I.val.toLinearMap := by
    obtain ⟨d, hd⟩ := jet_comp _ _ (jet_comp _ _ (up_jet.{u,v} g p) hj') (down_jet.{v,u} h q)
    refine ⟨d, fun x => ?_⟩
    have hx := hd x
    change castTangent T d (K.linear p x) = B (D (A.symm x)) at hx
    exact hx.trans ((hD (A.symm x)).trans (congrArg I.val (A.apply_symm_apply x)))
  refine ⟨K.homeomorph, ⟨K, rfl, ?_⟩, ?_⟩
  · obtain ⟨d, hd⟩ := hj
    exact ⟨d, LinearMap.ext hd⟩
  · rintro f ⟨L, rfl, d, hd⟩
    have hL : Jet L I.val.toLinearMap :=
      ⟨d, fun x => LinearMap.congr_fun hd x⟩
    let L' := crossIsometry_trans (crossIsometry_trans E L) (inverseIsometry F)
    have hL' : Jet L' I'.val.toLinearMap :=
      jet_comp _ _ (jet_comp _ _ (down_jet.{u,v} g p) hL) (up_jet.{v,u} h q)
    have hhome := hu L'.homeomorph ((cross_jet_iff L'.homeomorph).mpr ⟨L', rfl, hL'⟩)
    apply Homeomorph.ext
    intro x
    exact congrArg ULift.down (congrArg (fun a : ULift.{v} X ≃ₜ ULift.{u} Y => a (ULift.up x))
      (hhome.trans hk'.symm))


open P202.Geometry.EuclideanSphericalModels
open P202.Geometry.ExponentialNormalCoordinates

private theorem parallel_of_flat {n : ℕ} {X : Type u} [TopologicalSpace X]
    {S : SmoothManifolds.AtlasData.SmoothManifold n .euclidean X} (g : P202.MetricData.RiemannianMetric S)
    (hflat : ∀ p, (Riem g).val p = 0) : Parallel (LC g) (Riem g) := by
  intro p
  symm
  apply (P202.Geometry.SecondBianchi.derivative_rule (LC g) (Riem g) p).2
  intro X Y Z W
  have hz (A B D : Field S) : tensorSection (Riem g) A B D = 0 := by
    apply Subtype.ext
    funext x
    change (Riem g).val x (A.val x) (B.val x) (D.val x) = 0
    simp only [hflat, LinearMap.zero_apply]
  simp [tensorDerivativeField, hz]

private theorem euclidean_flat (n : ℕ) (p : P202.SpaceFormData.E n) :
    (Riem (euclideanMetric n)).val p = 0 := by
  have hc : LC (euclideanMetric n) = euclideanConnection n :=
    (Geo0701.C0103.exists_unique (euclideanMetric n)).unique
      (Geo0702.leviCivitaConnection_spec _) (euclideanModel n).leviCivita
  have hR := Geo0702.riemannianCurvature_spec (euclideanMetric n)
  rw [hc] at hR
  have h := (P202.Geometry.CurvatureAlgebra.tensor_exists_unique (euclideanConnection n)).unique
    hR (euclideanCurvatureTensor_represents n)
  rw [h]
  rfl

theorem flat : flatType.{u} := by
  intro n M _ _ S g hg hflat
  let p : M := Classical.choice inferInstance
  let q : P202.SpaceFormData.E n := 0
  obtain ⟨A, hA⟩ := orthonormal_coordinates_exist g p
  let B := euclideanCoordinates n q
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let I : TangentIsometry g (euclideanMetric n) p q := ⟨(A.trans e).trans B.symm, fun x y => by
    rw [euclideanMetric_standard]
    change inner ℝ (B (B.symm (e (A x)))) (B (B.symm (e (A y)))) = pairing g p x y
    simp only [LinearEquiv.apply_symm_apply]
    rw [show pairing g p x y = g.form p x y from rfl,
      P202.Geometry.SmoothMetrics.bilinear_coordinates A]
    change ∀ i j, g.form p (A.symm (Pi.single i 1)) (A.symm (Pi.single j 1)) =
      if i = j then 1 else 0 at hA
    simp_rw [hA]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [PiLp.inner_apply]
    change (∑ i : Fin n, inner ℝ ((A x) i) ((A y) i)) = _
    simp only [Real.inner_apply]⟩
  have hi : Intertwines ((Riem g).val p) ((Riem (euclideanMetric n)).val q) I.val := by
    intro x y z
    simp only [hflat, euclidean_flat, LinearMap.zero_apply, map_zero]
  obtain ⟨_, ⟨K, _, _⟩, _⟩ := extension g (euclideanMetric n) hg
    (euclidean_lengthMetricComplete n) (parallel_of_flat g hflat)
    (parallel_of_flat _ (euclidean_flat n)) I hi
  exact ⟨K⟩

end GeoEleven.ParallelCurvatureIsometry
