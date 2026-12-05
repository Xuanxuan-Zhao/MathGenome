import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberStokesBoundaryGeometry
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberStokesBoundaryRaySmoothness
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.FiberStokesCenteredProductOrientation
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.EhresmannWithBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OutwardFirstOrientation
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberStokesBoundaryRaySmoothness
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.FiberStokesCenteredProductOrientation
/-! Geometry of the actual boundary restriction in D04.05. -/

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace Geo06.FiberStokesBoundaryGeometry

open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.MapData SmoothManifolds.BoundaryData
  SmoothManifolds.BoundaryRegularLevelData SmoothManifolds.MapClassData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
  SmoothManifolds.OrientationData SmoothManifolds.BoundaryOrientationData
open Specs.Geo06.FiberStokesBoundaryGeometry
open Specs.Geo06.VerticalBundle Specs.Geo06.OrientedFiberIntegral
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.OutwardFirstOrientation (OutwardVelocity)
open Set
open scoped SmoothManifolds.BoundaryConeData

open private smoothIntoBoundary from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OutwardFirstOrientation
open private smooth_comp from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EhresmannWithBoundary
open private atlasChart_compatible from MathGenome.Internal.SmoothManifoldCalculus.Geo06.TangentDerivations

universe u

section Boundary

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
  {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
  {D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S)}
  {hpD : IsSmoothMap D T (boundaryMap S p)}
  {VD : VerticalTangentBundle D T (boundaryMap S p) hpD}

/-- The differential of the boundary inclusion restricts to the kernels. -/
def boundaryVerticalInclusion (hD : IsNaturalBoundaryStructure S D)
    (x : intrinsicBoundary S) :
    verticalSpace D T (boundaryMap S p) hpD x →ₗ[ℝ] verticalSpace S T p hp x.val := by
  let J := differentialValue D S Subtype.val hD.1 x
  refine (J.comp (verticalSpace D T (boundaryMap S p) hpD x).subtype).codRestrict _ ?_
  intro w
  obtain ⟨h, hc⟩ := Geo06.TangentDifferential.differential_comp_eq
    D S T Subtype.val p hD.1 hp x
  change (differentialValue S T p hp x.val).comp J w.val = 0
  rw [← hc]
  exact w.property

@[simp]
theorem boundaryVerticalInclusion_apply (hD : IsNaturalBoundaryStructure S D)
    (x : intrinsicBoundary S) (w : verticalSpace D T (boundaryMap S p) hpD x) :
    ((boundaryVerticalInclusion (hp := hp) (hpD := hpD) hD x) w).val =
      differentialValue D S Subtype.val hD.1 x w.val := rfl

theorem boundary_vertical_inclusion_conditional : boundary_vertical_inclusionFullType.{u} := by
  intro m n a b E B _ _ S T p hp D hD hpD x
  exact ⟨boundaryVerticalInclusion (hpD := hpD) hD x, fun _ => rfl⟩

theorem boundary_fiber_submersion_conditional : boundary_fiber_submersionFullType.{u} := by
  intro m n a b E B _ _ S T p hp H
  obtain ⟨D, hD, hsub⟩ := H.boundary_submersion
  have hs : IsSmoothMap D T (boundaryMap S p) := smooth_comp hD.1 hp
  obtain ⟨D', hD'⟩ := SmoothManifolds.BoundaryRegularLevels.natural_boundary_exists D
  refine ⟨D, hD, hs, ⟨H.base_boundary, hsub, ⟨D', hD', ?_⟩, ?_⟩⟩
  · intro x
    exact ((eq_empty_iff_forall_notMem.mp
      (Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean D)) _ x.property).elim
  · intro K hK
    have hi := (Geo06.IntrinsicBoundary.isClosed_intrinsicBoundary S).isClosedEmbedding_subtypeVal
    exact hi.isCompact_preimage (H.proper K hK)


/-- Smoothness into the natural boundary is detected by the ambient inclusion. -/
theorem smoothIntoNaturalBoundary
    {d k : ℕ} {c l : ModelKind} {X M : Type u} [TopologicalSpace X] [TopologicalSpace M]
    (Q : SmoothManifold d c X) (R : SmoothManifold k l M)
    (F : SmoothManifold (k - 1) .euclidean (intrinsicBoundary R))
    (hF : IsNaturalBoundaryStructure R F) (f : X → intrinsicBoundary R)
    (hf : IsSmoothMap Q R (Subtype.val ∘ f)) : IsSmoothMap Q F f := by
  cases k with
  | zero =>
    intro x
    exact ((eq_empty_iff_forall_notMem.mp
      (Geo06.IntrinsicBoundary.intrinsicBoundary_zero R)) _ (f x).property).elim
  | succ k => exact smoothIntoBoundary Q R F hF f hf

theorem boundaryFiberHomeomorph_smooth (hD : IsNaturalBoundaryStructure S D)
    {y : B} (G : FiberGeometry V y) (GD : FiberGeometry VD y)
    (F : SmoothManifold ((m - n) - 1) .euclidean (intrinsicBoundary G.manifold))
    (hF : IsNaturalBoundaryStructure G.manifold F) :
    IsSmoothMap GD.manifold F (boundaryFiberHomeomorph G) ∧
      IsSmoothMap F GD.manifold (boundaryFiberHomeomorph G).symm := by
  refine ⟨smoothIntoNaturalBoundary GD.manifold G.manifold F hF _ ?_, ?_⟩
  · exact (G.smoothness GD.manifold _).mpr
      (smooth_comp (f := Subtype.val) (g := Subtype.val) GD.tangent.inclusion_smooth hD.1)
  · exact (GD.smoothness F _).mpr
      (smoothIntoNaturalBoundary F S D hD _
        (smooth_comp (f := Subtype.val) (g := Subtype.val) hF.1 G.tangent.inclusion_smooth))

theorem boundaryFiberHomeomorph_tangent (hD : IsNaturalBoundaryStructure S D)
    {y : B} (G : FiberGeometry V y) (GD : FiberGeometry VD y)
    (F : SmoothManifold ((m - n) - 1) .euclidean (intrinsicBoundary G.manifold))
    (hF : IsNaturalBoundaryStructure G.manifold F)
    (h : IsSmoothMap GD.manifold F (boundaryFiberHomeomorph G))
    (x : fiber (boundaryMap S p) y) (w : TangentSpace GD.manifold x) :
    (G.tangent.equiv (boundaryFiberHomeomorph G x).val
      (differentialValue F G.manifold Subtype.val hF.1 (boundaryFiberHomeomorph G x)
        (differentialValue GD.manifold F (boundaryFiberHomeomorph G) h x w))).val =
    differentialValue D S Subtype.val hD.1 x.val (GD.tangent.equiv x w).val := by
  let e := boundaryFiberHomeomorph G
  let j : fiber (boundaryMap S p) y → intrinsicBoundary S := Subtype.val
  let i : intrinsicBoundary G.manifold → fiber p y := Subtype.val
  let k : fiber p y → E := Subtype.val
  let d : intrinsicBoundary S → E := Subtype.val
  obtain ⟨h₁, c₁⟩ := Geo06.TangentDifferential.differential_comp_eq
    GD.manifold F G.manifold e i h hF.1 x
  obtain ⟨h₂, c₂⟩ := Geo06.TangentDifferential.differential_comp_eq
    GD.manifold G.manifold S (i ∘ e) k h₁ G.tangent.inclusion_smooth x
  obtain ⟨h₃, c₃⟩ := Geo06.TangentDifferential.differential_comp_eq
    GD.manifold D S j d GD.tangent.inclusion_smooth hD.1 x
  rw [G.tangent.equiv_eq, GD.tangent.equiv_eq]
  change differentialValue G.manifold S k G.tangent.inclusion_smooth (i (e x))
      ((differentialValue F G.manifold i hF.1 (e x)).comp
        (differentialValue GD.manifold F e h x) w) =
    (differentialValue D S d hD.1 (j x)).comp
      (differentialValue GD.manifold D j GD.tangent.inclusion_smooth x) w
  rw [← c₁, ← c₃]
  exact (LinearMap.congr_fun c₂ w).symm

theorem boundary_fiber_identification_conditional : boundary_fiber_identificationFullType.{u} := by
  intro m n a b E B _ _ S T p hp V D hpD VD hD y G GD F hF
  obtain ⟨h, hInv⟩ := boundaryFiberHomeomorph_smooth hD G GD F hF
  exact ⟨h, hInv, boundaryFiberHomeomorph_tangent hD G GD F hF h⟩

/-- The canonical subspace identification in the two orders of restriction. -/
def boundaryFiberHomeomorph_conditional : boundaryFiberHomeomorphType.{u} :=
  @boundaryFiberHomeomorphValue

end Boundary

open SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
  SmoothManifolds.ConstantRankData Bundle
open private tangent_map_smooth smooth_factor_through_inclusion from MathGenome.Internal.SmoothManifoldCalculus.Geo06.VerticalBundle

section BoundaryBundle
variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
  {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
  {D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S)}
  {hpD : IsSmoothMap D T (boundaryMap S p)}
  {VD : VerticalTangentBundle D T (boundaryMap S p) hpD}

set_option maxHeartbeats 1700000 in
theorem boundaryVerticalInclusion_smooth (hD : IsNaturalBoundaryStructure S D) :
    letI := V.space.topology
    letI := VD.space.topology
    ∃ P : PullbackBundle V.space.bundle D Subtype.val,
      letI := P.space.topology
      IsSmoothMap VD.space.bundle.totalManifold P.space.bundle.totalManifold
        (fun q => ⟨q.proj, boundaryVerticalInclusion (hp := hp) (hpD := hpD) hD q.proj q.snd⟩) := by
  letI := V.space.topology
  letI := VD.space.topology
  letI := V.source.realization.space.topology
  letI := VD.source.realization.space.topology
  let A := VD.space.bundle
  let C := V.source.realization.space.bundle
  let j : intrinsicBoundary S → E := Subtype.val
  obtain ⟨P⟩ := Geo06.SmoothBundleOperations.exists_pullback V.space.bundle D j hD.1
  obtain ⟨Q⟩ := Geo06.SmoothBundleOperations.exists_pullback C D j hD.1
  letI := P.space.topology
  letI := Q.space.topology
  let I : SmoothBundleMorphism P.space.bundle Q.space.bundle := by
    refine ⟨fun x => V.inclusion.linearMap x.val, ?_⟩
    exact SmoothManifolds.BundleOperations.pullback_smooth_lift C Q P.space.bundle.totalManifold
      TotalSpace.proj (fun q => V.inclusion.linearMap q.proj.val q.snd)
      P.space.bundle.projection_smooth (smooth_comp P.canonical_smooth V.inclusion.smooth)
  let J : SmoothBundleMorphism A Q.space.bundle := by
    refine ⟨fun x => (differentialValue D S j hD.1 x).comp (VD.inclusion.linearMap x), ?_⟩
    exact SmoothManifolds.BundleOperations.pullback_smooth_lift C Q A.totalManifold
      TotalSpace.proj (fun q => differentialValue D S j hD.1 q.proj
        (VD.inclusion.linearMap q.proj q.snd)) A.projection_smooth
      (smooth_comp VD.inclusion.smooth (tangent_map_smooth VD.source.realization
        V.source.realization j hD.1))
  refine ⟨P, smooth_factor_through_inclusion A P.space.bundle Q.space.bundle I J ?_ _ ?_⟩
  · intro x
    exact (V.exact x.val).1
  · intro x v
    change V.inclusion.linearMap x.val (boundaryVerticalInclusion (hp := hp) hD x v) =
      differentialValue D S j hD.1 x (VD.inclusion.linearMap x v)
    rw [V.inclusion_eq, VD.inclusion_eq]
    rfl

end BoundaryBundle


section BoundaryExistence

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
  {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}

include hp in
theorem boundary_vertical_bundle_exists (H : IsFiberSubmersion S T p) :
    ∃ (D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S))
      (_hD : IsNaturalBoundaryStructure S D) (hpD : IsSmoothMap D T (boundaryMap S p))
      (_VD : VerticalTangentBundle D T (boundaryMap S p) hpD),
      IsFiberSubmersion D T (boundaryMap S p) := by
  obtain ⟨D, hD, hpD, HD⟩ :=
    boundary_fiber_submersion_conditional (S := S) (T := T) (p := p) hp H
  obtain ⟨VD⟩ := Geo06.VerticalBundle.exists_verticalBundle D T (boundaryMap S p)
    HD.base_boundary hpD HD.submersion
  exact ⟨D, hD, hpD, VD, HD⟩

theorem oriented_boundary_exists_of_empty (o : VerticalOrientation V) (hr : 0 < m - n)
    (H : IsFiberSubmersion S T p) (hEmpty : intrinsicBoundary S = ∅) :
    ∃ (D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S))
      (hD : IsNaturalBoundaryStructure S D) (hpD : IsSmoothMap D T (boundaryMap S p))
      (VD : VerticalTangentBundle D T (boundaryMap S p) hpD)
      (oD : VerticalOrientation VD),
      IsFiberSubmersion D T (boundaryMap S p) ∧ IsInducedVerticalOrientation o hD oD hr := by
  obtain ⟨D, hD, hpD, VD, HD⟩ := boundary_vertical_bundle_exists (hp := hp) H
  have he (x : intrinsicBoundary S) : False := (eq_empty_iff_forall_notMem.mp hEmpty) _ x.property
  let oD : VerticalOrientation VD := ⟨fun x => (he x).elim, by
    intro i
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    exact (he x.val).elim⟩
  exact ⟨D, hD, hpD, VD, oD, HD, fun x => (he x).elim⟩

end BoundaryExistence

/-- In a boundary chart the strict outward velocities have negative normal coordinate. -/
theorem outwardVelocity_iff_isOutward
    {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    (R : SmoothManifold (n + 1) a X) (x : intrinsicBoundary R) (v : TangentSpace R x.val) :
    OutwardVelocity R x.val v ↔ IsOutward R x v := by
  cases a with
  | euclidean =>
    exact ((eq_empty_iff_forall_notMem.mp
      (Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean R)) _ x.property).elim
  | halfSpace =>
    change (¬ ∃ c : ℝ → X, CurveRepresentsDerivation R x.val .forward c v) ↔ IsInward R x (-v)
    have test (c : ModelChart (n + 1) .halfSpace X) (hc : c ∈ R.smoothStructure.val)
        (hx : x.val ∈ c.source) (A : TangentSpace R x.val ≃ₗ[ℝ] Euclidean (n + 1))
        (hA : IsChartCoordinates R x.val c A) :
        (¬ ∃ f : ℝ → X, CurveRepresentsDerivation R x.val .forward f v) ↔
          0 < A (-v) (Fin.last n) := by
      rw [Geo06.BoundaryVelocityCones.boundary_curve_cones R x c
        (atlasChart_compatible R x.val c hc hx) A hA .forward v]
      rw [map_neg]
      exact not_le.trans (neg_pos).symm
    constructor
    · intro hv
      obtain ⟨c, hc, hx⟩ := R.smoothStructure.property.1.1 x.val
      obtain ⟨coords, _, A, hg, he, _, _⟩ :=
        Geo06.TangentDerivations.coordinate_tangent_model R x.val c hc hx
      have hA : IsChartCoordinates R x.val c A := ⟨coords, hg, he⟩
      exact ⟨c, hc, hx, A, hA, (test c hc hx A hA).mp hv⟩
    · rintro ⟨c, hc, hx, A, hA, hpos⟩
      exact (test c hc hx A hA).mpr hpos


open SmoothManifolds.OrientationProductData (determinantMap)
open SmoothManifolds.BoundaryOrientations
  (positive_map_iff coe_castExterior coe_normalWedge exteriorMap_comp_apply)

private theorem exists_outward_velocity
    {r : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    (R : SmoothManifold r a X) (hr : 0 < r) (x : intrinsicBoundary R) :
    ∃ v : TangentSpace R x.val, OutwardVelocity R x.val v := by
  cases r with
  | zero => omega
  | succ r =>
    obtain ⟨c, hc, hx⟩ := R.smoothStructure.property.1.1 x.val
    obtain ⟨coords, _, A, hg, he, _, _⟩ :=
      Geo06.TangentDerivations.coordinate_tangent_model R x.val c hc hx
    let v := A.symm (fun _ => (-1 : ℝ))
    refine ⟨v, (outwardVelocity_iff_isOutward R x v).mpr ⟨c, hc, hx, A,
      ⟨coords, hg, he⟩, ?_⟩⟩
    simp [v]

private theorem natural_boundary_has_face_orientation
    {r : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    (R : SmoothManifold r a X) (hr : 0 < r)
    (F : SmoothManifold (r - 1) .euclidean (intrinsicBoundary R))
    (hF : IsNaturalBoundaryStructure R F) (q : Orientation R) :
    ∃ qF : Orientation F,
      IsFaceOrientation (show (r - 1) + 1 = r by omega)
        R F Subtype.val (fun x => OutwardVelocity R x.val) q qF.val := by
  cases r with
  | zero => omega
  | succ r =>
    obtain ⟨qF, hqF, _⟩ :=
      (Geo06.OutwardFirstOrientation.boundary_orientation R q).2 F ⟨hF.1, hF.2⟩
    refine ⟨qF, ?_⟩
    intro x L hL v hv η
    exact hqF.1 x L hL v ((outwardVelocity_iff_isOutward R x v).mp hv) η

section Orientation

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
  {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
  {D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S)}
  {hpD : IsSmoothMap D T (boundaryMap S p)}
  {VD : VerticalTangentBundle D T (boundaryMap S p) hpD}

set_option maxHeartbeats 1800000 in
theorem boundary_fiber_orientation_conditional : boundary_fiber_orientationFullType.{u} := by
  intro m n a b E B _ _ S T p hp V D hpD VD o hr hD oD hInd y G GD F hF
  let q : Orientation G.manifold := ⟨fiberRay G o,
    Geo06.OrientedFiberIntegral.fiber_ray_continuous G o⟩
  obtain ⟨qF, hqF⟩ :=
    @natural_boundary_has_face_orientation (m - n) a (fiber p y) _ G.manifold hr F hF q
  have h := (@boundaryFiberHomeomorph_smooth m n a b E B _ _ S T p hp V D hpD VD
    hD y G GD F hF).1
  refine ⟨q, qF, h, rfl, hqF, ?_⟩
  intro x η
  rcases x with ⟨z, hz⟩
  change p z.val = y at hz
  unfold IsInducedVerticalOrientation at hInd
  obtain ⟨L, hL, hnorm⟩ := hInd z
  subst y
  let x : fiber (boundaryMap S p) (p z.val) := ⟨z, rfl⟩
  let e := boundaryFiberHomeomorph G
  let I := differentialValue F G.manifold Subtype.val hF.1 (e x)
  let J := differentialValue GD.manifold F e h x
  let A := G.tangent.equiv (e x).val
  let C := GD.tangent.equiv x
  have heq : A.toLinearMap.comp (I.comp J) = L.comp C.toLinearMap := by
    apply LinearMap.ext
    intro w
    apply Subtype.ext
    exact (boundaryFiberHomeomorph_tangent hD G GD F hF h x w).trans (hL (C w)).symm
  obtain ⟨v, hv⟩ := exists_outward_velocity G.manifold hr (e x)
  have hη := hnorm G v hv (exteriorEquiv (m - 1 - n) C η)
  unfold IsFaceOrientation at hqF
  have hη' := hqF (e x) I (Geo06.TangentDifferential.differential_spec
    F G.manifold Subtype.val hF.1 (e x)) v hv
    (castExterior (show m - 1 - n = m - n - 1 by omega)
      (exteriorPower.map (m - 1 - n) J η))
  let ζ := castExterior (show m - 1 - n = m - n - 1 by omega)
    (exteriorPower.map (m - 1 - n) J η)
  let ξ := castExterior (show (m - n - 1) + 1 = m - n by omega) (normalWedge I v ζ)
  let ξ' := castExterior (show (m - 1 - n) + 1 = m - n by omega)
    (normalWedge L (A v) (exteriorEquiv (m - 1 - n) C η))
  have hcompose :
      normalWedge (L.comp C.toLinearMap) (A v) η =
      normalWedge L (A v) (exteriorEquiv (m - 1 - n) C η) :=
    (SmoothManifolds.BoundaryOrientations.normalWedge_source_equiv
      L C.symm (A v) η).symm
  let hdeg : (m - 1 - n) + 1 = m - n := by omega
  have hmapBeforeCompose : exteriorEquiv (m - n) A ξ =
      castExterior hdeg (normalWedge (L.comp C.toLinearMap) (A v) η) := by
    apply Subtype.ext
    change (exteriorPower.map (m - n) A.toLinearMap ξ).val = _
    simp only [ξ, ζ, exteriorPower.coe_map, coe_castExterior, coe_normalWedge, map_mul,
      ExteriorAlgebra.map_apply_ι, exteriorMap_comp_apply]
    exact (congrArg (fun M => ExteriorAlgebra.ι ℝ (A v) * ExteriorAlgebra.map M η.val) heq).trans
      (coe_normalWedge (L.comp C.toLinearMap) (A v) η).symm
  have hmap : exteriorEquiv (m - n) A ξ = ξ' :=
    hmapBeforeCompose.trans (congrArg (castExterior hdeg) hcompose)
  have hleft :
      IsPositive (fiberRay GD oD x) η ↔
        IsPositive (oD.val z) (exteriorEquiv (m - 1 - n) C η) := by
    change IsPositive (Module.Ray.map (determinantMap (m - 1 - n) C.symm) (oD.val z)) η ↔
      IsPositive (oD.val z) (determinantMap (m - 1 - n) C η)
    simpa only [SmoothManifolds.OrientationProducts.determinantMap_symm_apply_apply] using
      (positive_map_iff (determinantMap (m - 1 - n) C.symm) (oD.val z)
        (determinantMap (m - 1 - n) C η))
  have hrightPre : IsPositive (q.val (e x).val) ξ ↔
      IsPositive (o.val z.val) (exteriorEquiv (m - n) A ξ) := by
    change IsPositive (Module.Ray.map (determinantMap (m - n) A.symm) (o.val z.val)) ξ ↔
      IsPositive (o.val z.val) (determinantMap (m - n) A ξ)
    let ρ := o.val z.val
    let R := Module.Ray.map (determinantMap (m - n) A.symm) ρ
    have hcancel :=
      SmoothManifolds.OrientationProducts.determinantMap_symm_apply_apply (m - n) A ξ
    exact (iff_of_eq (congrArg (IsPositive R) hcancel)).symm.trans
      (positive_map_iff (determinantMap (m - n) A.symm) ρ (determinantMap (m - n) A ξ))
  have hright := hrightPre.trans (iff_of_eq (congrArg (IsPositive (o.val z.val)) hmap))
  exact hleft.trans (hη.trans ((hη'.trans hright).symm))

end Orientation



open SmoothManifolds.CornerOrientationData (coordinateVolume)
open SmoothManifolds.BoundaryOrientations
  (normalWedge_add normalWedge_smul normalWedge_tangent positive_smul_iff)
open private normalWedgeMap from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.Boundary

private theorem normalWedge_basis {X Y : Type u} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {d : ℕ}
    (L : X →ₗ[ℝ] Y) (v : Y) (w : Fin d → X) :
    normalWedge L v (exteriorPower.ιMulti ℝ d w) =
      exteriorPower.ιMulti ℝ (d + 1) (Fin.cons v (L ∘ w)) := by
  apply Subtype.ext
  simp [coe_normalWedge, exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.map_apply_ιMulti]
  rfl

private theorem exterior_basis_ne_zero {Y : Type u} [AddCommGroup Y] [Module ℝ Y]
    {d : ℕ} {w : Fin d → Y} (hw : LinearIndependent ℝ w) :
    exteriorPower.ιMulti ℝ d w ≠ 0 := by
  let b := Pi.basisFun ℝ (Fin d)
  let L := b.constr ℝ w
  have hL : Function.Injective L := b.injective_constr_of_linearIndependent hw
  have hh : L ∘ b = w := funext fun i => b.constr_basis ℝ w i
  have hmap := (exteriorPower.map_injective_field (n := d) hL).ne
    (SmoothManifolds.CornerFaceOrientations.coordinateVolume_ne_zero d)
  rw [map_zero] at hmap
  change exteriorPower.map d L (exteriorPower.ιMulti ℝ d b) ≠ 0 at hmap
  rwa [exteriorPower.map_apply_ιMulti, hh] at hmap

private theorem normalWedge_bijective
    {X Y : Type u} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y] {d : ℕ}
    (hx : Module.finrank ℝ X = d) (hy : Module.finrank ℝ Y = d + 1)
    (L : X →ₗ[ℝ] Y) (hL : Function.Injective L) (v : Y) (hv : v ∉ LinearMap.range L) :
    Function.Bijective (normalWedgeMap (n := d) L v) := by
  let b := (Module.finBasis ℝ X).reindex (finCongr hx)
  have hw : LinearIndependent ℝ (Fin.cons v (L ∘ b)) := by
    apply linearIndependent_finCons.mpr
    refine ⟨b.linearIndependent.map' L (LinearMap.ker_eq_bot.mpr hL), ?_⟩
    exact fun h => hv (Submodule.span_le.mpr
      (by rintro _ ⟨i, rfl⟩; exact ⟨b i, rfl⟩) h)
  let A := normalWedgeMap (n := d) L v
  have hA : A (exteriorPower.ιMulti ℝ d b) ≠ 0 := by
    change normalWedge L v _ ≠ 0
    rw [normalWedge_basis]
    exact exterior_basis_ne_zero hw
  have h1 : Module.finrank ℝ (⋀[ℝ]^d X) = 1 := by simp [exteriorPower.finrank_eq, hx]
  have h2 : Module.finrank ℝ (⋀[ℝ]^(d+1) Y) = 1 := by simp [exteriorPower.finrank_eq, hy]
  have hinj : Function.Injective A := by
    let ξ := exteriorPower.ιMulti ℝ d b
    have hξ : ξ ≠ 0 := fun h => hA (by change A ξ = 0; rw [h, map_zero])
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx'
    obtain ⟨s, rfl⟩ := (finrank_eq_one_iff_of_nonzero' ξ hξ).mp h1 x
    rw [map_smul] at hx'
    exact (smul_eq_zero.mp hx').resolve_right hA ▸ zero_smul ℝ ξ
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (h1.trans h2.symm)).mp hinj⟩

private theorem normalWedge_positive_rescale
    {X Y : Type u} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] {d : ℕ}
    (hx : Module.finrank ℝ X = d)
    (L : X →ₗ[ℝ] Y) (N : Y →ₗ[ℝ] ℝ)
    (hL : ∀ w, w ∈ LinearMap.range L ↔ N w = 0)
    (v w : Y) (hv : N v < 0) (hw : N w < 0) (η : ⋀[ℝ]^d X) :
    ∃ s : ℝ, 0 < s ∧ normalWedge L w η = s • normalWedge L v η := by
  let s := N w / N v
  have hs : 0 < s := div_pos_of_neg_of_neg hw hv
  have hk : N (w - s • v) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, show s = N w / N v from rfl,
      div_mul_cancel₀ _ hv.ne, sub_self]
  obtain ⟨z, hz⟩ := (hL _).mpr hk
  have hsum : w = s • v + L z := by rw [hz]; abel
  refine ⟨s, hs, ?_⟩
  conv_lhs => rw [hsum]
  rw [normalWedge_add, normalWedge_tangent hx, add_zero, normalWedge_smul]



private theorem boundary_velocity_tests
    {r : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    (R : SmoothManifold r a X)
    (F : SmoothManifold (r - 1) .euclidean (intrinsicBoundary R))
    (hF : IsNaturalBoundaryStructure R F) (x : intrinsicBoundary R) :
    (∀ v : TangentSpace R x.val, OutwardVelocity R x.val v →
      ∃ c : ℝ → X, CurveRepresentsDerivation R x.val .forward c (-v)) ∧
    (∀ w : TangentSpace F x, ∃ c : ℝ → X, CurveRepresentsDerivation R x.val .forward c
      (differentialValue F R Subtype.val hF.1 x w)) := by
  cases r with
  | zero =>
    exact ((eq_empty_iff_forall_notMem.mp
      (SmoothManifolds.intrinsicBoundary_zero R)) _ x.property).elim
  | succ r =>
    cases a with
    | euclidean =>
      exact ((eq_empty_iff_forall_notMem.mp
        (Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean R)) _ x.property).elim
    | halfSpace =>
      obtain ⟨e, he, hx⟩ := R.smoothStructure.property.1.1 x.val
      obtain ⟨coords, _, A, hg, heval, _, _⟩ :=
        Geo06.TangentDerivations.coordinate_tangent_model R x.val e he hx
      have hA : IsChartCoordinates R x.val e A := ⟨coords, hg, heval⟩
      have test := fun v => Geo06.BoundaryVelocityCones.boundary_curve_cones R x e
        (atlasChart_compatible R x.val e he hx) A hA .forward v
      constructor
      · intro v hv
        have hn : A v (Fin.last r) < 0 := lt_of_not_ge fun h => hv ((test v).mpr h)
        apply (test (-v)).mpr
        change 0 ≤ A (-v) (Fin.last r)
        simpa only [map_neg, Pi.neg_apply, neg_nonneg] using hn.le
      · intro w
        let J := differentialValue F R Subtype.val hF.1 x
        have h := SmoothManifolds.boundary_inclusion_image R F hF x e he hx J
          (Geo06.TangentDifferential.differential_spec F R Subtype.val hF.1 x) A hA
        apply (test (J w)).mpr
        change 0 ≤ A (J w) (Fin.last r)
        rw [(h.2 (J w)).mp ⟨w, rfl⟩]

section Normal

variable {m n : ℕ} {b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold (m + 1) .halfSpace E} {T : SmoothManifold n b B} {p : E → B}
  {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
  {D : SmoothManifold ((m + 1) - 1) .euclidean (intrinsicBoundary S)}
  {hpD : IsSmoothMap D T (boundaryMap S p)}
  {VD : VerticalTangentBundle D T (boundaryMap S p) hpD}

variable (hD : IsNaturalBoundaryStructure S D)

private theorem boundaryVerticalInclusion_range
    (x : intrinsicBoundary S) (c : ModelChart (m+1) .halfSpace E)
    (hc : c ∈ S.smoothStructure.val) (hx : x.val ∈ c.source)
    (A : TangentSpace S x.val ≃ₗ[ℝ] Euclidean (m+1))
    (hA : IsChartCoordinates S x.val c A) :
    let L := boundaryVerticalInclusion (hp := hp) (hpD := hpD) hD x
    Function.Injective L ∧ ∀ w, w ∈ LinearMap.range L ↔ A w.val (Fin.last m) = 0 := by
  let J := differentialValue D S Subtype.val hD.1 x
  have hJ := SmoothManifolds.boundary_inclusion_image S D hD x c hc hx J
    (Geo06.TangentDifferential.differential_spec D S Subtype.val hD.1 x) A hA
  refine ⟨?_, fun w => ?_⟩
  · intro v w h
    exact Subtype.ext (hJ.1 (congrArg Subtype.val h))
  · constructor
    · rintro ⟨z, rfl⟩
      exact (hJ.2 _).mp ⟨z.val, rfl⟩
    · intro hz
      obtain ⟨z, hz⟩ := (hJ.2 w.val).mpr hz
      obtain ⟨hcomp, hchain⟩ := Geo06.TangentDifferential.differential_comp_eq
        D S T Subtype.val p hD.1 hp x
      have hk : z ∈ verticalSpace D T (boundaryMap S p) hpD x := by
        change differentialValue D T (p ∘ Subtype.val) hcomp x z = 0
        rw [hchain, LinearMap.comp_apply]
        exact hz ▸ w.property
      exact ⟨⟨z, hk⟩, Subtype.ext hz⟩

include hD in
private theorem exists_vertical_outward
    (hpD : IsSmoothMap D T (boundaryMap S p)) (hsub : IsSubmersion D T (boundaryMap S p))
    (x : intrinsicBoundary S) (c : ModelChart (m+1) .halfSpace E)
    (hc : c ∈ S.smoothStructure.val) (hx : x.val ∈ c.source)
    (A : TangentSpace S x.val ≃ₗ[ℝ] Euclidean (m+1))
    (hA : IsChartCoordinates S x.val c A) :
    ∃ w : verticalSpace S T p hp x.val, A w.val (Fin.last m) < 0 := by
  let ν := A.symm (fun _ => (-1 : ℝ))
  let L := differentialValue S T p hp x.val
  let J := differentialValue D S Subtype.val hD.1 x
  have hs := (Geo06.ManifoldMapClasses.smooth_tangent_invariants D T
    (boundaryMap S p) hpD x).2.2.mp (hsub x)
  obtain ⟨w, hw⟩ := hs (L ν)
  obtain ⟨hcomp, hchain⟩ := Geo06.TangentDifferential.differential_comp_eq
    D S T Subtype.val p hD.1 hp x
  have hw' : L (J w) = L ν := (LinearMap.congr_fun hchain w).symm.trans hw
  have hkey := SmoothManifolds.boundary_inclusion_image S D hD x c hc hx J
    (Geo06.TangentDifferential.differential_spec D S Subtype.val hD.1 x) A hA
  refine ⟨⟨ν - J w, ?_⟩, ?_⟩
  · change L (ν - J w) = 0
    rw [map_sub, hw', sub_self]
  · change A (ν - J w) (Fin.last m) < 0
    rw [map_sub, Pi.sub_apply, (hkey.2 _).mp ⟨w, rfl⟩, sub_zero]
    simp [ν]

include hD in
/-- The ordinary fiber cone is the restriction of the ambient cone to its kernel. -/
theorem fiber_outward_iff_coordinate
    (VD : VerticalTangentBundle D T (boundaryMap S p) hpD)
    (HD : IsFiberSubmersion D T (boundaryMap S p))
    (x : intrinsicBoundary S) (c : ModelChart (m+1) .halfSpace E)
    (hc : c ∈ S.smoothStructure.val) (hx : x.val ∈ c.source)
    (A : TangentSpace S x.val ≃ₗ[ℝ] Euclidean (m+1))
    (hA : IsChartCoordinates S x.val c A)
    (G : FiberGeometry V (p x.val)) (v : TangentSpace G.manifold (fiberBoundaryPoint G x rfl).val) :
    OutwardVelocity G.manifold (fiberBoundaryPoint G x rfl).val v ↔
      A (G.tangent.equiv (fiberBoundaryPoint G x rfl).val v).val (Fin.last m) < 0 := by
  let z := fiberBoundaryPoint G x rfl
  let j : fiber p (p x.val) → E := Subtype.val
  let hj := G.tangent.inclusion_smooth
  let J := differentialValue G.manifold S j hj z.val
  have hJ := Geo06.TangentDifferential.differential_spec G.manifold S j hj z.val
  have eqJ (w) : (G.tangent.equiv z.val w).val = J w := G.tangent.equiv_eq z.val w
  have cone := fun w => Geo06.BoundaryVelocityCones.boundary_curve_cones S x c
    (atlasChart_compatible S x.val c hc hx) A hA .forward w
  have test (w : TangentSpace G.manifold z.val) :
      (∃ t : ℝ → fiber p (p x.val), CurveRepresentsDerivation G.manifold z.val .forward t w) →
        0 ≤ A (J w) (Fin.last m) := by
    rintro ⟨f, hf⟩
    exact (cone (J w)).mp ⟨j ∘ f, Geo06.TangentDifferential.differential_curve
      G.manifold S j hj z.val J hJ .forward f w hf⟩
  change OutwardVelocity G.manifold z.val v ↔ _
  rw [eqJ]
  refine ⟨?_, fun hv hf => (not_lt_of_ge (test _ hf)) hv⟩
  intro hv
  obtain ⟨GD⟩ := Geo06.OrientedFiberIntegral.fiber_geometry hpD HD VD (p x.val)
  obtain ⟨F, hF⟩ :=
    SmoothManifolds.BoundaryRegularLevels.natural_boundary_exists G.manifold
  have hf := (boundaryFiberHomeomorph_smooth hD G GD F hF).1
  let x' : fiber (boundaryMap S p) (p x.val) := ⟨x, rfl⟩
  let e := boundaryFiberHomeomorph G
  let K := differentialValue F G.manifold Subtype.val hF.1 z
  let L := boundaryVerticalInclusion (hp := hp) (hpD := hpD) hD x
  have hmap (w : TangentSpace GD.manifold x') :
      G.tangent.equiv z.val (K (differentialValue GD.manifold F e hf x' w)) =
        L (GD.tangent.equiv x' w) :=
    Subtype.ext (boundaryFiberHomeomorph_tangent hD G GD F hF hf x' w)
  have hcones := boundary_velocity_tests G.manifold F hF z
  have hneg := hcones.1 v hv
  have hle : A (J v) (Fin.last m) ≤ 0 := by
    have h := test (-v) hneg
    change 0 ≤ A (J (-v)) (Fin.last m) at h
    have hjneg : J (-v) = -J v := map_neg J v
    have hcoord : A (J (-v)) (Fin.last m) = -(A (J v) (Fin.last m)) := by
      rw [hjneg]
      exact congrFun (map_neg A (J v)) (Fin.last m)
    rw [hcoord, neg_nonneg] at h
    exact h
  refine lt_of_le_of_ne hle ?_
  intro hzero
  obtain ⟨w, hw⟩ := ((boundaryVerticalInclusion_range (hpD := hpD) hD x c hc hx A hA).2
    (G.tangent.equiv z.val v)).mpr (by rw [eqJ]; exact hzero)
  let vD := (GD.tangent.equiv x').symm w
  have hvK : K (differentialValue GD.manifold F e hf x' vD) = v := by
    apply (G.tangent.equiv z.val).injective
    rw [hmap, LinearEquiv.apply_symm_apply, hw]
  exact hv (hvK ▸ hcones.2 (differentialValue GD.manifold F e hf x' vD))

end Normal
open SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData

private theorem vertical_dimension
    {m n : ℕ} {a b : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    {hp : IsSmoothMap S T p} (V : VerticalTangentBundle S T p hp) (x : E) :
    FiniteDimensional ℝ (verticalSpace S T p hp x) ∧
      Module.finrank ℝ (verticalSpace S T p hp x) = m - n := by
  letI := V.space.topology
  obtain ⟨i, hi⟩ := V.space.bundle.covers x
  let e := V.space.bundle.fiberCoordinates i x hi
  exact ⟨FiniteDimensional.of_injective e.toLinearMap e.injective,
    e.finrank_eq.trans (by simp)⟩

private theorem ray_for_normal {X Y : Type u}
    [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {d k : ℕ} (hk : d + 1 = k)
    (hX : Module.finrank ℝ X = d) (hY : Module.finrank ℝ Y = k)
    (J : X →ₗ[ℝ] Y) (hJ : Function.Injective J)
    (N : Y →ₗ[ℝ] ℝ) (hN : ∀ w, w ∈ LinearMap.range J ↔ N w = 0)
    (v : Y) (hv : N v < 0) (o : Module.Ray ℝ (⋀[ℝ]^k Y)) :
    ∃ ρ : Module.Ray ℝ (⋀[ℝ]^d X),
      ∀ w, N w < 0 → ∀ η, IsPositive ρ η ↔
        IsPositive o (castExterior hk (normalWedge J w η)) := by
  subst k
  let Q := LinearEquiv.ofBijective (normalWedgeMap J v)
    (normalWedge_bijective hX hY J hJ v (fun h => hv.ne ((hN v).mp h)))
  let ρ := (Module.Ray.map Q).symm o
  refine ⟨ρ, fun w hw η => ?_⟩
  have hη := (positive_map_iff Q ρ η).symm
  rw [show Module.Ray.map Q ρ = o from (Module.Ray.map Q).apply_symm_apply o] at hη
  obtain ⟨s, hs, heq⟩ := normalWedge_positive_rescale hX J N hN v w hv hw η
  change IsPositive ρ η ↔ IsPositive o (normalWedge J w η)
  rw [heq, positive_smul_iff _ _ hs]
  exact hη

section Pointwise
variable {m n : ℕ} {b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold (m + 1) .halfSpace E} {T : SmoothManifold n b B} {p : E → B}
  {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
  {D : SmoothManifold ((m + 1) - 1) .euclidean (intrinsicBoundary S)}
  {hpD : IsSmoothMap D T (boundaryMap S p)}
  {VD : VerticalTangentBundle D T (boundaryMap S p) hpD}

private abbrev BoundaryDetRay (x : intrinsicBoundary S) :=
  Module.Ray ℝ (⋀[ℝ]^((m + 1) - 1 - n) ↥(verticalSpace D T (boundaryMap S p) hpD x))

private def OutwardFirstAt (hD : IsNaturalBoundaryStructure S D)
    (o : VerticalOrientation V) (hr : 0 < (m + 1) - n)
    (x : intrinsicBoundary S) (ρ : BoundaryDetRay (hpD := hpD) x) : Prop :=
  ∀ (G : FiberGeometry V (p x.val))
    (v : TangentSpace G.manifold (fiberBoundaryPoint G x rfl).val),
    OutwardVelocity G.manifold (fiberBoundaryPoint G x rfl).val v →
    ∀ η : ⋀[ℝ]^((m + 1) - 1 - n) ↥(verticalSpace D T (boundaryMap S p) hpD x),
      IsPositive ρ η ↔ IsPositive (o.val x.val)
      (castExterior (show ((m + 1) - 1 - n) + 1 = (m + 1) - n by omega)
        (normalWedge (boundaryVerticalInclusion (hp := hp) (hpD := hpD) hD x)
          (G.tangent.equiv (fiberBoundaryPoint G x rfl).val v) η))

private theorem exists_outwardFirstAt (hD : IsNaturalBoundaryStructure S D)
    (VD : VerticalTangentBundle D T (boundaryMap S p) hpD)
    (HD : IsFiberSubmersion D T (boundaryMap S p)) (o : VerticalOrientation V)
    (hr : 0 < (m + 1) - n) (x : intrinsicBoundary S) :
    ∃ ρ : BoundaryDetRay (hpD := hpD) x, OutwardFirstAt hD o hr x ρ := by
  classical
  let K := verticalSpace S T p hp x.val
  let KD := verticalSpace D T (boundaryMap S p) hpD x
  let L : KD →ₗ[ℝ] K := boundaryVerticalInclusion (hp := hp) (hpD := hpD) hD x
  let d := (m + 1) - 1 - n
  let k := (m + 1) - n
  have hd : d + 1 = k := by dsimp [d, k]; omega
  obtain ⟨c, hc, hx⟩ := S.smoothStructure.property.1.1 x.val
  obtain ⟨coord, _, A, hg, he, _, _⟩ :=
    Geo06.TangentDerivations.coordinate_tangent_model S x.val c hc hx
  have hA : IsChartCoordinates S x.val c A := ⟨coord, hg, he⟩
  let N : K →ₗ[ℝ] ℝ := (LinearMap.proj (Fin.last m)).comp
    (A.toLinearMap.comp K.subtype)
  have hL : Function.Injective L ∧ ∀ w, w ∈ LinearMap.range L ↔ N w = 0 :=
    boundaryVerticalInclusion_range (hpD := hpD) hD x c hc hx A hA
  obtain ⟨v, hv⟩ := exists_vertical_outward hD hpD HD.submersion x c hc hx A hA
  have hdim := vertical_dimension V x.val
  have hdimD := vertical_dimension VD x
  letI : FiniteDimensional ℝ K := hdim.1
  letI : FiniteDimensional ℝ KD := hdimD.1
  obtain ⟨ρ, hρ⟩ := ray_for_normal hd hdimD.2 hdim.2 L hL.1 N hL.2 v hv (o.val x.val)
  refine ⟨ρ, fun G w hw η => ?_⟩
  let w' := G.tangent.equiv (fiberBoundaryPoint G x rfl).val w
  have hneg : N w' < 0 := (fiber_outward_iff_coordinate hD VD HD x c hc hx A hA G w).mp hw
  exact hρ w' hneg η

end Pointwise

open SmoothManifolds.ConstantRankData
open Specs.Geo06.FiberStokesBoundaryRaySmoothness (boundary_ray_smoothType)

set_option maxHeartbeats 1800000 in
theorem oriented_boundary_exists_conditional (raySmooth : boundary_ray_smoothType.{u}) :
    oriented_boundary_existsFullType.{u} := by
  classical
  intro m n a b E B _ _ S T p hp V o hr _ H
  cases a with
  | euclidean =>
    exact oriented_boundary_exists_of_empty o hr H
      (Geo06.IntrinsicBoundary.intrinsicBoundary_euclidean S)
  | halfSpace =>
    cases m with
    | zero => omega
    | succ m =>
      have boundaryBundle := @boundary_vertical_bundle_exists (m + 1) n .halfSpace b E B
        _ _ S T p hp H
      obtain ⟨D, hD, hpD, VD, HD⟩ := boundaryBundle
      choose ρ hρ using fun x => exists_outwardFirstAt hD VD HD o hr x
      letI := V.space.topology
      letI := VD.space.topology
      have smoothInclusion := @boundaryVerticalInclusion_smooth (m + 1) n .halfSpace b E B
        _ _ S T p hp V D hpD VD hD
      obtain ⟨P, hP⟩ := smoothInclusion
      letI := P.space.topology
      let J : SmoothBundleMorphism VD.space.bundle P.space.bundle :=
        ⟨boundaryVerticalInclusion (hp := hp) (hpD := hpD) hD, hP⟩
      unfold boundary_ray_smoothType at raySmooth
      have smoothRayFromChartTest := @raySmooth m n b E B _ _ S T p hp V D hpD VD hD o hr
        P J (fun _ _ => rfl) ρ
      have smoothRay := smoothRayFromChartTest (by
        intro x c hc hx A hA
        refine ⟨exists_vertical_outward hD hpD HD.submersion x c hc hx A hA, ?_⟩
        intro v hv η
        have fiberExists := @Geo06.OrientedFiberIntegral.fiber_geometry
          (m + 1) n .halfSpace b E B _ _ S T p hp H V (p x.val)
        obtain ⟨G⟩ := fiberExists
        let e := G.tangent.equiv (fiberBoundaryPoint G x rfl).val
        let w := e.symm v
        have hw_eq : e w = v := e.apply_symm_apply v
        have hw_coord : A (e w).val (Fin.last m) < 0 :=
          Eq.mpr (congrArg (fun q => A q.val (Fin.last m) < 0) hw_eq) hv
        have hw := (fiber_outward_iff_coordinate hD VD HD x c hc hx A hA G w).2 hw_coord
        let positiveWedge (q : verticalSpace S T p hp x.val) :=
          IsPositive (o.val x.val)
            (castExterior (show ((m + 1) - 1 - n) + 1 = (m + 1) - n by omega)
              (normalWedge (boundaryVerticalInclusion (hp := hp) (hpD := hpD) hD x) q η))
        have h : IsPositive (ρ x) η ↔ positiveWedge (e w) := hρ x G w hw η
        exact h.trans (iff_of_eq (congrArg positiveWedge hw_eq)))

      obtain ⟨oD, hoD⟩ := smoothRay
      refine ⟨D, hD, hpD, VD, oD, HD, ?_⟩
      intro x
      refine ⟨boundaryVerticalInclusion (hp := hp) (hpD := hpD) hD x, fun _ => rfl, ?_⟩
      change OutwardFirstAt hD o hr x (oD.val x)
      exact Eq.mpr (congrArg (fun rays => OutwardFirstAt hD o hr x (rays x)) hoD) (hρ x)

section ProductChart

open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open private smooth_open_inclusion smooth_const from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EhresmannWithBoundary
open private smooth_into_open from MathGenome.Internal.SmoothManifoldCalculus.Geo06.SubmersionCoordinateTransport

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
  {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
  {D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S)}
  {hpD : IsSmoothMap D T (boundaryMap S p)}
  {VD : VerticalTangentBundle D T (boundaryMap S p) hpD}

/-- Restrict an Ehresmann chart of pairs to the actual boundary submersion. -/
theorem restrict_trivialization_to_boundary
    (hD : IsNaturalBoundaryStructure S D)
    {y : B} (G : FiberGeometry V y) (GD : FiberGeometry VD y)
    {U : Set B} {_hU : IsOpen U} {hW : IsOpen (p ⁻¹' U)}
    {hWD : IsOpen (boundaryMap S p ⁻¹' U)}
    (U₀ : SmoothManifold n b U)
    (W₀ : SmoothManifold m a (p ⁻¹' U))
    (WD₀ : SmoothManifold (m - 1) .euclidean (boundaryMap S p ⁻¹' U))
    (hW₀ : W₀.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val (p ⁻¹' U) hW))
    (hWD₀ : WD₀.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas D.smoothStructure.val (boundaryMap S p ⁻¹' U) hWD))
    {k l : ModelKind}
    (P : SmoothManifold (n + (m - n)) k (U × fiber p y))
    (PD : SmoothManifold (n + (m - 1 - n)) l (U × fiber (boundaryMap S p) y))
    (hP : ProductMapProperty.{u,u,u} U₀ G.manifold P)
    (hPD : ProductMapProperty.{u,u,u} U₀ GD.manifold PD)
    (Φ : Diffeomorph P.smoothStructure.val W₀.smoothStructure.val)
    (hΦ : ∀ z, (Φ.toEquiv z).val ∈ intrinsicBoundary S ↔ z.2 ∈ intrinsicBoundary G.manifold) :
    ∃ ΦD : Diffeomorph PD.smoothStructure.val WD₀.smoothStructure.val,
      ∀ z : U × fiber (boundaryMap S p) y,
        (ΦD.toEquiv z).val.val =
          (Φ.toEquiv (z.1, (boundaryFiberHomeomorph G z.2).val)).val := by
  let e := boundaryFiberHomeomorph G
  obtain ⟨F, hF⟩ :=
    SmoothManifolds.BoundaryRegularLevels.natural_boundary_exists G.manifold
  have he := boundaryFiberHomeomorph_smooth hD G GD F hF
  let j (q : U × fiber (boundaryMap S p) y) : U × fiber p y := (q.1, (e q.2).val)
  let i (q : boundaryMap S p ⁻¹' U) : p ⁻¹' U := ⟨q.val.val, q.property⟩
  have hj : IsSmoothMap PD P j := (hP.2.2 PD j).mpr ⟨hPD.1,
    smooth_comp (f := Prod.snd) (g := Subtype.val ∘ e) hPD.2.1 (smooth_comp he.1 hF.1)⟩
  have hi : IsSmoothMap WD₀ W₀ i :=
    smooth_into_open hW₀ i
      (smooth_comp (f := fun x : boundaryMap S p ⁻¹' U => x.val)
        (g := fun x : intrinsicBoundary S => x.val)
        (smooth_open_inclusion hWD₀) hD.1)
  let f (q : U × fiber (boundaryMap S p) y) : boundaryMap S p ⁻¹' U :=
    ⟨⟨(Φ.toEquiv (j q)).val, (hΦ (j q)).mpr (e q.2).property⟩, (Φ.toEquiv (j q)).property⟩
  let g (x : boundaryMap S p ⁻¹' U) : U × fiber (boundaryMap S p) y :=
    let q := Φ.toEquiv.symm (i x)
    (q.1, e.symm ⟨q.2, (hΦ q).mp (by
      change (Φ.toEquiv (Φ.toEquiv.symm (i x))).val ∈ intrinsicBoundary S
      rw [Equiv.apply_symm_apply]
      exact x.val.property)⟩)
  have hfg (x) : f (g x) = x := by
    apply Subtype.ext
    apply Subtype.ext
    have hg : j (g x) = Φ.toEquiv.symm (i x) := by
      apply Prod.ext rfl
      exact congrArg Subtype.val (e.apply_symm_apply _)
    change (Φ.toEquiv (j (g x))).val = x.val.val
    rw [hg, Equiv.apply_symm_apply]
  have hgf (z) : g (f z) = z := by
    have hi' : i (f z) = Φ.toEquiv (j z) := rfl
    have hg' : Φ.toEquiv.symm (i (f z)) = j z := by rw [hi', Equiv.symm_apply_apply]
    apply Prod.ext
    · change (Φ.toEquiv.symm (i (f z))).1 = z.1
      exact congrArg (fun w : U × fiber p y => w.1) hg'
    · apply e.injective
      change e (e.symm _) = e z.2
      rw [e.apply_symm_apply]
      exact Subtype.ext (congrArg Prod.snd hg')
  have hf : IsSmoothMap PD WD₀ f := by
    apply smooth_into_open hWD₀
    apply smoothIntoNaturalBoundary PD S D hD
    have hmid : IsSmoothMap PD W₀ (Φ.toEquiv ∘ j) :=
      smooth_comp (f := j) (g := Φ.toEquiv) hj Φ.contDiff_toFun
    exact smooth_comp (f := Φ.toEquiv ∘ j)
      (g := fun w : p ⁻¹' U => w.val) hmid (smooth_open_inclusion hW₀)
  have hg : IsSmoothMap WD₀ PD g := by
    apply (hPD.2.2 WD₀ g).mpr
    have ht : IsSmoothMap WD₀ P (Φ.toEquiv.symm ∘ i) := smooth_comp hi Φ.contDiff_invFun
    refine ⟨smooth_comp (f := Φ.toEquiv.symm ∘ i) (g := Prod.fst) ht hP.1, ?_⟩
    apply smooth_comp (g := e.symm) _ he.2
    apply smoothIntoNaturalBoundary WD₀ G.manifold F hF
    exact smooth_comp (f := Φ.toEquiv.symm ∘ i) (g := Prod.snd) ht hP.2.1
  exact ⟨⟨⟨f, g, hgf, hfg⟩, hf, hg⟩, fun _ => rfl⟩

end ProductChart

private theorem restricted_chart_compatible
    {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X]
    {r : ℕ∞} {c e : ModelChart n a X} (hc : ContDiffCompatible r c e)
    {U : Set X} (hU : IsOpen U) :
    ContDiffCompatible r (c.restrOpen U hU) e := by
  let d := c.restrOpen U hU
  have hs : d.source ⊆ c.source := inter_subset_left
  have ht : d.target ⊆ c.target := by
    intro y hy
    have hx : c.symm y ∈ c.source := hs (d.map_target hy)
    have he : c (c.symm y) = y := d.right_inv hy
    exact he ▸ c.map_source hx
  have h1 : (d.symm.trans e).source ⊆ (c.symm.trans e).source :=
    fun _ hx => ⟨ht hx.1, hx.2⟩
  have h2 : (d.symm.trans e).target ⊆ (c.symm.trans e).target :=
    fun _ hx => ⟨hx.1, hs hx.2⟩
  constructor
  · intro y hy
    obtain ⟨V, hV, hyV, f, hf, hEq⟩ := hc.1 y (h1 hy)
    exact ⟨V, hV, hyV, f, hf, fun z hz hzV => hEq z (h1 hz) hzV⟩
  · intro y hy
    obtain ⟨V, hV, hyV, f, hf, hEq⟩ := hc.2 y (h2 hy)
    exact ⟨V, hV, hyV, f, hf, fun z hz hzV => hEq z (h2 hz) hzV⟩

private theorem connected_chart_inside
    {n : ℕ} {a : ModelKind} {X : Type u} [TopologicalSpace X] [LocallyConnectedSpace X]
    (S : SmoothManifold n a X) {U : Set X} (hU : IsOpen U) {y : X} (hy : y ∈ U) :
    ∃ c : ModelChart n a X, c ∈ S.smoothStructure.val ∧ y ∈ c.source ∧
      IsConnected c.source ∧ c.source ⊆ U := by
  obtain ⟨e, he, hey⟩ := S.smoothStructure.property.1.1 y
  let W := connectedComponentIn (e.source ∩ U) y
  have hW : IsOpen W := (e.open_source.inter hU).connectedComponentIn
  have hsub : W ⊆ e.source ∩ U := connectedComponentIn_subset _ _
  have hyW : y ∈ W := mem_connectedComponentIn ⟨hey, hy⟩
  have hconn : IsConnected W := isConnected_connectedComponentIn_iff.mpr ⟨hey, hy⟩
  let c := e.restrOpen W hW
  have hc : c.source = W := inter_eq_right.mpr (hsub.trans inter_subset_left)
  have hm : c ∈ maximalExtension (⊤ : ℕ∞) S.smoothStructure.val :=
    fun d hd => restricted_chart_compatible (S.smoothStructure.property.1.2 e he d hd) hW
  have heq := S.smoothStructure.property.2 _
    (SmoothManifolds.maximalExtension_isContDiffAtlas S.smoothStructure.property.1)
    (SmoothManifolds.subset_maximalExtension S.smoothStructure.property.1)
  exact ⟨c, heq ▸ hm, hc.symm ▸ hyW, hc.symm ▸ hconn, hc.symm ▸ hsub.trans inter_subset_right⟩


open SmoothManifolds.ProductData
open Specs.Geo06.EhresmannWithBoundary (HasLocalTrivialization)
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open private productMapProperty productMapProperty_changeFactors from MathGenome.Internal.SmoothManifoldCalculus.Geo06.OpenSubmanifoldsAndProducts
open private smooth_open_inclusion from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EhresmannWithBoundary
open private smooth_into_open from MathGenome.Internal.SmoothManifoldCalculus.Geo06.SubmersionCoordinateTransport

private theorem exists_left_boundaryless_product
    {m n : ℕ} {a b : ModelKind} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (P : SmoothManifold m a X) (Q : SmoothManifold n b Y) (hP : intrinsicBoundary P = ∅) :
    ∃ (k : ModelKind) (R : SmoothManifold (m+n) k (X × Y)), ProductMapProperty.{u,u,u} P Q R := by
  obtain ⟨E, hPE, hEP, C, R, _, hR⟩ := SmoothManifolds.exists_product_leftBoundaryless P Q hP
  have hQ := SmoothManifolds.manifoldContDiff_id _ _ Q.smoothStructure.property.1
  exact ⟨_, R, productMapProperty_changeFactors hPE hEP hQ hQ (productMapProperty E Q C R hR)⟩

private theorem shrink_product_trivialization
    {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
    (hp : IsSmoothMap S T p) (hT : intrinsicBoundary T = ∅) {y : B}
    (R : SmoothManifold (m - n) a (fiber p y))
    {U : Set B} {hU : IsOpen U} {hW : IsOpen (p ⁻¹' U)}
    (U₀ : SmoothManifold n b U) (W₀ : SmoothManifold m a (p ⁻¹' U))
    (hU₀ : U₀.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas T.smoothStructure.val U hU))
    (hW₀ : W₀.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val (p ⁻¹' U) hW))
    {k : ModelKind} (P : SmoothManifold (n + (m - n)) k (U × fiber p y))
    (hP : ProductMapProperty.{u,u,u} U₀ R P)
    (Φ : Diffeomorph P.smoothStructure.val W₀.smoothStructure.val)
    (hΦ : ∀ z, p (Φ.toEquiv z).val = z.1.val)
    (hcenter : ∀ z, z.1.val = y → (Φ.toEquiv z).val = z.2.val)
    (hface : ∀ z, (Φ.toEquiv z).val ∈ intrinsicBoundary S ↔ z.2 ∈ intrinsicBoundary R)
    {U' : Set B} (hU' : IsOpen U') (hsub : U' ⊆ U) :
    ∃ (hW' : IsOpen (p ⁻¹' U'))
      (U₁ : SmoothManifold n b U') (W₁ : SmoothManifold m a (p ⁻¹' U')),
    U₁.smoothStructure.val = maximalExtension (⊤ : ℕ∞) (openSubsetAtlas T.smoothStructure.val U' hU') ∧
    W₁.smoothStructure.val = maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val (p ⁻¹' U') hW') ∧
    ∃ (l : ModelKind) (P₁ : SmoothManifold (n + (m - n)) l (U' × fiber p y)),
      ProductMapProperty.{u,u,u} U₁ R P₁ ∧
      ∃ Ψ : Diffeomorph P₁.smoothStructure.val W₁.smoothStructure.val,
        (∀ z, p (Ψ.toEquiv z).val = z.1.val) ∧
        (∀ z, z.1.val = y → (Ψ.toEquiv z).val = z.2.val) ∧
        (∀ z, (Ψ.toEquiv z).val ∈ intrinsicBoundary S ↔ z.2 ∈ intrinsicBoundary R) := by
  have hW' : IsOpen (p ⁻¹' U') :=
    hU'.preimage (continuous_iff_continuousAt.mpr fun x => (hp x).1)
  obtain ⟨U₁, _, hU₁, hUinc, hUbd⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_openSubset_smoothManifold T U' hU'
  obtain ⟨W₁, _, hW₁, hWinc, _⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_openSubset_smoothManifold S (p ⁻¹' U') hW'
  have hU₁bd : intrinsicBoundary U₁ = ∅ := by rw [hUbd, hT, preimage_empty]
  obtain ⟨l, P₁, hP₁⟩ := exists_left_boundaryless_product U₁ R hU₁bd
  let i (q : U') : U := ⟨q.val, hsub q.property⟩
  let j (x : p ⁻¹' U') : p ⁻¹' U := ⟨x.val, hsub x.property⟩
  have hi : IsSmoothMap U₁ U₀ i := smooth_into_open hU₀ i hUinc
  have hj : IsSmoothMap W₁ W₀ j := smooth_into_open hW₀ j hWinc
  let t (q : U' × fiber p y) : U × fiber p y := (i q.1, q.2)
  have ht : IsSmoothMap P₁ P t := (hP.2.2 P₁ t).mpr
    ⟨smooth_comp (f := Prod.fst) (g := i) hP₁.1 hi, hP₁.2.1⟩
  let f (q : U' × fiber p y) : p ⁻¹' U' :=
    ⟨(Φ.toEquiv (t q)).val, by
      change p (Φ.toEquiv (t q)).val ∈ U'
      rw [hΦ]
      exact q.1.property⟩
  let g (x : p ⁻¹' U') : U' × fiber p y :=
    (⟨p x.val, x.property⟩, (Φ.toEquiv.symm (j x)).2)
  have hbase (x : p ⁻¹' U') : (Φ.toEquiv.symm (j x)).1.val = p x.val := by
    have h := hΦ (Φ.toEquiv.symm (j x))
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have hfg (x) : f (g x) = x := by
    have ht' : t (g x) = Φ.toEquiv.symm (j x) :=
      Prod.ext (Subtype.ext (hbase x).symm) rfl
    apply Subtype.ext
    change (Φ.toEquiv (t (g x))).val = x.val
    rw [ht', Equiv.apply_symm_apply]
  have hgf (z) : g (f z) = z := by
    have hj' : j (f z) = Φ.toEquiv (t z) := rfl
    apply Prod.ext
    · exact Subtype.ext (hΦ (t z))
    · change (Φ.toEquiv.symm (j (f z))).2 = z.2
      rw [hj', Equiv.symm_apply_apply]
  have hf : IsSmoothMap P₁ W₁ f := by
    apply smooth_into_open hW₁
    have hmid : IsSmoothMap P₁ W₀ (Φ.toEquiv ∘ t) :=
      smooth_comp (f := t) (g := Φ.toEquiv) ht Φ.contDiff_toFun
    exact smooth_comp (f := Φ.toEquiv ∘ t) (g := fun x : p ⁻¹' U => x.val) hmid
      (smooth_open_inclusion hW₀)
  have hg : IsSmoothMap W₁ P₁ g := by
    apply (hP₁.2.2 W₁ g).mpr
    have hmid : IsSmoothMap W₁ P (Φ.toEquiv.symm ∘ j) :=
      smooth_comp (f := j) (g := Φ.toEquiv.symm) hj Φ.contDiff_invFun
    refine ⟨smooth_into_open hU₁ _ (smooth_comp (f := Subtype.val) (g := p) hWinc hp),
      smooth_comp (f := Φ.toEquiv.symm ∘ j) (g := Prod.snd) hmid hP.2.1⟩
  exact ⟨hW', U₁, W₁, hU₁, hW₁, l, P₁, hP₁,
    ⟨⟨f, g, hgf, hfg⟩, hf, hg⟩, fun q => hΦ (t q),
    fun q hq => hcenter (t q) hq, fun q => hface (t q)⟩



open private local_trivialization from MathGenome.Internal.SmoothManifoldCalculus.Geo06.EhresmannWithBoundary
open Specs.Geo06.SubmersionCoordinateTransport (FiberMapProperty)

section ConnectedPair

variable {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B}
  {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
  {D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S)}
  {hpD : IsSmoothMap D T (boundaryMap S p)}
  {VD : VerticalTangentBundle D T (boundaryMap S p) hpD}

/-- The underlying chart of pairs over the source of an actual connected base chart. -/
theorem exists_connected_product_pair (H : IsFiberSubmersion S T p)
    (HD : IsFiberSubmersion D T (boundaryMap S p)) (hD : IsNaturalBoundaryStructure S D)
    {y : B} (G : FiberGeometry V y) (GD : FiberGeometry VD y) :
    ∃ (U : Set B) (hU : IsOpen U) (_hy : y ∈ U)
      (hW : IsOpen (p ⁻¹' U)) (hWD : IsOpen (boundaryMap S p ⁻¹' U))
      (U₀ : SmoothManifold n b U) (W₀ : SmoothManifold m a (p ⁻¹' U))
      (WD₀ : SmoothManifold (m - 1) .euclidean (boundaryMap S p ⁻¹' U)),
      IsConnected U ∧
      (∃ c : ModelChart n b B, c ∈ T.smoothStructure.val ∧ c.source = U) ∧
      U₀.smoothStructure.val = maximalExtension (⊤ : ℕ∞) (openSubsetAtlas T.smoothStructure.val U hU) ∧
      W₀.smoothStructure.val = maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val (p ⁻¹' U) hW) ∧
      WD₀.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
        (openSubsetAtlas D.smoothStructure.val (boundaryMap S p ⁻¹' U) hWD) ∧
      ∃ (k j : ModelKind)
        (P : SmoothManifold (n + (m - n)) k (U × fiber p y))
        (PD : SmoothManifold (n + (m - 1 - n)) j (U × fiber (boundaryMap S p) y)),
        ProductMapProperty.{u,u,u} U₀ G.manifold P ∧
        ProductMapProperty.{u,u,u} U₀ GD.manifold PD ∧
        ∃ (Φ : Diffeomorph P.smoothStructure.val W₀.smoothStructure.val)
          (ΦD : Diffeomorph PD.smoothStructure.val WD₀.smoothStructure.val),
          (∀ z, p (Φ.toEquiv z).val = z.1.val) ∧
          (∀ z, z.1.val = y → (Φ.toEquiv z).val = z.2.val) ∧
          (∀ z, (Φ.toEquiv z).val ∈ intrinsicBoundary S ↔ z.2 ∈ intrinsicBoundary G.manifold) ∧
          (∀ z : U × fiber (boundaryMap S p) y,
            (ΦD.toEquiv z).val.val =
              (Φ.toEquiv (z.1, (boundaryFiberHomeomorph G z.2).val)).val) := by
  have hR : FiberMapProperty S p y G.manifold := by
    refine ⟨⟨G.tangent.inclusion_smooth, fun x => ?_⟩,
      fun Q f hf => (G.smoothness Q f).mpr hf⟩
    intro v w h
    apply (G.tangent.equiv x).injective
    apply Subtype.ext
    exact (G.tangent.equiv_eq x v).trans (h.trans (G.tangent.equiv_eq x w).symm)
  obtain ⟨U, hU, hy, hW, U₀, W₀, hU₀, hW₀, _, P, hP, Φ, hpΦ, hcenter, hface⟩ :=
    @local_trivialization m n a b E B _ _ S T p hp H.base_boundary H.proper H.submersion D hD
      HD.submersion y G.manifold hR G.boundary
  letI : LocallyPathConnectedSpace B := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace T.topologicalManifold
  obtain ⟨c, hc, hyc, hconn, hsub⟩ := connected_chart_inside T hU hy
  obtain ⟨hW', U₁, W₁, hU₁, hW₁, k, P₁, hP₁, Ψ, hΨ, hctr, hbd⟩ :=
    shrink_product_trivialization hp H.base_boundary G.manifold U₀ W₀ hU₀ hW₀ P hP
      Φ hpΦ hcenter hface c.open_source hsub
  have hWD : IsOpen (boundaryMap S p ⁻¹' c.source) :=
    c.open_source.preimage (continuous_iff_continuousAt.mpr fun x => (hpD x).1)
  obtain ⟨WD₀, _, hWD₀, _, _⟩ :=
    Geo06.OpenSubmanifoldsAndProducts.exists_openSubset_smoothManifold D _ hWD
  have hUbd : intrinsicBoundary U₁ = ∅ := by
    -- The new base structure is the open restriction of the boundaryless original base.
    obtain ⟨U₂, _, hU₂, _, hbd₂⟩ :=
      Geo06.OpenSubmanifoldsAndProducts.exists_openSubset_smoothManifold T c.source c.open_source
    have heq : intrinsicBoundary U₁ = intrinsicBoundary U₂ := by
      unfold intrinsicBoundary
      rw [hU₁, ← hU₂]
    rw [heq]
    rw [hbd₂, H.base_boundary, preimage_empty]
  obtain ⟨j, PD, hPD⟩ := exists_left_boundaryless_product U₁ GD.manifold hUbd
  obtain ⟨ΨD, hΨD⟩ := restrict_trivialization_to_boundary (_hU := c.open_source) hD G GD U₁ W₁ WD₀ hW₁ hWD₀
    P₁ PD hP₁ hPD Ψ hbd
  exact ⟨c.source, c.open_source, hyc, hW', hWD, U₁, W₁, WD₀,
    hconn, ⟨c, hc, rfl⟩, hU₁, hW₁, hWD₀, k, j, P₁, PD, hP₁, hPD,
    Ψ, ΨD, hΨ, hctr, hbd, hΨD⟩

end ConnectedPair

/-- A centered chart of pairs transports both vertical orientations from the
central fiber. -/
theorem oriented_product_charts_conditional
    (orientedSlices : Specs.Geo06.FiberStokesCenteredProductOrientation.oriented_slicesType.{u}) :
    oriented_product_chartsFullType.{u} := by
  intro m n a b E B _ _ S T p hp V D hpD VD o _hr hD oD _hsurj H HD _hInd y G GD
  obtain ⟨U, hU, hy, hW, hWD, U₀, W₀, WD₀, hc, hchart, hU₀, hW₀, hWD₀,
    k, j, P, PD, hP, hPD, Φ, ΦD, hbase, hcenter, hboundary, hpair⟩ :=
    exists_connected_product_pair H HD hD G GD
  have hbaseD (z : U × fiber (boundaryMap S p) y) :
      boundaryMap S p (ΦD.toEquiv z).val = z.1.val := by
    change p (ΦD.toEquiv z).val.val = z.1.val
    rw [hpair z]
    exact hbase (z.1, (boundaryFiberHomeomorph G z.2).val)
  have hcenterD (z : U × fiber (boundaryMap S p) y) (hz : z.1.val = y) :
      (ΦD.toEquiv z).val = z.2.val := by
    apply Subtype.ext
    rw [hpair z, hcenter (z.1, (boundaryFiberHomeomorph G z.2).val) hz]
    rfl
  refine ⟨U, hU, hy, hW, hWD, U₀, W₀, WD₀, hc, hchart, hU₀, hW₀, hWD₀,
    k, j, P, PD, hP, hPD, Φ, ΦD, hbase, hcenter, hboundary, hpair, ?_, ?_⟩
  · exact orientedSlices G o H hU hy hW U₀ W₀ hc hU₀ hW₀ hP Φ hbase hcenter
  · exact orientedSlices GD oD HD hU hy hWD U₀ WD₀ hc hU₀ hWD₀ hPD ΦD hbaseD hcenterD

end Geo06.FiberStokesBoundaryGeometry

universe v8_closure_0873d65d60564cbc_u0
abbrev _root_.«Geo06».«FiberStokesBoundaryGeometry».«boundaryFiberHomeomorph» : _root_.«Specs».«Geo06».«FiberStokesBoundaryGeometry».«boundaryFiberHomeomorphType».{v8_closure_0873d65d60564cbc_u0} :=
  @_root_.«Geo06».«FiberStokesBoundaryGeometry».«boundaryFiberHomeomorph_conditional».{v8_closure_0873d65d60564cbc_u0}
theorem _root_.«Geo06».«FiberStokesBoundaryGeometry».«boundary_fiber_identification» : _root_.«Specs».«Geo06».«FiberStokesBoundaryGeometry».«boundary_fiber_identificationFullType».{v8_closure_0873d65d60564cbc_u0} :=
  @_root_.«Geo06».«FiberStokesBoundaryGeometry».«boundary_fiber_identification_conditional».{v8_closure_0873d65d60564cbc_u0}
theorem _root_.«Geo06».«FiberStokesBoundaryGeometry».«boundary_fiber_orientation» : _root_.«Specs».«Geo06».«FiberStokesBoundaryGeometry».«boundary_fiber_orientationFullType».{v8_closure_0873d65d60564cbc_u0} :=
  @_root_.«Geo06».«FiberStokesBoundaryGeometry».«boundary_fiber_orientation_conditional».{v8_closure_0873d65d60564cbc_u0}
theorem _root_.«Geo06».«FiberStokesBoundaryGeometry».«boundary_fiber_submersion» : _root_.«Specs».«Geo06».«FiberStokesBoundaryGeometry».«boundary_fiber_submersionFullType».{v8_closure_0873d65d60564cbc_u0} :=
  @_root_.«Geo06».«FiberStokesBoundaryGeometry».«boundary_fiber_submersion_conditional».{v8_closure_0873d65d60564cbc_u0}
theorem _root_.«Geo06».«FiberStokesBoundaryGeometry».«boundary_vertical_inclusion» : _root_.«Specs».«Geo06».«FiberStokesBoundaryGeometry».«boundary_vertical_inclusionFullType».{v8_closure_0873d65d60564cbc_u0} :=
  @_root_.«Geo06».«FiberStokesBoundaryGeometry».«boundary_vertical_inclusion_conditional».{v8_closure_0873d65d60564cbc_u0}
theorem _root_.«Geo06».«FiberStokesBoundaryGeometry».«oriented_boundary_exists» : _root_.«Specs».«Geo06».«FiberStokesBoundaryGeometry».«oriented_boundary_existsFullType».{v8_closure_0873d65d60564cbc_u0} :=
  @_root_.«Geo06».«FiberStokesBoundaryGeometry».«oriented_boundary_exists_conditional».{v8_closure_0873d65d60564cbc_u0} (@_root_.«Geo06».«FiberStokesBoundaryRaySmoothness».«boundary_ray_smooth».{v8_closure_0873d65d60564cbc_u0})
theorem _root_.«Geo06».«FiberStokesBoundaryGeometry».«oriented_product_charts» : _root_.«Specs».«Geo06».«FiberStokesBoundaryGeometry».«oriented_product_chartsFullType».{v8_closure_0873d65d60564cbc_u0} :=
  @_root_.«Geo06».«FiberStokesBoundaryGeometry».«oriented_product_charts_conditional».{v8_closure_0873d65d60564cbc_u0} (@_root_.«Geo06».«FiberStokesCenteredProductOrientation».«oriented_slices».{v8_closure_0873d65d60564cbc_u0})
