import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.EhresmannWithBoundary
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedFiberIntegral
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OutwardFirstOrientation

/-! The vertical boundary and the oriented product neighborhoods for D04.05. -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.FiberStokesBoundaryGeometry

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.BoundaryData
  _root_.SmoothManifolds.BoundaryRegularLevelData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.OrientationData _root_.SmoothManifolds.BoundaryOrientationData
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.VerticalBundle Specs.Geo06.OrientedFiberIntegral
open Specs.Geo06.OutwardFirstOrientation (OutwardVelocity)
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open Set

universe u

variable {m n : ℕ} {a b : ModelKind} {E B : Type u}
  [TopologicalSpace E] [TopologicalSpace B]
  {S : SmoothManifold m a E} {T : SmoothManifold n b B}
  {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}

/-- The map on the intrinsic boundary is the restriction of the given map. -/
abbrev boundaryMap (S : SmoothManifold m a E) (p : E → B) : intrinsicBoundary S → B :=
  fun x => p x.val

def fiberBoundaryPoint {y : B} (G : FiberGeometry V y)
    (x : intrinsicBoundary S) (hx : p x.val = y) : intrinsicBoundary G.manifold :=
  ⟨⟨x.val, hx⟩, by rw [G.boundary]; exact x.property⟩

/-- The canonical subspace identification in the two orders of restriction. -/
def boundaryFiberHomeomorph {y : B} (G : FiberGeometry V y) :
    fiber (boundaryMap S p) y ≃ₜ intrinsicBoundary G.manifold where
  toFun x := fiberBoundaryPoint G x.val x.property
  invFun x :=
    ⟨⟨x.val.val, Eq.mp (congrArg (fun A : Set (fiber p y) => x.val ∈ A) G.boundary) x.property⟩,
      x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _

abbrev boundaryFiberHomeomorphType := type_of% @boundaryFiberHomeomorph
abbrev boundaryFiberHomeomorphValue := @boundaryFiberHomeomorph

variable {D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S)}
  {hpD : IsSmoothMap D T (boundaryMap S p)}
  {VD : VerticalTangentBundle D T (boundaryMap S p) hpD}

/-- The inclusion on vertical spaces uses the differential of the boundary inclusion. -/
def boundary_vertical_inclusionType : Prop :=
  ∀ (hD : IsNaturalBoundaryStructure S D) (hpD : IsSmoothMap D T (boundaryMap S p))
    (x : intrinsicBoundary S),
    ∃ J : verticalSpace D T (boundaryMap S p) hpD x →ₗ[ℝ] verticalSpace S T p hp x.val,
      ∀ w, (J w).val = differentialValue D S Subtype.val hD.1 x w.val

def boundary_fiber_submersionType : Prop :=
  ∀ (hp : IsSmoothMap S T p), IsFiberSubmersion S T p →
    ∃ D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S),
      IsNaturalBoundaryStructure S D ∧ IsSmoothMap D T (boundaryMap S p) ∧
      IsFiberSubmersion D T (boundaryMap S p)

/-- Outward-first positivity inside every actual fiber, expressed on the two kernels. -/
def IsInducedVerticalOrientation (o : VerticalOrientation V)
    (hD : IsNaturalBoundaryStructure S D) (oD : VerticalOrientation VD)
    (hr : 0 < m - n) : Prop :=
  ∀ (x : intrinsicBoundary S),
    ∃ L : verticalSpace D T (boundaryMap S p) hpD x →ₗ[ℝ] verticalSpace S T p hp x.val,
      (∀ w, (L w).val = differentialValue D S Subtype.val hD.1 x w.val) ∧
      ∀ (G : FiberGeometry V (p x.val))
        (v : TangentSpace G.manifold (fiberBoundaryPoint G x rfl).val),
        OutwardVelocity G.manifold (fiberBoundaryPoint G x rfl).val v →
        ∀ η : ⋀[ℝ]^(m - 1 - n) ↥(verticalSpace D T (boundaryMap S p) hpD x),
          IsPositive (oD.val x) η ↔
            IsPositive (o.val x.val)
              (castExterior (show (m - 1 - n) + 1 = m - n by omega)
                (normalWedge L (G.tangent.equiv (fiberBoundaryPoint G x rfl).val v) η))

/-- Diffeomorphism over the total space, with its commuting tangent inclusion square. -/
def boundary_fiber_identificationType : Prop :=
  ∀ (hD : IsNaturalBoundaryStructure S D) {y : B}
    (G : FiberGeometry V y) (GD : FiberGeometry VD y)
    (F : SmoothManifold ((m - n) - 1) .euclidean (intrinsicBoundary G.manifold))
    (hF : IsNaturalBoundaryStructure G.manifold F),
    ∃ h : IsSmoothMap GD.manifold F (boundaryFiberHomeomorph G),
      IsSmoothMap F GD.manifold (boundaryFiberHomeomorph G).symm ∧
      ∀ (x : fiber (boundaryMap S p) y) (w : TangentSpace GD.manifold x),
        (G.tangent.equiv (boundaryFiberHomeomorph G x).val
          (differentialValue F G.manifold Subtype.val hF.1 (boundaryFiberHomeomorph G x)
            (differentialValue GD.manifold F (boundaryFiberHomeomorph G) h x w))).val =
        differentialValue D S Subtype.val hD.1 x.val (GD.tangent.equiv x w).val

/-- The ray on the boundary fiber is the ordinary outward-first ray under
the canonical subspace diffeomorphism. This includes zero-dimensional fibers. -/
def boundary_fiber_orientationType : Prop :=
  ∀ (o : VerticalOrientation V) (hr : 0 < m - n) (hD : IsNaturalBoundaryStructure S D)
    (oD : VerticalOrientation VD), IsInducedVerticalOrientation o hD oD hr →
    ∀ {y : B} (G : FiberGeometry V y) (GD : FiberGeometry VD y)
      (F : SmoothManifold ((m - n) - 1) .euclidean (intrinsicBoundary G.manifold)),
    IsNaturalBoundaryStructure G.manifold F →
    ∃ (q : Orientation G.manifold) (qF : Orientation F)
      (h : IsSmoothMap GD.manifold F (boundaryFiberHomeomorph G)),
      q.val = fiberRay G o ∧
      IsFaceOrientation (show (m - n - 1) + 1 = m - n by omega)
        G.manifold F Subtype.val (fun x => OutwardVelocity G.manifold x.val) q qF.val ∧
      ∀ (x : fiber (boundaryMap S p) y) (η : ⋀[ℝ]^(m - 1 - n) (TangentSpace GD.manifold x)),
        IsPositive (fiberRay GD oD x) η ↔
        IsPositive (qF.val (boundaryFiberHomeomorph G x))
          (castExterior (show m - 1 - n = m - n - 1 by omega)
            (exteriorPower.map (m - 1 - n)
              (differentialValue GD.manifold F (boundaryFiberHomeomorph G) h x) η))

/-- The boundary map is proper and submersive and its vertical orientation
satisfies the outward-first test, wherever a boundary point exists. -/
def oriented_boundary_existsType : Prop :=
  ∀ (o : VerticalOrientation V) (hr : 0 < m - n),
    Function.Surjective p → IsFiberSubmersion S T p →
    ∃ (D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S))
      (hD : IsNaturalBoundaryStructure S D) (hpD : IsSmoothMap D T (boundaryMap S p))
      (VD : VerticalTangentBundle D T (boundaryMap S p) hpD)
      (oD : VerticalOrientation VD),
      IsFiberSubmersion D T (boundaryMap S p) ∧ IsInducedVerticalOrientation o hD oD hr

/-- A map of one product slice into the total space identifies the slice
tangent with the vertical tangent and transports the positive ray. -/
def CarriesVerticalRay {X : Type u} [TopologicalSpace X]
    {R : SmoothManifold (m - n) a X} (q : RayField R)
    (o : VerticalOrientation V) (f : X → E) : Prop :=
  ∃ hf : IsSmoothMap R S f, ∀ x : X,
    ∃ L : TangentSpace R x ≃ₗ[ℝ] verticalSpace S T p hp (f x),
      (∀ w, (L w).val = differentialValue R S f hf x w) ∧
      Module.Ray.map (exteriorEquiv (m - n) L) (q x) = o.val (f x)

/-- A product chart of pairs over a connected coordinate neighborhood. The
boundary factor is the actual central boundary fiber, canonically identified
with the ordinary boundary of the central fiber by the preceding declarations. -/
def HasOrientedProductChart (o : VerticalOrientation V) (oD : VerticalOrientation VD)
    {y : B} (G : FiberGeometry V y) (GD : FiberGeometry VD y) : Prop :=
  ∃ (U : Set B) (hU : IsOpen U) (_hy : y ∈ U)
    (hW : IsOpen (p ⁻¹' U)) (hWD : IsOpen (boundaryMap S p ⁻¹' U))
    (U₀ : SmoothManifold n b U) (W₀ : SmoothManifold m a (p ⁻¹' U))
    (WD₀ : SmoothManifold (m - 1) .euclidean (boundaryMap S p ⁻¹' U)),
    IsConnected U ∧
    (∃ c : ModelChart n b B, c ∈ T.smoothStructure.val ∧ c.source = U) ∧
    U₀.smoothStructure.val = maximalExtension (⊤ : ℕ∞) (openSubsetAtlas T.smoothStructure.val U hU) ∧
    W₀.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
      (openSubsetAtlas S.smoothStructure.val (p ⁻¹' U) hW) ∧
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
            (Φ.toEquiv (z.1, (boundaryFiberHomeomorph G z.2).val)).val) ∧
        (∀ x : U, CarriesVerticalRay (fiberRay G o) o (fun z => (Φ.toEquiv (x,z)).val)) ∧
        (∀ x : U, CarriesVerticalRay (fiberRay GD oD) oD (fun z => (ΦD.toEquiv (x,z)).val))

def oriented_product_chartsType : Prop :=
  ∀ (o : VerticalOrientation V) (hr : 0 < m - n) (hD : IsNaturalBoundaryStructure S D)
    (oD : VerticalOrientation VD),
    Function.Surjective p → IsFiberSubmersion S T p → IsFiberSubmersion D T (boundaryMap S p) →
    IsInducedVerticalOrientation o hD oD hr →
    ∀ (y : B) (G : FiberGeometry V y) (GD : FiberGeometry VD y),
      HasOrientedProductChart o oD G GD

/- The full types bind the manifold data independently of the implementation. -/

def boundary_vertical_inclusionFullType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B} {hp : IsSmoothMap S T p}
    {D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S)},
    boundary_vertical_inclusionType (hp := hp) (D := D)

def boundary_fiber_submersionFullType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B},
    boundary_fiber_submersionType (S := S) (T := T) (p := p)

def boundary_fiber_identificationFullType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    {D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S)}
    {hpD : IsSmoothMap D T (boundaryMap S p)}
    {VD : VerticalTangentBundle D T (boundaryMap S p) hpD},
    boundary_fiber_identificationType (V := V) (VD := VD)

def boundary_fiber_orientationFullType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    {D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S)}
    {hpD : IsSmoothMap D T (boundaryMap S p)}
    {VD : VerticalTangentBundle D T (boundaryMap S p) hpD},
    boundary_fiber_orientationType (V := V) (VD := VD)

def oriented_boundary_existsFullType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp},
    oriented_boundary_existsType (V := V)

def oriented_product_chartsFullType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold m a E} {T : SmoothManifold n b B} {p : E → B} {hp : IsSmoothMap S T p} {V : VerticalTangentBundle S T p hp}
    {D : SmoothManifold (m - 1) .euclidean (intrinsicBoundary S)}
    {hpD : IsSmoothMap D T (boundaryMap S p)}
    {VD : VerticalTangentBundle D T (boundaryMap S p) hpD},
    oriented_product_chartsType (V := V) (VD := VD)

end Specs.Geo06.FiberStokesBoundaryGeometry
