import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.MaximalSmoothFlow
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.TangentDifferential

/-! The local coordinate transport in GEO-06 D02.03 and D02.06. -/
namespace Specs.Geo06.SubmersionCoordinateTransport

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.ProductData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.VectorFieldData
open Specs.Geo06.MaximalIntegralCurves (IsIntegralCurveOnValue)
open Specs.Geo06.MaximalSmoothFlow (CurveFamily IsMaximalFamily)
open Specs.Geo06.OpenSubmanifoldsAndProducts (ProductMapProperty)
open Specs.Geo06.TangentDifferential (differentialValue)
open Set

universe u

def coordinateCube {m : ℕ} {B : Type u} [TopologicalSpace B]
    (c : ModelChart m .euclidean B) (radius : ℝ) : Set B :=
  {y | y ∈ c.source ∧ ∀ i : Fin m, |(c y).val i| < radius}

def fiber {E B : Type u} (p : E → B) (b : B) : Set E := {q | p q = b}

/-- Apply the time maps in the order of the list, using the specified times. -/
def transport {m : ℕ} {E : Type u} (F : Fin m → CurveFamily E)
    (order : List (Fin m)) (times : Euclidean m) (q : E) : E :=
  order.foldl (fun z i => (F i).curve z (times i)) q

/-- Smoothness into the embedded central fiber is tested after its inclusion. -/
def FiberMapProperty {n r : ℕ} {a k : ModelKind} {E B : Type u}
    [TopologicalSpace E] (S : SmoothManifold n a E) (p : E → B) (b : B)
    (A : SmoothManifold r k (fiber p b)) : Prop :=
  (∃ hj : IsSmoothMap A S Subtype.val,
    ∀ z, Function.Injective (differentialValue A S Subtype.val hj z)) ∧
  ∀ {d : ℕ} {l : ModelKind} {Q : Type u} [TopologicalSpace Q]
    (D : SmoothManifold d l Q) (f : Q → fiber p b),
    IsSmoothMap D S (Subtype.val ∘ f) → IsSmoothMap D A f

/-- The chosen lifts are complete on the total space. Projectibility is recorded
at curve level: every projected trajectory solves the corresponding base ODE.
The base fields have compact support and are the coordinate fields on the cube. -/
structure CoordinateLifts {n m : ℕ} {a : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    {S : SmoothManifold n a E} {T : SmoothManifold m .euclidean B}
    (p : E → B) (c : ModelChart m .euclidean B) (hc : c ∈ T.smoothStructure.val)
    (radius : ℝ) (VE : TangentBundleStructure S) (VB : TangentBundleStructure T)
    (F : Fin m → CurveFamily E) where
  baseField : Fin m → SmoothField VB
  liftField : Fin m → SmoothField VE
  compactSupport : ∀ i, IsCompact (sectionSupport (baseField i).val)
  coordinateField : ∀ i (y : B) (hy : y ∈ coordinateCube c radius),
    VB.fiberCoordinates.equiv c hc y hy.1 ((baseField i).val y) = Pi.single i 1
  maximal : ∀ i, IsMaximalFamily (liftField i) (F i)
  complete : ∀ i q, ((F i).interval q).carrier = univ
  projects : ∀ i q, IsIntegralCurveOnValue (baseField i) univ (p ∘ (F i).curve q)

/-- The centered product chart with the ordered transport and its reverse.
Boundary compatibility refers to the intrinsic boundary of the given fiber and
of the total space. The order list is empty when the base dimension is zero. -/
def coordinate_transportType : Prop :=
  ∀ {n m r : ℕ} {a k : ModelKind} {E B : Type u}
    [TopologicalSpace E] [TopologicalSpace B]
    (S : SmoothManifold n a E) (T : SmoothManifold m .euclidean B)
    (p : E → B) (hp : IsSmoothMap S T p),
    (∀ q, Function.Surjective (differentialValue S T p hp q)) →
    ∀ (b : B) (A : SmoothManifold r k (fiber p b)),
    FiberMapProperty S p b A →
    ∀ (c : ModelChart m .euclidean B) (hc : c ∈ T.smoothStructure.val),
    b ∈ c.source → (c b).val = 0 →
    ∀ radius : ℝ, 0 < radius →
    (∀ x : ModelSpace m .euclidean, (∀ i, |x.val i| ≤ radius) → x ∈ c.target) →
    ∀ (VE : TangentBundleStructure S) (VB : TangentBundleStructure T)
      (F : Fin m → CurveFamily E),
    CoordinateLifts p c hc radius VE VB F →
    let U := coordinateCube c radius
    let W := p ⁻¹' U
    ∃ (U₀ : SmoothManifold m .euclidean U) (W₀ : SmoothManifold n a W),
      (∃ hU : IsOpen U,
        U₀.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
          (openSubsetAtlas T.smoothStructure.val U hU)) ∧
      (∃ hW : IsOpen W,
        W₀.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
          (openSubsetAtlas S.smoothStructure.val W hW)) ∧
      ∃ (C : ProductCoordinates m .euclidean r k (productKind m .euclidean r k))
        (P : SmoothManifold (m + r) (productKind m .euclidean r k) (U × fiber p b)),
        P.smoothStructure.val = maximalExtension (⊤ : ℕ∞)
          (productAtlas C U₀.smoothStructure.val A.smoothStructure.val) ∧
        ProductMapProperty.{u,u,u} U₀ A P ∧
        ∃ Φ : Diffeomorph P.smoothStructure.val W₀.smoothStructure.val,
          (∀ z, p (Φ.toEquiv z).val = z.1.val) ∧
          (∀ z, z.1.val = b → (Φ.toEquiv z).val = z.2.val) ∧
          (∀ z, (Φ.toEquiv z).val =
            transport F (List.finRange m) (c z.1.val).val z.2.val) ∧
          (∀ q, (Φ.toEquiv.symm q).1.val = p q.val ∧
            (Φ.toEquiv.symm q).2.val =
              transport F (List.finRange m).reverse (-(c (p q.val)).val) q.val) ∧
          ((∀ z : fiber p b, z ∈ intrinsicBoundary A ↔ z.val ∈ intrinsicBoundary S) →
            ∀ z, (Φ.toEquiv z).val ∈ intrinsicBoundary S ↔ z.2 ∈ intrinsicBoundary A)

end Specs.Geo06.SubmersionCoordinateTransport
