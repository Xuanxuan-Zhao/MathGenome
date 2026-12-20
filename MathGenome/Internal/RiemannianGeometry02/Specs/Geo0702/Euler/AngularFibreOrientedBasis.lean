import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularForm

/-! Basis and determinant identities used in the angular form's fibre restriction. -/

set_option autoImplicit false

namespace Specs.Geo0702.Euler.AngularFibreOrientedBasis

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.BundleData
open _root_.SmoothManifolds.BundleMetricData
open Specs.Geo0702.Euler.AngularForm
open P202.ConnectionData

universe u v

/-- Pairing with an orthonormal basis vector gives its coordinate. -/
def pairingBasisType : Prop :=
  ∀ {r : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V) (e : Module.Basis (Fin r) ℝ V),
    (∀ i j, g (e i) (e j) = if i = j then 1 else 0) →
    ∀ (x : V) (j : Fin r), g x (e j) = e.repr x j

/-- The pairing in orthonormal coordinates is the Euclidean dot product. -/
def pairingEqSumType : Prop :=
  ∀ {r : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V) (e : Module.Basis (Fin r) ℝ V),
    (∀ i j, g (e i) (e j) = if i = j then 1 else 0) →
    ∀ x y : V, g x y = ∑ j, e.repr x j * e.repr y j

/-- Passing between orthonormal bases of the same orientation has determinant one. -/
def detOfPositiveOrthonormalChangeType : Prop :=
  ∀ {r : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V]
    (g : LinearMap.BilinForm ℝ V) (e : Module.Basis (Fin r) ℝ V),
    (∀ i j, g (e i) (e j) = if i = j then 1 else 0) →
    ∀ f : Module.Basis (Fin r) ℝ V,
      (∀ i j, g (f i) (f j) = if i = j then 1 else 0) →
      e.orientation = f.orientation → (e.toMatrix f).det = 1

/-- The derivative of a smooth map satisfying the unit-sphere equation is perpendicular
to its radius. -/
def derivativeUnitCoordinatesType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (f : Fin r → M → ℝ),
    (∀ i, SmoothOnBase S (f i) Set.univ) →
    (∀ p, ∑ i, f i p * f i p = 1) →
    ∀ (p : M) (w : TangentSpace S p),
      ∑ i, f i p * scalarDerivative S (f i) p w = 0

/-- In rank at least two, a unit vector extends to an orthonormal basis of either
prescribed orientation. -/
def existsPositiveOrthonormalBasisFirstType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] {r : ℕ} (h : 1 < r)
    (g : LinearMap.BilinForm ℝ V),
    (∀ x y, g x y = g y x) →
    (∀ x ≠ 0, 0 < g x x) →
    Module.Basis (Fin r) ℝ V →
    ∀ (o : Orientation ℝ V (Fin r)) (w : V), g w w = 1 →
      ∃ b : Module.Basis (Fin r) ℝ V,
        b ⟨0, by omega⟩ = w ∧ b.orientation = o ∧
          ∀ i j, g (b i) (b j) = if i = j then 1 else 0

/-- Evaluating the outward-first area determinant on the actual unit fibre is
independent of the positive orthonormal basis. -/
def sphericalAreaEqOfPositiveOrthonormalType : Prop :=
  ∀ {n m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E} {g : SmoothFiberMetric B}
    {p : M} [TopologicalSpace (E p)]
    {Q : SmoothManifold (2*m-1) .euclidean (UnitFibre g p)}
    (hm : 0 < m) (e f : Module.Basis (Fin (2*m)) ℝ (E p)),
    (∀ i j, g.form p (e i) (e j) = if i = j then 1 else 0) →
    (∀ i j, g.form p (f i) (f j) = if i = j then 1 else 0) →
    e.orientation = f.orientation →
    (∀ i, SmoothOnBase Q (unitCoordinate e i) Set.univ) →
    (∀ i, SmoothOnBase Q (unitCoordinate f i) Set.univ) →
    ∀ (x : UnitFibre g p) (W : Fin (2*m-1) → TangentSpace Q x),
      sphericalArea hm Q e x W = sphericalArea hm Q f x W

end Specs.Geo0702.Euler.AngularFibreOrientedBasis
