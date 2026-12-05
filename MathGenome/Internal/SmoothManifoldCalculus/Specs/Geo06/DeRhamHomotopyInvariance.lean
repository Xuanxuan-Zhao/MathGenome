import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DeRhamComplex
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.BoundaryTargetSmoothing
import Mathlib.Topology.Homotopy.Contractible

/-! Homotopy invariance of ordinary de Rham cohomology in GEO-06 C05.06. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

namespace Specs.Geo06.DeRhamHomotopyInvariance

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.DeRhamData
  _root_.SmoothManifolds.InteriorHomotopyData
open Specs.Geo06.DeRhamComplex

attribute [local irreducible] _root_.SmoothManifolds.TangentData.smoothGermAlgebra
  _root_.SmoothManifolds.TangentData.pointDerivations

universe u

/-- Continuously homotopic smooth maps induce equal pullbacks in every degree.
The actual pullbacks are specified by their intrinsic action on smooth forms. -/
def homotopy_invarianceType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {C : CotangentBundle S} {A : CotangentBundle T}
    {B : ∀ k, FormBundle C k} {E : ∀ k, FormBundle A k}
    (K : CanonicalCalculus C B) (J : CanonicalCalculus A E)
    (f₀ f₁ : M → N) (hf₀ : IsSmoothMap S T f₀) (hf₁ : IsSmoothMap S T f₁),
    (∃ H : HomotopyTime × M → N, Continuous H ∧
      (∀ p, H (timeZero, p) = f₀ p) ∧ (∀ p, H (timeOne, p) = f₁ p)) →
    ∀ (P₀ : Pullback K.val J.val f₀ hf₀) (P₁ : Pullback K.val J.val f₁ hf₁) (i : ℤ),
      P₀.cohomologyZValue i = P₁.cohomologyZValue i

/-- Positive-degree cohomology is zero for a nonempty contractible manifold. -/
def contractible_vanishingType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    [Nonempty M] [ContractibleSpace M] {S : SmoothManifold n a M}
    {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    (K : CanonicalCalculus C B) (k : ℕ), 0 < k → Subsingleton (K.val.Cohomology k)

/-- A closed zero-form, identified with its scalar function, is locally constant. -/
def closed_zero_form_locally_constantType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    (K : CanonicalCalculus C B) (ω : K.val.closed 0),
    IsLocallyConstant (fun p =>
      exteriorPower.zeroEquiv ℝ (Module.Dual ℝ (TangentSpace S p)) (ω.val.val p))

end Specs.Geo06.DeRhamHomotopyInvariance
