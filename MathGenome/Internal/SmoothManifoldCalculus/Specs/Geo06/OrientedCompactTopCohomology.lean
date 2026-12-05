import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CompactFormComplex
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedIntegration
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Foundations.Boundary

/-! The connected oriented manifold assertion of GEO-06 C05.07. -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.OrientedCompactTopCohomology

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.OrientationData
  _root_.SmoothManifolds.CompactSupportData _root_.SmoothManifolds.LocalIntegrationData
open Specs.Geo06.DeRhamComplex (CanonicalCalculus)

attribute [local irreducible] _root_.SmoothManifolds.TangentData.smoothGermAlgebra
  _root_.SmoothManifolds.TangentData.pointDerivations

universe u

/-- The primitive is a smooth form in the canonical calculus on the same
manifold, with compact closed support. The incoming space in degree zero is zero. -/
def HasCompactPrimitive {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    (K : CanonicalCalculus C B) : (k : ℕ) → K.val.forms k → Prop
  | 0, ω => ω = 0
  | k + 1, ω => ∃ β : K.val.forms k, IsCompact (sectionSupport β.val) ∧ K.val.d k β = ω

/-- Every compact smooth top form is closed, and its class maps to its
oriented integral under the linear isomorphism. -/
def top_degreeType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n a M), intrinsicBoundary S = ∅ →
    ∀ (o : Orientation S) (C : CotangentBundle S) (B : ∀ k, FormBundle C k)
      (K : CanonicalCalculus C B) (D : CompactCalculus K.val ⊤),
      ∃ e : CompactFormComplex.cohomologyValue D n ≃ₗ[ℝ] ℝ,
        ∀ ω : D.complex.Obj n, ∃ (hω : ω ∈ D.complex.closed n) (η : CompactTopForm S),
          η.field = (D.inclusion.map n ω).val ∧
          e (D.complex.classOf n ⟨ω, hω⟩) = OrientedIntegration.integralValue o η

/-- Zero integral characterizes exactness with a smooth compactly supported
primitive. The degree-zero condition is that the form itself vanishes. -/
def exact_iff_integral_zeroType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n a M), intrinsicBoundary S = ∅ →
    ∀ (o : Orientation S) (C : CotangentBundle S) (B : ∀ k, FormBundle C k)
      (K : CanonicalCalculus C B) (D : CompactCalculus K.val ⊤) (ω : D.complex.Obj n),
      ∃ η : CompactTopForm S, η.field = (D.inclusion.map n ω).val ∧
        (OrientedIntegration.integralValue o η = 0 ↔ ω ∈ D.complex.exact n) ∧
        (OrientedIntegration.integralValue o η = 0 ↔
          HasCompactPrimitive K n (D.inclusion.map n ω))

/-- In dimension zero the manifold consists of a single point and the
integral evaluates the zero-form there with the orientation sign. -/
def zero_dimensionType : Prop :=
  ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold 0 a M) (o : Orientation S) (C : CotangentBundle S)
    (B : ∀ k, FormBundle C k) (K : CanonicalCalculus C B) (D : CompactCalculus K.val ⊤),
    Subsingleton M ∧ ∀ (ω : D.complex.Obj 0) (p : M),
      ∃ η : CompactTopForm S, η.field = (D.inclusion.map 0 ω).val ∧
        OrientedIntegration.integralValue o η =
          zeroSign o p * zeroCoefficient η.field p

end Specs.Geo06.OrientedCompactTopCohomology
