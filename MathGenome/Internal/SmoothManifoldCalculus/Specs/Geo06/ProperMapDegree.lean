import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DegreeIntegralScalar
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Degree.RegularFibers

/-! The integer degree and all signed regular fibers of a proper smooth map,
GEO-06 C06.10. -/

set_option autoImplicit false

noncomputable section
open scoped Classical BigOperators

namespace Specs.Geo06.ProperMapDegree

open Set
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorDerivativeData _root_.SmoothManifolds.OrientationData
  _root_.SmoothManifolds.LocalIntegrationData _root_.SmoothManifolds.MapClassData
  _root_.SmoothManifolds.DegreeData

universe u

section

variable {n : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold n b N}

/-- Integration against every compactly supported smooth top form on the
target. The choice of cotangent-bundle presentation is immaterial to the
predicate, which tests every such presentation on the given intrinsic fibers. -/
def IntegralFormula (o : Orientation S) (q : Orientation T) (f : M → N)
    (hf : IsSmoothMap S T f) (d : ℤ) : Prop :=
  ∀ (A : CotangentBundle T) (η : CompactTopForm T), IsRegularField A ⊤ n η.field →
    ∃ ξ : CompactTopForm S,
      ξ.field = FormPullback.smoothPullbackValue S T f hf η.field ∧
      OrientedIntegration.integralValue o ξ =
        (d : ℝ) * OrientedIntegration.integralValue q η

/-- The oriented sign is taken on the determinant ray of the actual tangent
differential at each point. The sum over an empty fiber is zero. -/
def FiberFormula (o : Orientation S) (q : Orientation T) (f : M → N)
    (hf : IsSmoothMap S T f) (d : ℤ) : Prop :=
  ∀ y, IsRegularValue S T f y →
    ∃ h : (f ⁻¹' {y}).Finite,
      d = ∑ p ∈ h.toFinset, differentialSign o q p
        (TangentDifferential.differentialValue S T f hf p)

/-- On the stated domain the integral property has a unique integer solution,
as asserted by `degree_exists_uniqueType`. -/
def degreeValue [ConnectedSpace N]
    (_hS : intrinsicBoundary S = ∅) (_hT : intrinsicBoundary T = ∅)
    (o : Orientation S) (q : Orientation T) (f : M → N) (hf : IsSmoothMap S T f)
    (_hp : IsProper f) : ℤ :=
  Classical.epsilon (IntegralFormula o q f hf)

end

abbrev degreeType := type_of% @degreeValue.{u}

def degree_exists_uniqueType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [ConnectedSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N),
    intrinsicBoundary S = ∅ → intrinsicBoundary T = ∅ →
    ∀ (o : Orientation S) (q : Orientation T) (f : M → N),
      ∀ (hf : IsSmoothMap S T f), IsProper f →
        ∃! d : ℤ, IntegralFormula o q f hf d

def degree_specType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [ConnectedSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    (hS : intrinsicBoundary S = ∅) (hT : intrinsicBoundary T = ∅)
    (o : Orientation S) (q : Orientation T) (f : M → N)
    (hf : IsSmoothMap S T f) (hp : IsProper f),
      IntegralFormula o q f hf (degreeValue hS hT o q f hf hp) ∧
      FiberFormula o q f hf (degreeValue hS hT o q f hf hp)

end Specs.Geo06.ProperMapDegree
