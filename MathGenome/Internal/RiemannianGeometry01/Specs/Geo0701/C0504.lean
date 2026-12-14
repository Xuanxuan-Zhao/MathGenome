import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakLaplacian
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LocalScalarCalculus

/-! GEO-07 C05.04: weak harmonic regularity and the strong minimum principle. -/

set_option autoImplicit false

namespace Geo0701.C0504Spec

open TopologicalSpace
open SmoothManifolds.AtlasData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
open Geo0701.WeakLaplacianSpec
open Specs.Geo0701.LocalScalarCalculus Specs.Geo0701.LocalScalar

universe u

/-- On an open domain a locally Lipschitz weakly harmonic function is smooth
and its classical Laplace–Beltrami operator vanishes. -/
def weak_harmonic_regularityType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}, 2 ≤ n →
    ∀ (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (U : Opens M) (f : M → ℝ),
      locallyLipschitz g U f → weakLaplacianEq g U f 0 →
      ∀ p ∈ U, SmoothAt (S := S) f p ∧ laplacianValue g C f p = 0

/-- A locally Lipschitz distributional supersolution attaining its minimum on
a connected open domain equals that minimum throughout the domain. -/
def strong_minimum_principleType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M}, 2 ≤ n →
    ∀ (g : RiemannianMetric S) (U : Opens M) (f : M → ℝ),
      IsPreconnected (U : Set M) →
      locallyLipschitz g U f → weakLaplacianLE g U f 0 →
      ∀ z ∈ U, (∀ x ∈ U, f z ≤ f x) → ∀ x ∈ U, f x = f z

end Geo0701.C0504Spec
