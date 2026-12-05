import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CompactFormComplex
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedIntegration
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.DeRham.CompactSupportEuclidean

/-! The Euclidean part of GEO-06 C05.07, with the global signed integral
of C05.03 and the full compact de Rham complex. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

namespace Specs.Geo06.EuclideanCompactCohomology

open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.OrientationData
  _root_.SmoothManifolds.CompactSupportData _root_.SmoothManifolds.DeRhamData
  _root_.SmoothManifolds.EuclideanCompactData _root_.SmoothManifolds.LocalIntegrationData
open Specs.Geo06.DeRhamComplex (CanonicalCalculus)

attribute [local irreducible] _root_.SmoothManifolds.TangentData.smoothGermAlgebra
  _root_.SmoothManifolds.TangentData.pointDerivations

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

/-- The ordered global coordinate frame is positive. This uses the sign
of the empty frame at a point in dimension zero. -/
def IsStandardOrientation (P : Presentation n M) (o : Orientation P.manifold) : Prop :=
  ∃ s : SignedCharts P.manifold, RepresentsSignedCharts o.val s ∧
    ∀ p : P.chart.source, s.sign P.chart P.chart_mem p = true

/-- The calculation applies to actual Euclidean space with its identity
coordinates and their positive orientation in every dimension. -/
def standard_data_existsType : Prop :=
  ∀ n : ℕ, ∃ (P : Presentation n (ModelSpace n .euclidean)) (o : Orientation P.manifold),
    P.chart = OpenPartialHomeomorph.refl _ ∧ IsStandardOrientation P o ∧
    ∃ (C : CotangentBundle P.manifold) (B : ∀ k, FormBundle C k)
      (K : CanonicalCalculus C B), Nonempty (CompactCalculus K.val ⊤)

variable {P : Presentation n M} {C : CotangentBundle P.manifold}
  {B : ∀ k, FormBundle C k} {K : CanonicalCalculus C B}

/-- The total coordinate integral is the global oriented integral of the
same intrinsic field. Each compact smooth top form admits this packaging. -/
def integral_agreesType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (P : Presentation n M)
    {C : CotangentBundle P.manifold} {B : ∀ k, FormBundle C k}
    {K : CanonicalCalculus C B} (D : CompactCalculus K.val ⊤)
    (o : Orientation P.manifold), IsStandardOrientation P o →
    ∀ ω : D.complex.Obj n,
      ∃ η : CompactTopForm P.manifold, η.field = (D.inclusion.map n ω).val ∧
        OrientedIntegration.integralValue o η = totalIntegral P D ω

/-- A primitive is smooth and compactly supported in the full complex.
In degree zero the incoming differential has zero image. -/
def HasCompactPrimitive (K : CanonicalCalculus C B) :
    (k : ℕ) → K.val.forms k → Prop
  | 0, ω => ω = 0
  | k + 1, ω => ∃ η : K.val.forms k, IsCompact (sectionSupport η.val) ∧ K.val.d k η = ω

/-- Cohomology vanishes in every integer degree other than the dimension.
In the top degree the linear equivalence sends the class of a form to
its global oriented integral, and the integral detects compact exactness. -/
def calculationType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (P : Presentation n M)
    {C : CotangentBundle P.manifold} {B : ∀ k, FormBundle C k}
    {K : CanonicalCalculus C B} (D : CompactCalculus K.val ⊤)
    (o : Orientation P.manifold), IsStandardOrientation P o →
    (∀ k : ℤ, k ≠ (n : ℤ) → Subsingleton (CompactFormComplex.cohomologyZValue D k)) ∧
    (∃ e : CompactFormComplex.cohomologyValue D n ≃ₗ[ℝ] ℝ,
      ∀ (ω : D.complex.closed n) (η : CompactTopForm P.manifold),
        η.field = (D.inclusion.map n ω.val).val →
        e (D.complex.classOf n ω) = OrientedIntegration.integralValue o η) ∧
    (∀ (ω : D.complex.Obj n) (η : CompactTopForm P.manifold),
      η.field = (D.inclusion.map n ω).val →
      (OrientedIntegration.integralValue o η = 0 ↔ ω ∈ D.complex.exact n) ∧
      (OrientedIntegration.integralValue o η = 0 ↔
        HasCompactPrimitive K n (D.inclusion.map n ω)))

end Specs.Geo06.EuclideanCompactCohomology
