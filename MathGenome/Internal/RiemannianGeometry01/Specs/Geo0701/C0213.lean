import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.CottonChange
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeylDivergence

/-! Ricci–Weyl decomposition and conformal curvature, GEO-07-01 C02.13. -/

set_option autoImplicit false

namespace Geo0701.C0213.Specs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData
open LinearMap (BilinForm)
open MetricTensorAlgebra.Specs (CovariantFour IsAlgebraicCurvature IsTotallyTraceFree kulkarniNomizu)
open PseudoMetricData.Specs
open ConformalMetric.Specs (rescale)
open PseudoCovariantForms.Specs (cotton)
open WeylDivergence.Specs (weylDivergence)

universe u

/-- The Kulkarni–Nomizu product of symmetric forms has the curvature symmetries. -/
def kulkarniNomizu_symmetriesType : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] (A B : BilinForm ℝ V),
    A.IsSymm → B.IsSymm → IsAlgebraicCurvature (kulkarniNomizu A B)

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

local instance tangentFiniteDimensional (p : M) : FiniteDimensional ℝ (TangentSpace S p) :=
  (SmoothManifolds.tangent_dimension S p).1

/-- The explicit Schouten tensor and the covariant Weyl tensor give the unique
decomposition of the curvature at a point. -/
def Decomposition (g : PseudoMetric S) (C : Connection (tangentBundle S))
    (hn : 3 ≤ n) (p : M) : Prop :=
  let admissible (A : CovariantFour (TangentSpace S p) × BilinForm ℝ (TangentSpace S p)) :=
    IsAlgebraicCurvature A.1 ∧ IsTotallyTraceFree (g.form p) (g.nondegenerate p) A.1 ∧
      A.2.IsSymm ∧ curvatureForm g C p = A.1 + kulkarniNomizu A.2 (g.form p)
  schouten g C hn p = ((n : ℝ) - 2)⁻¹ •
    (ricci g C p - (scalarCurvature g C p / (2 * ((n : ℝ) - 1))) • g.form p) ∧
  admissible (weyl g C hn p, schouten g C hn p) ∧ ∃! A, admissible A

/-- The curvature identities for the Levi–Civita connections of a metric and
its conformal rescaling. All unhatted contractions use the original metric. -/
structure ConformalLaws (g : PseudoMetric S) (f : GlobalSmooth S)
    (C Ĉ : Connection (tangentBundle S)) : Prop where
  curvature : ∀ p, curvatureForm (rescale g f) Ĉ p =
    Real.exp (2 * f.val p) •
      (curvatureForm g C p - kulkarniNomizu (conformalCorrection g C f p) (g.form p))
  ricci : ∀ p, PseudoMetricData.Specs.ricci (rescale g f) Ĉ p =
    PseudoMetricData.Specs.ricci g C p - ((n : ℝ) - 2) • conformalCorrection g C f p -
      metricTrace g p (conformalCorrection g C f p) • g.form p
  scalar : ∀ p, scalarCurvature (rescale g f) Ĉ p = Real.exp (-(2 * f.val p)) *
    (scalarCurvature g C p - 2 * ((n : ℝ) - 1) * metricTrace g p (conformalCorrection g C f p))
  correctionTrace : ∀ p, metricTrace g p (conformalCorrection g C f p) =
    laplacian g C f p + ((n : ℝ) - 2) * gradientSquare g f p / 2
  gaussian : n = 2 → ∀ (p : M) (b : Module.Basis (Fin 2) ℝ (TangentSpace S p)),
    gaussianCurvature (rescale g f) Ĉ p b =
      Real.exp (-(2 * f.val p)) * (gaussianCurvature g C p b - laplacian g C f p)
  decomposition : ∀ (hn : 3 ≤ n) (p : M), Decomposition g C hn p
  schouten : ∀ (hn : 3 ≤ n) (p : M), PseudoMetricData.Specs.schouten (rescale g f) Ĉ hn p =
    PseudoMetricData.Specs.schouten g C hn p - conformalCorrection g C f p
  weyl : ∀ (hn : 3 ≤ n) (p : M), PseudoMetricData.Specs.weyl (rescale g f) Ĉ hn p =
    Real.exp (2 * f.val p) • PseudoMetricData.Specs.weyl g C hn p
  weyl_divergence : ∀ (hn : 3 ≤ n) (p : M) (x y t : TangentSpace S p),
    weylDivergence g C hn p x y t = ((n : ℝ) - 3) * cotton g C hn p x y t
  cotton_rescale : ∀ (hn : 3 ≤ n) (p : M) (x y t : TangentSpace S p),
    cotton (rescale g f) Ĉ hn p x y t =
      cotton g C hn p x y t - PseudoMetricData.Specs.weyl g C hn p ![x, y, t, gradient g f p]
  dimensionThree : ∀ (hn : 3 ≤ n), n = 3 →
    (∀ p, PseudoMetricData.Specs.weyl g C hn p = 0) ∧
    ∀ (p : M) (x y t : TangentSpace S p),
      cotton (rescale g f) Ĉ hn p x y t = cotton g C hn p x y t

/-- Every smooth nondegenerate metric and its rescaling have unique
Levi–Civita connections, and these realize all clauses of C02.13. -/
def conformal_curvatureType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    2 ≤ n → ∀ (g : PseudoMetric S) (f : GlobalSmooth S),
    (∃! C : Connection (tangentBundle S), IsLeviCivita g C) ∧
    (∃! Ĉ : Connection (tangentBundle S), IsLeviCivita (rescale g f) Ĉ) ∧
    ∀ (C Ĉ : Connection (tangentBundle S)),
      IsLeviCivita g C → IsLeviCivita (rescale g f) Ĉ → ConformalLaws g f C Ĉ

end Geo0701.C0213.Specs
