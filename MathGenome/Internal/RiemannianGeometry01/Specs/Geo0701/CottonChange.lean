import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.CottonHessian
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ConformalTraces

set_option autoImplicit false

namespace Geo0701.CottonChange.Specs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData
open Geo0701.PseudoMetricData.Specs
open Geo0701.PseudoCovariantForms.Specs (FormFamily IsSmooth exteriorDerivative cotton)
open Geo0701.CottonHessian.Specs (gradientWedge)
open Geo0701.ConformalMetric.Specs (rescale)

universe u

/-- Alternated covariant differentiation of a smooth symmetric form under
the conformal change of Levi–Civita connection. -/
def exteriorDerivative_rescaleType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S) (C Ĉ : Connection (tangentBundle S)),
    IsLeviCivita g C → IsLeviCivita (rescale g f) Ĉ → 3 ≤ n →
    ∀ (B : FormFamily S), IsSmooth B → (∀ p, (B p).IsSymm) →
    ∀ (p : M) (x y t : TangentSpace S p),
      exteriorDerivative Ĉ B p x y t =
        exteriorDerivative C B p x y t + gradientWedge g f B p x y t

/-- The corrected Schouten tensor is a smooth symmetric form. -/
def schouten_sub_correctionType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S) (C : Connection (tangentBundle S)),
    IsLeviCivita g C → ∀ hn : 3 ≤ n,
    IsSmooth (schouten g C hn - conformalCorrection g C f) ∧
      ∀ p, ((schouten g C hn - conformalCorrection g C f) p).IsSymm

/-- In the Cotton change law the raised differential is inserted in the
last slot of the original covariant Weyl tensor. -/
def cotton_rescaleType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S) (C Ĉ : Connection (tangentBundle S)),
    IsLeviCivita g C → IsLeviCivita (rescale g f) Ĉ → ∀ hn : 3 ≤ n,
    ∀ (p : M) (x y t : TangentSpace S p),
      cotton (rescale g f) Ĉ hn p x y t =
        cotton g C hn p x y t - weyl g C hn p ![x, y, t, gradient g f p]

end Geo0701.CottonChange.Specs
