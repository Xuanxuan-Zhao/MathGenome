import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ConformalCurvature

/-! The Ricci, scalar, Schouten, and covariant Weyl transformation laws of C02.13. -/

namespace Geo0701.ConformalTraces.Specs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData
open Geo0701.PseudoMetricData.Specs
open Geo0701.ConformalMetric.Specs (rescale)

universe u

/-- The Ricci tensor of the rescaled metric in dimension at least two. -/
def ricci_rescaleType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S) (C Ĉ : Connection (tangentBundle S)),
    IsLeviCivita g C → IsLeviCivita (rescale g f) Ĉ → 2 ≤ n →
    ∀ p, ricci (rescale g f) Ĉ p =
      ricci g C p - ((n : ℝ) - 2) • conformalCorrection g C f p -
        (metricTrace g p (conformalCorrection g C f p)) • g.form p

/-- The scalar curvature of the rescaled metric in dimension at least two. -/
def scalarCurvature_rescaleType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S) (C Ĉ : Connection (tangentBundle S)),
    IsLeviCivita g C → IsLeviCivita (rescale g f) Ĉ → 2 ≤ n →
    ∀ p, scalarCurvature (rescale g f) Ĉ p = Real.exp (-(2 * f.val p)) *
      (scalarCurvature g C p - 2 * ((n : ℝ) - 1) * metricTrace g p (conformalCorrection g C f p))

/-- The Schouten tensor changes by subtraction of the conformal correction. -/
def schouten_rescaleType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S) (C Ĉ : Connection (tangentBundle S)),
    IsLeviCivita g C → IsLeviCivita (rescale g f) Ĉ → ∀ hn : 3 ≤ n,
    ∀ p, schouten (rescale g f) Ĉ hn p = schouten g C hn p - conformalCorrection g C f p

/-- With all four slots covariant, the Weyl tensor has conformal weight two. -/
def weyl_rescaleType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S) (C Ĉ : Connection (tangentBundle S)),
    IsLeviCivita g C → IsLeviCivita (rescale g f) Ĉ → ∀ hn : 3 ≤ n,
    ∀ p, weyl (rescale g f) Ĉ hn p = Real.exp (2 * f.val p) • weyl g C hn p

end Geo0701.ConformalTraces.Specs
