import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.WeakTest
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace YeChenII.QcPassSpec

open DiskSpec CoefficientSpec QcSpec WeakTestSpec

/-- Strong convergence on a finite-area coordinate set for uniformly bounded
coefficients converging in measure there. -/
def bounded_coefficients_L2_type : Prop :=
  ∀ (V : Set ℂ) (βj : ℕ → ℂ → ℂ) (β : ℂ → ℂ) (k : ℝ),
    planeArea V < ⊤ →
    (∀ n, AEStronglyMeasurable (βj n) (planeArea.restrict V)) →
    AEStronglyMeasurable β (planeArea.restrict V) →
    (∀ n, ∀ᵐ z ∂planeArea.restrict V, ‖βj n z‖ ≤ k) →
    TendstoInMeasure (planeArea.restrict V) βj atTop β →
    Tendsto (fun n => eLpNorm (βj n - β) 2 (planeArea.restrict V)) atTop (𝓝 0)

/-- The two coordinate derivatives are taken in the order (x,y). -/
def coordinateDirection : Fin 2 → ℂ := ![1, Complex.I]

/-- Weak passage on a fixed open coordinate subdomain after restriction
to an index tail and conversion of the chart bounds to ordinary L² bounds. -/
def plane_weak_limit_type : Prop :=
  ∀ (V : Opens ℂ) (u : ℕ → PlaneL2 ℂ V) (v : PlaneL2 ℂ V)
    (g : ℕ → GradientL2 ℂ (Fin 2) V) (C : ℝ)
    (βj : ℕ → ℂ → ℂ) (β : ℂ → ℂ) (k : ℝ),
    planeArea (V : Set ℂ) < ⊤ →
    0 ≤ C → Tendsto u atTop (𝓝 v) →
    (∀ n i, HasWeakPartial V (coordinateDirection i) (u n) (g n i)) →
    (∀ n, ‖g n‖ ≤ C) →
    (∀ n, AEStronglyMeasurable (βj n) (planeArea.restrict V)) →
    AEStronglyMeasurable β (planeArea.restrict V) →
    (∀ n, ∀ᵐ z ∂planeArea.restrict V, ‖βj n z‖ ≤ k) →
    TendstoInMeasure (planeArea.restrict V) βj atTop β →
    (∀ n, ∀ᵐ z ∂planeArea.restrict V,
      wirtingerBar (g n 0 z) (g n 1 z) = βj n z * wirtingerZ (g n 0 z) (g n 1 z)) →
    PlaneWeakBeltrami V β v

/-- Uniform convergence with the spherical distance adopted in the paper. -/
def UniformSphereLimit (Hj : ℕ → S → S) (H : S → S) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : S, sphericalDist (Hj n x) (H x) < ε

/-- Sobolev regularity and the common energy bound survive uniform convergence.
In particular this applies to a uniformly converging sequence of inverses. -/
def sphere_energy_limit_type : Prop :=
  ∀ (Hj : ℕ → S → S) (H : S → S) (Ej : ℕ → ℝ≥0∞) (E : ℝ≥0∞),
    E < ⊤ → (∀ n, HasSphereDirichletEnergy (Hj n) (Ej n)) →
    (∀ n, Ej n ≤ E) → UniformSphereLimit Hj H →
    ∃ e ≤ E, HasSphereDirichletEnergy H e

/-- The limiting equation holds in both conformal source charts and every
available target chart, with the same global energy bound. -/
def sphere_weak_limit_type : Prop :=
  ∀ (Hj : ℕ → S → S) (H : S → S) (Ej : ℕ → ℝ≥0∞) (E : ℝ≥0∞)
    (βj : ℕ → SphereCoefficient Set.univ) (β : SphereCoefficient Set.univ) (k : ℝ),
    E < ⊤ → (∀ n, HasSphereDirichletEnergy (Hj n) (Ej n)) →
    (∀ n, Ej n ≤ E) → UniformSphereLimit Hj H →
    k < 1 → (∀ n, ∀ᵐ x ∂sphericalArea, ‖βj n x‖ ≤ k) →
    TendstoInMeasure sphericalArea (fun n x => βj n x) atTop (fun x => β x) →
    (∀ n, SphereWeakBeltrami Set.univ (βj n) (Hj n)) →
    SphereWeakBeltrami Set.univ β H ∧ ∃ e ≤ E, HasSphereDirichletEnergy H e

end YeChenII.QcPassSpec
