import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C15.OrientedManifoldAndDensityIntegrals

/-! R057-D04-137. Finite localization by weights defined on the manifold. -/
open Set
open scoped ContDiff BigOperators
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C14.EmbeddedManifoldCharts.Model
open Specs.D04.C14.OrientationsAndChartSigns.Model
open Specs.D04.C14.MetricTopFormsAndDensities.Model
open Specs.D04.C15.OrientedManifoldAndDensityIntegrals.Model

namespace Specs.NotesR057.D04.U137

def intrinsicTopProductType : Prop :=
  ∀ {r : ℕ∞ω} {k n : ℕ} {M : Set (E n)} (η : TangentTopField r k M),
    ContinuousTopField η → IsCompact (topSupport η) → ∀ w : M → ℝ, Continuous w →
    ContinuousTopField (r := r) (k := k) (M := M) (fun x => w x • η x) ∧
    IsCompact (topSupport (r := r) (k := k) (M := M) (fun x => w x • η x))

def intrinsicDensityProductType : Prop :=
  ∀ {n : ℕ} {M : Set (E n)} (ρ : DensityField M),
    Continuous ρ → HasCompactSupport ρ → ∀ w : M → ℝ, Continuous w →
    Continuous (fun x => w x * ρ x) ∧ HasCompactSupport (fun x => w x * ρ x)

def intrinsicOrientedLocalizationType : Prop :=
  ∀ {r : ℕ∞ω} {k n : ℕ} {M : Set (E n)}
    (o : PositiveManifoldOrientation r k M) (η : TangentTopField r k M),
    ContinuousTopField η → IsCompact (topSupport η) →
    ∀ {m : ℕ} (w : Fin m → M → ℝ), (∀ j, Continuous (w j)) →
    (∀ x : M, η x ≠ 0 → ∑ j, w j x = 1) →
    ∀ (P : SignedChartPartition o (topSupport η))
      (Q : (j : Fin m) → SignedChartPartition o (topSupport (fun x => w j x • η x))),
    orientedIntegral η P = ∑ j, orientedIntegral (fun x => w j x • η x) (Q j)

def intrinsicDensityLocalizationType : Prop :=
  ∀ {r : ℕ∞ω} {k n : ℕ} {M : Set (E n)}, IsEmbeddedManifold r k M →
    ∀ ρ : DensityField M, Continuous ρ → HasCompactSupport ρ →
    ∀ {m : ℕ} (w : Fin m → M → ℝ), (∀ j, Continuous (w j)) →
    (∀ x : M, ρ x ≠ 0 → ∑ j, w j x = 1) →
    ∀ (P : ChartPartition r k M (tsupport ρ))
      (Q : (j : Fin m) → ChartPartition r k M (tsupport (fun x : M => w j x * ρ x))),
    densityIntegral ρ P = ∑ j, densityIntegral (fun x : M => w j x * ρ x) (Q j)

def intrinsicZeroLocalizationType : Prop :=
  ∀ {r : ℕ∞ω} {n : ℕ} {M : Set (E n)}, IsEmbeddedManifold r 0 M →
    ∀ (o : ZeroManifoldOrientation M) (f : M → ℝ), HasCompactSupport f →
    ∀ {m : ℕ} (w : Fin m → M → ℝ), (∀ x, f x ≠ 0 → ∑ j, w j x = 1) →
    zeroIntegral o f = ∑ j, zeroIntegral o (fun x => w j x * f x)

def intrinsicZeroDensityLocalizationType : Prop :=
  ∀ {r : ℕ∞ω} {n : ℕ} {M : Set (E n)}, IsEmbeddedManifold r 0 M →
    ∀ ρ : DensityField M, Continuous ρ → HasCompactSupport ρ →
    ∀ {m : ℕ} (w : Fin m → M → ℝ), (∀ j, Continuous (w j)) →
    (∀ x : M, ρ x ≠ 0 → ∑ j, w j x = 1) →
    ∀ P : ChartPartition r 0 M (tsupport ρ),
    densityIntegral ρ P = (∑ᶠ x : M, ρ x) ∧
    (∑ᶠ x : M, ρ x) = ∑ j, (∑ᶠ x : M, w j x * ρ x)

end Specs.NotesR057.D04.U137
