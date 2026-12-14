import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakGradientField
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0109

/-! The test-function action of the distributional Laplacian in GEO-07,
C05.01, C05.04, and D03.13. The sign is `Δ = div grad`. -/

open Set TopologicalSpace MeasureTheory
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.ScalarData
open Geo0701.WeakLaplacianSpec

namespace Geo0701.WeakGradientSpec

universe u

section
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
variable (g : RiemannianMetric S) (U : Opens M)

local notation "vol" => P202.CutNullData.volume

/-- Green's identity for every weak gradient and every test on the open domain. -/
def integration_by_partsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    [PreconnectedSpace M] (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (U : Opens M) (f : M → ℝ) (G : (p : M) → TangentSpace S p),
    letI : MeasurableSpace M := borel M
    IsLeviCivita g C → 1 ≤ n → locallyLipschitz g U f → isWeakGradient g U f G →
    ∀ φ : GlobalSmooth S, isTest U φ →
      IntegrableOn (testPairing g G φ) U (vol g) ∧
      IntegrableOn (fun p => f p * laplacian g C φ p) U (vol g) ∧
      -(∫ p in (U : Set M), testPairing g G φ p ∂vol g) =
        ∫ p in (U : Set M), f p * laplacian g C φ p ∂vol g

/-- Distributional inequalities can be tested by putting the Laplacian on the test. -/
def le_iff_test_laplacianType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    [PreconnectedSpace M] (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (U : Opens M) (f h : M → ℝ),
    letI : MeasurableSpace M := borel M
    IsLeviCivita g C → 1 ≤ n → locallyLipschitz g U f →
    (weakLaplacianLE g U f h ↔
      LocallyIntegrableOn h U (vol g) ∧
        ∀ φ : GlobalSmooth S, isTest U φ → (∀ p ∈ U, 0 ≤ φ.val p) →
          IntegrableOn (fun p => f p * laplacian g C φ p) U (vol g) ∧
          IntegrableOn (fun p => h p * φ.val p) U (vol g) ∧
          (∫ p in (U : Set M), f p * laplacian g C φ p ∂vol g) ≤
            ∫ p in (U : Set M), h p * φ.val p ∂vol g)

/-- The corresponding equality holds on all real tests. -/
def eq_iff_test_laplacianType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    [PreconnectedSpace M] (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (U : Opens M) (f h : M → ℝ),
    letI : MeasurableSpace M := borel M
    IsLeviCivita g C → 1 ≤ n → locallyLipschitz g U f →
    (weakLaplacianEq g U f h ↔
      LocallyIntegrableOn h U (vol g) ∧
        ∀ φ : GlobalSmooth S, isTest U φ →
          IntegrableOn (fun p => f p * laplacian g C φ p) U (vol g) ∧
          IntegrableOn (fun p => h p * φ.val p) U (vol g) ∧
          (∫ p in (U : Set M), f p * laplacian g C φ p ∂vol g) =
            ∫ p in (U : Set M), h p * φ.val p ∂vol g)

def gradient_restrictType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (U V : Opens M) (f : M → ℝ)
    (G : (p : M) → TangentSpace S p),
    V ≤ U → isWeakGradient g U f G → isWeakGradient g V f G

def laplacian_restrictType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    [PreconnectedSpace M] (g : RiemannianMetric S) (U V : Opens M) (f h : M → ℝ),
    1 ≤ n → locallyLipschitz g U f → V ≤ U →
    (weakLaplacianLE g U f h → weakLaplacianLE g V f h) ∧
    (weakLaplacianEq g U f h → weakLaplacianEq g V f h)

def constantsType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (U : Opens M) (a : ℝ),
    isWeakGradient g U (fun _ => a) (fun _ => 0) ∧
      weakLaplacianEq g U (fun _ => a) 0

/-- Both distributional inequalities imply equality on all tests. -/
def eq_of_opposing_inequalitiesType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    [PreconnectedSpace M] (g : RiemannianMetric S) (U : Opens M) (f h : M → ℝ),
    1 ≤ n → locallyLipschitz g U f →
    weakLaplacianLE g U f h → weakLaplacianLE g U (-f) (-h) →
    weakLaplacianEq g U f h

end
end Geo0701.WeakGradientSpec
