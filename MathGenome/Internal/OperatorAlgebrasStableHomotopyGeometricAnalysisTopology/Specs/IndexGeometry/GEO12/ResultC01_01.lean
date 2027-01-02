import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SymbolRules

noncomputable section
namespace IndexGeometry.GEO12
open Operators

/-- Metric in the centered frame of the complexified fiber, conjugate-linear first. -/
def symbolInner {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}
    (h : E.Metric) (x : M) (u v : Fin E.rank → ℂ) : ℂ :=
  ((SymbolRules.gram h x x).mulVec v) ⬝ᵥ star u

def orthogonalSpaces {V : Type} [AddCommGroup V] [Module ℂ V]
    (g : V → V → ℂ) (U W : Submodule ℂ V) : Prop :=
  ∀ u ∈ U, ∀ w ∈ W, g u w = 0

def symbolSplitting {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    (f : U → U → ℂ) (g : V → V → ℂ) (h : W → W → ℂ)
    (a : U →ₗ[ℂ] V) (b : V →ₗ[ℂ] W) (exactHere : Prop) : Prop :=
  b.comp a = 0 ∧
  ∃ (aStar : V →ₗ[ℂ] U) (bStar : W →ₗ[ℂ] V),
    (∀ u v, f u (aStar v) = g (a u) v) ∧
    (∀ v w, g v (bStar w) = h (b v) w) ∧
    let H := LinearMap.ker b ⊓ LinearMap.ker aStar
    LinearMap.range a ⊔ H ⊔ LinearMap.range bStar = ⊤ ∧
    orthogonalSpaces g (LinearMap.range a) H ∧
    orthogonalSpaces g (LinearMap.range a) (LinearMap.range bStar) ∧
    orthogonalSpaces g H (LinearMap.range bStar) ∧
    (exactHere ↔ H = ⊥)
end IndexGeometry.GEO12

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Operators

def resultC01_01 : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {K : Type} [RCLike K] {n : ℕ}
    (C : FirstOrderComplex M K n) (_ρ : PositiveDensity M)
    (h : ∀ i, (C.B i).Metric) (x : M) (ξ : Cotangent M x) (j : Fin n),
    symbolSplitting (symbolInner (h (prev j)) x) (symbolInner (h j) x)
      (symbolInner (h (nextDeg j)) x)
      (C.symbolBlock x ξ (prev j) j) (C.symbolBlock x ξ j (nextDeg j))
      (C.ExactAt x ξ j)
end Specs.IndexGeometry.GEO12
