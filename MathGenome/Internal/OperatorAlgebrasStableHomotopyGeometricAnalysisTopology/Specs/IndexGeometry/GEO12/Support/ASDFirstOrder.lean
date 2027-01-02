import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Operators

open scoped Manifold ContDiff
namespace Specs.IndexGeometry.GEO12.ASD
open _root_.IndexGeometry.GEO12

def eval_surjective : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (E : SmoothBundle M ℂ) (x : M),
    Function.Surjective (fun s : E.sections => s.val x)

def firstOrder : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {E F : SmoothBundle M ℂ}
    (J : E.sections →ₗ[ℂ] F.sections),
    (∀ (x : M) (f : M → ℝ), ContMDiff M.model 𝓘(ℝ) ∞ f → f x = 0 →
      ∀ s t : E.sections, (∀ y, t.val y = (f y : ℂ) • s.val y) →
      (s.val x = 0 ∨ ∀ v, Geometry.d f x v = 0) → (J t).val x = 0) →
    ∃ P : DifferentialOperator E F 1, P.act = J ∧
      ∀ (x : M) (f : M → ℝ), ContMDiff M.model 𝓘(ℝ) ∞ f → f x = 0 →
      ∀ s t : E.sections, (∀ y, t.val y = (f y : ℂ) • s.val y) →
      ∀ ξ : Cotangent M x, (∀ v, Geometry.d f x v = ξ v) →
        P.symbol x ξ (s.val x) = Complex.I • (J t).val x

def elliptic_of_symbol : Prop :=
  ∀ {M : Manifold} {E F : SmoothBundle M ℂ} (P : DifferentialOperator E F 1),
    (∀ x (ξ : Cotangent M x), ξ ≠ 0 → Function.Bijective (P.symbol x ξ)) → P.Elliptic

end Specs.IndexGeometry.GEO12.ASD
