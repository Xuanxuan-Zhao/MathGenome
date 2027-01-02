import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Operators
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geometry

noncomputable section
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.SymbolRules
variable {M : Manifold} {K : Type} [RCLike K] {E F : SmoothBundle M K} {m : ℕ}

def polynomial (P : DifferentialOperator E F m) (a x : M) (z : Fin M.dim → ℝ) :
    Matrix (Fin F.rank) (Fin E.rank) ℂ :=
  fun i j => ∑ w : Fin m → Fin M.dim,
    RCLike.map K ℂ (P.coeff a x m w i j) * ∏ l, Complex.I * (z (w l) : ℂ)

def change (E : SmoothBundle M K) (a b x : M) : Matrix (Fin E.rank) (Fin E.rank) ℂ :=
  fun i j => RCLike.map K ℂ (E.coord a x ((E.coord b x).symm (Pi.single j 1)) i)

def gram (h : E.Metric) (a x : M) : Matrix (Fin E.rank) (Fin E.rank) ℂ :=
  fun i j => RCLike.map K ℂ (h.h x ((E.coord a x).symm (Pi.single j 1))
    ((E.coord a x).symm (Pi.single i 1)))

def energy (h : E.Metric) (x : M) (u v : Fin E.rank → ℂ) : ℝ :=
  (∑ i, star (v i) * ((gram h x x).mulVec u i)).re

end IndexGeometry.GEO12.SymbolRules

namespace Specs.IndexGeometry.GEO12.SymbolRules
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.SymbolRules

def homogeneous : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E F : SmoothBundle M K} {m : ℕ}
    (P : DifferentialOperator E F m) (x : M) (ξ : Cotangent M x) (r : ℝ),
    P.symbolMatrix x (r • ξ) = (r : ℂ)^m • P.symbolMatrix x ξ

/-- Smooth polynomial in cotangent coordinates, with smooth coefficients. -/
def smooth : Prop :=
  ∀ {M : Manifold} {K : Type} [RCLike K] {E F : SmoothBundle M K} {m : ℕ}
    (P : DifferentialOperator E F m) (a : M) (i : Fin F.rank) (j : Fin E.rank),
    ContMDiffOn (M.model.prod 𝓘(ℝ, Model M)) 𝓘(ℝ, ℂ) ∞
      (fun p : M × Model M => polynomial P a p.1 p.2 i j)
      (operatorPatch E F a ×ˢ Set.univ)

def intrinsic : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {K : Type} [RCLike K] {E F : SmoothBundle M K} {m : ℕ}
    (P Q : DifferentialOperator E F m), P.act = Q.act →
    ∀ a x, x ∈ operatorPatch E F a → ∀ ξ : Cotangent M x,
    polynomial P a x (fun i => ξ (chartBasis a x i)) =
      change F a x x * Q.symbolMatrix x ξ * change E x a x

def independent : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {K : Type} [RCLike K] {E F : SmoothBundle M K} {m : ℕ}
    (P Q : DifferentialOperator E F m), P.act = Q.act → P.symbolMatrix = Q.symbolMatrix

def composition : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {K : Type} [RCLike K] {E F G : SmoothBundle M K}
    {m n : ℕ} (P : DifferentialOperator E F m) (Q : DifferentialOperator F G n),
    ∃ R : DifferentialOperator E G (m+n), R.act = Q.act.comp P.act ∧
      ∀ x (ξ : Cotangent M x), R.symbolMatrix x ξ = Q.symbolMatrix x ξ * P.symbolMatrix x ξ

def adjoints : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {K : Type} [RCLike K] {E F : SmoothBundle M K}
    {m : ℕ} (ρ : PositiveDensity M) (h : E.Metric) (g : F.Metric)
    (P : DifferentialOperator E F m),
    (∃ Q, FormalAdjoint ρ h g P Q) ∧
    ∀ Q, FormalAdjoint ρ h g P Q → ∀ x (ξ : Cotangent M x),
      gram h x x * Q.symbolMatrix x ξ = (P.symbolMatrix x ξ).conjTranspose * gram g x x

def uniform : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {K : Type} [RCLike K] {E : SmoothBundle M K}
    {m : ℕ} (g : RiemannianMetric M) (h : E.Metric) (P : DifferentialOperator E E m),
    (∀ x (ξ : Cotangent M x), ξ ≠ 0 → ∀ v, v ≠ 0 →
      0 < energy h x ((P.symbolMatrix x ξ).mulVec v) v) →
    ∃ c : ℝ, 0 < c ∧ ∀ x (ξ : Cotangent M x), ξ (Geometry.sharp g x ξ) = 1 →
      ∀ v, c * energy h x v v ≤ energy h x ((P.symbolMatrix x ξ).mulVec v) v
end Specs.IndexGeometry.GEO12.SymbolRules
