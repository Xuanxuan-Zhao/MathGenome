import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Conformal

noncomputable section
open MeasureTheory
open scoped ContDiff
namespace IndexGeometry.GEO12.Conformal

variable {n : ℕ}

/-- Weak H¹ in a whole stereographic chart, locally on every compact set. -/
def chartH1 (u : E n → ℝ) (D : E n → E n) : Prop :=
  (∀ K, IsCompact K → MemLp u 2 (volume.restrict K)) ∧
  ∀ i, (∀ K, IsCompact K → MemLp (fun x => D x i) 2 (volume.restrict K)) ∧
    ∀ φ : E n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, D x i * φ x) = -(∫ x, u x * fderiv ℝ φ x (Pi.single i 1))

/-- Opposite stereographic charts overlap by inversion. The value at
the origin of the second chart is immaterial for weak derivatives. -/
def roundH1 (u : E n → ℝ) (D : E n → E n) : Prop :=
  chartH1 u D ∧ ∃ (v : E n → ℝ) (D' : E n → E n) (δ : ℝ), 0 < δ ∧ CompactH1 v D' ∧
    ∀ x : E n, 0 < x ⬝ᵥ x → x ⬝ᵥ x < δ → v x = u ((x ⬝ᵥ x)⁻¹ • x)

def roundValues (n : ℕ) : Set ℝ :=
  {r | ∃ (u : E n → ℝ) (D : E n → E n), roundH1 u D ∧ ¬ (u =ᵐ[volume] 0) ∧ r = roundQuotient u D}

def sphereY (n : ℕ) := sInf (roundValues n)

end IndexGeometry.GEO12.Conformal

namespace Specs.IndexGeometry.GEO12.SharpSobolev
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Conformal
local instance (M : Manifold) : MeasurableSpace M := borel M

def positive : Prop := ∀ n : ℕ, 3 ≤ n → 0 < sphereY n

def euclidean : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (w : E n → ℝ) G, CompactH1 w G →
    Integrable (fun x => |w x| ^ p n) volume ∧
    sphereY n * (∫ x, |w x| ^ p n) ^ (2 / p n) ≤ a n * ∫ x, G x ⬝ᵥ G x

def sharp : Prop :=
  ∀ M : Manifold, Closed M → 3 ≤ M.dim → ∀ (g : RiemannianMetric M) μ,
    Volume g μ → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ u G, H1 g μ u G →
    Integrable (fun x => |u x| ^ p M.dim) μ ∧
    (∫ x, |u x| ^ p M.dim ∂μ) ^ (2 / p M.dim) ≤
      (a M.dim / sphereY M.dim + ε) * (∫ x, g.g x (G x) (G x) ∂μ) +
      C * ∫ x, u x ^ 2 ∂μ

end Specs.IndexGeometry.GEO12.SharpSobolev
