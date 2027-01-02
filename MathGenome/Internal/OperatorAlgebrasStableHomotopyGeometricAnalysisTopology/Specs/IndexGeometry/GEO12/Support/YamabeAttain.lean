import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SharpSobolev

noncomputable section
open MeasureTheory
namespace IndexGeometry.GEO12.Conformal
open Geometry
local instance (M : Manifold) : MeasurableSpace M := borel M
variable {M : Manifold} (g : RiemannianMetric M) (μ : Measure M)

def yamabeValues : Set ℝ :=
  {r | ∃ u G, H1 g μ u G ∧ ¬ (u =ᵐ[μ] 0) ∧ r = quotient g μ u G}

def yamabe := sInf (yamabeValues g μ)

def WeakEuler (Y : ℝ) (u : M → ℝ) (G : TangentField M) : Prop :=
  ∀ φ F, H1 g μ φ F →
    Integrable (fun x => g.g x (G x) (F x)) μ ∧
    Integrable (fun x => scalar g x * u x * φ x) μ ∧
    Integrable (fun x => u x ^ (p M.dim - 1) * φ x) μ ∧
    (∫ x, a M.dim * g.g x (G x) (F x) + scalar g x * u x * φ x ∂μ) =
      Y * ∫ x, u x ^ (p M.dim - 1) * φ x ∂μ

end IndexGeometry.GEO12.Conformal

namespace Specs.IndexGeometry.GEO12.YamabeAttain
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Conformal
local instance (M : Manifold) : MeasurableSpace M := borel M

def attain : Prop :=
  ∀ M : Manifold, Closed M → ConnectedSpace M → 3 ≤ M.dim →
    ∀ (g : RiemannianMetric M) μ, Volume g μ → yamabe g μ < sphereY M.dim →
    ∃ u G, H1 g μ u G ∧ (∀ᵐ x ∂μ, 0 ≤ u x) ∧
      (∫ x, |u x| ^ p M.dim ∂μ) = 1 ∧
      IsLeast (yamabeValues g μ) (quotient g μ u G) ∧
      quotient g μ u G = yamabe g μ ∧ WeakEuler g μ (yamabe g μ) u G

end Specs.IndexGeometry.GEO12.YamabeAttain
