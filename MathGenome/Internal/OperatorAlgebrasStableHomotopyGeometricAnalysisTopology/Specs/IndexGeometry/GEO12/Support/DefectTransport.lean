import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DistanceCutoff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A05
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A02

noncomputable section
open MeasureTheory Set
open scoped Manifold
namespace IndexGeometry.GEO12.DefectTransport
open Geometry RicciFlow DistanceCutoff
local instance (M : Manifold) : MeasurableSpace M := borel M
variable {M : Manifold}

def distReal (m : RiemannianMetric M) (q x : M) := (distance m q x).toReal

def cutoff (g : ℝ → RiemannianMetric M) (q : M) (φ : ℝ → ℝ)
    (H C L t : ℝ) (x : M) :=
  φ ((distReal (g t) q x + shift H C t) / L)

def transportType : Prop :=
  ∃ φ B, Profile φ B ∧
  ∀ (M : Manifold) [ConnectedSpace M], Closed M →
  ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 < C ∧
  ∀ (g : ℝ → RiemannianMetric M) (H b Q β : ℝ),
  0 < b → b < H → 0 < Q → 0 < β →
  Real.sqrt H + 2*C*Real.sqrt H ≤ 1/20 →
  1 / Real.sqrt Q + 2*C*Real.sqrt H ≤ 1/20 →
  IsFlow g (Icc 0 b) → (∀ t ∈ Icc 0 b, ∀ x, rmNorm (g t) x ≤ K/(H-t)) →
  ∀ (V : ∀ t, Volume (g t)) (q : M) (u : ℝ → M → ℝ),
  KernelCompact.Kernel V 0 b q u →
  let a := b - 1/(2*Q)
  let v := fun t => defect (g t) (b-t) (potential (b-t) (u t))
  0 ≤ a →
  β ≤ (∫ x in {x | distReal (g a) q x < 1 / Real.sqrt Q}, -v a x ∂(V a).measure.μ) →
  ∀ L : ℝ, L = 1/10 ∨ L = 1/20 →
  let h := cutoff g q φ H C L
  (∀ p : M, let w := fun z : Space M.dim => h (time z) ((Sobolev.chart p).symm z.2)
    Cut (region (Icc 0 b) p) (matrix g p) w (fun z => B/L^2 * w z) (B/L^2)) ∧
  (∀ t ∈ Icc 0 b, ∀ x, MDifferentiableAt M.model 𝓘(ℝ, ℝ) (distReal (g t) q) x →
    gradSq (g t) (h t) x ≤ B/L^2 * h t x) ∧
  (∫ x, h 0 x * v 0 x ∂(V 0).measure.μ) ≤ -β * Real.exp (-(B/L^2)*H) ∧
  Real.exp (-(B/L^2)*b) ≤ ∫ x, h 0 x * u 0 x ∂(V 0).measure.μ

end IndexGeometry.GEO12.DefectTransport
