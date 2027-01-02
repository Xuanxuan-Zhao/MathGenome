import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SupportDistribution
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geodesics
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow

noncomputable section
open MeasureTheory Set
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.DistanceCutoff
open SupportDistribution Geometry RicciFlow

structure Profile (φ : ℝ → ℝ) (B : ℝ) : Prop where
  pos : 0 < B
  smooth : ContDiff ℝ ∞ φ
  decreasing : Antitone φ
  plateau : ∀ s ≤ 1, φ s = 1
  vanishes : ∀ s ≥ 2, φ s = 0
  slope : ∀ s, deriv φ s ^ 2 ≤ B * φ s
  bend : ∀ s, -(B * φ s) ≤ deriv (deriv φ) s

variable {M : Manifold}
open SmoothManifolds.AtlasData SmoothManifolds.MapData
open P202.CompletenessData P202.CompleteExponentialData

/-- Use any compatible boundaryless presentation, with the actual length infimum. -/
def CompleteDistance (g : RiemannianMetric M) (d : M → M → ℝ) : Prop :=
  ∃ (S : SmoothManifold M.dim .euclidean M)
    (m : P202.MetricData.RiemannianMetric S)
    (e : ∀ p, SmoothManifolds.TangentData.TangentSpace S p ≃ₗ[ℝ]
      SmoothManifolds.TangentData.TangentSpace M.presentation p),
    IsSmoothMap M.presentation S id ∧ IsSmoothMap S M.presentation id ∧
    (∀ p, SmoothManifolds.DifferentialData.IsDifferential S M.presentation id p
      (e p).toLinearMap) ∧
    (∀ p v w, P202.MetricData.pairing m p v w =
      g.g p ((Atlas.tangentEquiv M p).symm (e p v)) ((Atlas.tangentEquiv M p).symm (e p w))) ∧
    LengthMetricComplete m ∧ d = lengthDistance m

abbrev Space (n : ℕ) := Domain 1 n
variable {n : ℕ}
def time (z : Space n) := z.1 0
def dt (u : Space n → ℝ) (z : Space n) := fderiv ℝ u z (e 0, 0)
def region (I : Set ℝ) (p : M) : Set (Space M.dim) :=
  {z | time z ∈ interior I ∧ z.2 ∈ (Sobolev.chart p).target}
def matrix (g : ℝ → RiemannianMetric M) (p : M) : MetricField 1 M.dim :=
  fun z => Matrix.of fun i j =>
    let x := (Sobolev.chart p).symm z.2
    (g (time z)).g x (coordField p i x) (coordField p j x)

/-- Lower heat bound with the time derivative taken a.e. for locally Lipschitz u.
The test support can touch the level set delimiting the comparison region. -/
def Lower (U : Set (Space n)) (G : MetricField 1 n) (u b : Space n → ℝ)
    (A : Set (Space n)) : Prop :=
  ∀ ψ, test U ψ → tsupport ψ ⊆ A → (∀ z ∈ U, 0 ≤ ψ z) →
    (∫ z in U, -SupportDistribution.pairing G u ψ z * SupportDistribution.density G z) ≤
      ∫ z in U, (dt u z - b z) * ψ z * SupportDistribution.density G z

def Cut (U : Set (Space n)) (G : MetricField 1 n) (h err : Space n → ℝ) (K : ℝ) :=
  LocallyLipschitzOn U h ∧
  (∀ᵐ z ∂volume.restrict U, SupportDistribution.pairing G h h z ≤ K * h z) ∧
  ∀ ψ, test U ψ → (∀ z ∈ U, 0 ≤ ψ z) →
    (∫ z in U, SupportDistribution.pairing G h ψ z * SupportDistribution.density G z) ≤
      ∫ z in U, (err z - dt h z) * ψ z * SupportDistribution.density G z

def shift (H C t : ℝ) := 2*C*(Real.sqrt H - Real.sqrt (H-t))
def supRm (g : ℝ → RiemannianMetric M) (t : ℝ) := ⨆ x, rmNorm (g t) x

end IndexGeometry.GEO12.DistanceCutoff

namespace Specs.IndexGeometry.GEO12.DistanceCutoff
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.DistanceCutoff
open _root_.IndexGeometry.GEO12.RicciFlow _root_.IndexGeometry.GEO12.SupportDistribution

def profile : Prop := ∃ φ B, Profile φ B

def comparison : Prop :=
  ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧
  ∀ (M : Manifold) [ConnectedSpace M], M.model.boundary M = ∅ →
  ∀ (g : ℝ → RiemannianMetric M) (I : Set ℝ) (d : ℝ → M → M → ℝ),
  Convex ℝ I → IsFlow g I → (∀ t ∈ I, CompleteDistance (g t) (d t)) →
  (∀ J ⊆ I, IsCompact J → ∃ K : ℝ, ∀ t ∈ J, ∀ x, rmNorm (g t) x ≤ K) →
  ∀ q p : M,
  let U := region I p
  let G := matrix g p
  let r := fun z : Space M.dim => d (time z) q ((Sobolev.chart p).symm z.2)
  let c := C M.dim
  LocallyLipschitzOn U r ∧ (∀ᵐ z ∂volume.restrict U, SupportDistribution.pairing G r r z ≤ 1) ∧
  (∀ a : ℝ → ℝ, ContinuousOn a (interior I) → (∀ t ∈ interior I, 0 < a t) →
    Lower U G r (fun z => -c * (1 / a (time z) + a (time z) * supRm g (time z)))
      {z | a (time z) ≤ r z}) ∧
  (∀ K : ℝ, 0 ≤ K → (∀ t ∈ I, ∀ x, rmNorm (g t) x ≤ K) →
    Lower U G r (fun _ => -c * (1+K)) {z | 1 ≤ r z} ∧
    ∀ φ B, Profile φ B → ∀ L : ℝ, 1 ≤ L →
      Cut U G (fun z => φ (r z / L)) (fun _ => (B + (B+1)*c*(1+K)) / L) (B/L^2)) ∧
  ∀ H K : ℝ, 0 < H → 0 ≤ K → I ⊆ Ico 0 H →
    (∀ t ∈ I, ∀ x, rmNorm (g t) x ≤ K/(H-t)) →
    let C₀ := c*(1+K)
    let A := {z | Real.sqrt (H-time z) ≤ r z}
    let D := fun z => r z + shift H C₀ (time z)
    Lower U G r (fun z => -C₀ / Real.sqrt (H-time z)) A ∧
    Lower U G D (fun _ => 0) A ∧
    ∀ φ B, Profile φ B → ∀ L : ℝ, 0 < L → Real.sqrt H ≤ L - 2*C₀*Real.sqrt H →
      let h := fun z => φ (D z / L)
      Cut U G h (fun z => B/L^2 * h z) (B/L^2)
end Specs.IndexGeometry.GEO12.DistanceCutoff
