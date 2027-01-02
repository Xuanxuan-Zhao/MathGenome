import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.NormalBounds
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Pointed
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Intrinsic

noncomputable section
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.LeviCivitaData P202.GeodesicData P202.ExponentialData
open P202.MetricData P202.CurvatureData P202.CompleteExponentialData
open Filter Set
open scoped NNReal Topology
namespace IndexGeometry.GEO12.MetricLimit
open NormalBounds
variable {n : ℕ} {ρ : ℝ} {K : ℕ → ℝ}

structure Slice (n : ℕ) (ρ : ℝ) (K : ℕ → ℝ) where
  X : Type
  [top : TopologicalSpace X]
  [compact : CompactSpace X]
  [connected : ConnectedSpace X]
  S : SmoothManifold n .euclidean X
  g : P202.MetricData.RiemannianMetric S
  C : Connection (tangentBundle S)
  T : CurvatureTensor S
  F : CurveFamily (Phase S)
  lc : IsLeviCivita g C
  curv : RepresentsCurvature C T
  flow : P202.GeodesicData.IsMaximalFamily S C F
  normal : NormalRadius g F ρ
  bound : CurvatureBounds g C T K
  o : X

attribute [instance] Slice.top Slice.compact Slice.connected

def radial (v : Euclidean n) := Real.sqrt (∑ i, v i ^ 2)

def ChartMap (s : Slice n ρ K) (p : s.X) (f : Euclidean n → s.X) : Prop :=
  ∃ E : TangentSpace s.S p ≃ₗ[ℝ] Euclidean n, IsOrthonormalCoordinates s.g p E ∧
    ∃ c, IsNormalChart s.g s.F p E ρ c ∧
      ∀ v, f v = c.symm ⟨v, by simp [modelSet]⟩

def Inner {Y : Type} [MetricSpace Y] (a L : ℝ) (p : Y) (f : Euclidean n → Y) : Prop :=
  f 0 = p ∧ (∀ v, radial v ≤ a → dist (f v) p = radial v) ∧
  (∀ v w, radial v ≤ a → radial w ≤ a →
    dist v w ≤ L * dist (f v) (f w) ∧ dist (f v) (f w) ≤ L * dist v w) ∧
  f '' {v | radial v < a} = Metric.ball p a

def SeparatedNets (X : ℕ → Type) [∀ i, MetricSpace (X i)] (o : ∀ i, X i) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ≥0, 0 < ε → ∃ k : ℕ, ∀ i,
    ∃ N : Set (X i), Geo05.IsNet ε (Metric.closedBall (o i) R) N ∧ N.encard ≤ k ∧
      N.Pairwise (fun x y => (ε : ℝ) < dist x y)

def Maps (X : ℕ → Type) [∀ i, MetricSpace (X i)] (o : ∀ i, X i)
    {Y : Type} [MetricSpace Y] (p : Y) (u : ∀ i, X i → Y) : Prop :=
  ∃ (R : ℕ → ℝ) (δ : ℕ → ℝ≥0), Tendsto R atTop atTop ∧ Tendsto δ atTop (𝓝 0) ∧
    ∀ i, Geo05.IsPointedApproximation (o i) p (R i) (δ i) (fun x => u i x.val)

def Conclusion (s : ℕ → Slice n ρ K) [∀ i, MetricSpace (s i).X] : Prop :=
  (∀ i, ProperSpace (s i).X ∧ Geo05.LengthSpace (s i).X) ∧
  SeparatedNets (fun i => (s i).X) (fun i => (s i).o) ∧
  ∃ (φ : ℕ → ℕ) (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y) (p : Y),
    StrictMono φ ∧ Geo05.LengthSpace Y ∧
    Geo05.PointedApproxConverges (fun i => (s (φ i)).X) Y (fun i => (s (φ i)).o) p ∧
    ∃ (a L : ℝ) (q : ℕ → Y) (b : ∀ i, ℕ → (s (φ i)).X)
      (u : ∀ i, (s (φ i)).X → Y) (f : ∀ i, ℕ → Euclidean n → (s (φ i)).X)
      (h : ℕ → Euclidean n → Y),
      0 < a ∧ 4*a < ρ ∧ 0 < L ∧ q 0 = p ∧ DenseRange q ∧ (∀ i, b i 0 = (s (φ i)).o) ∧
      Maps (fun i => (s (φ i)).X) (fun i => (s (φ i)).o) p u ∧
      (∀ i j, ChartMap (s (φ i)) (b i j) (f i j) ∧ Inner a L (b i j) (f i j)) ∧
      ∀ j, Inner a L (q j) (h j) ∧
        Tendsto (fun i => dist (b i j) (s (φ i)).o) atTop (𝓝 (dist (q j) p)) ∧
        TendstoUniformlyOn (fun i v => u i (f i j v)) (h j) atTop {v | radial v ≤ a}

end IndexGeometry.GEO12.MetricLimit

namespace Specs.IndexGeometry.GEO12.MetricLimit
open _root_.IndexGeometry.GEO12.MetricLimit

def compactness : Prop :=
  ∀ (n : ℕ) (ρ : ℝ), 0 < ρ → ∀ (K : ℕ → ℝ) (s : ℕ → Slice n ρ K),
    ∃ m : ∀ i, MetricSpace (s i).X,
      (∀ i x y, @dist _ (m i).toDist x y = lengthDistance (s i).g x y) ∧
      @Conclusion n ρ K s m
end Specs.IndexGeometry.GEO12.MetricLimit
