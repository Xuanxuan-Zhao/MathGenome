import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MetricLimit

noncomputable section
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ExponentialData P202.MetricData P202.CompleteExponentialData
open Filter Set Metric
open scoped Topology ContDiff
namespace IndexGeometry.GEO12.LimitAtlas
open MetricLimit NormalBounds
variable {n : ℕ} {ρ : ℝ} {K : ℕ → ℝ} {Y : Type} [MetricSpace Y]

def disk (n : ℕ) (a : ℝ) := {x : Euclidean n | radial x < a}

def overlap (a : ℝ) (f : Euclidean n → Y) (q : Y) :=
  disk n a ∩ f ⁻¹' ball q a

def changeOfChart (a : ℝ) (f g : Euclidean n → Y) (x : Euclidean n) :=
  Function.invFunOn g (disk n a) (f x)

structure Series {X : ℕ → Type} [∀ i, MetricSpace (X i)] (o : ∀ i, X i)
    (p : Y) (u : ∀ i, X i → Y) (a L : ℝ) where
  b : ∀ i, X i
  q : Y
  f : ∀ i, Euclidean n → X i
  h : Euclidean n → Y
  inner : ∀ i, Inner a L (b i) (f i)
  limit : Inner a L q h
  centers : Tendsto (fun i => dist (b i) (o i)) atTop (𝓝 (dist q p))
  uniform : TendstoUniformlyOn (fun i v => u i (f i v)) h atTop {v | radial v ≤ a}

def uniformOverlap : Prop :=
  ∀ {n : ℕ} {X : ℕ → Type} [∀ i, MetricSpace (X i)] {Y : Type} [MetricSpace Y]
    {o : ∀ i, X i} {p : Y} {u : ∀ i, X i → Y} {a L : ℝ},
    0 < a → 0 < L → Maps X o p u → ∀ F G : Series (n := n) o p u a L,
    ∀ A, IsCompact A → A ⊆ overlap a F.h G.q →
      (∀ᶠ i in atTop, A ⊆ overlap a (F.f i) (G.b i)) ∧
      TendstoUniformlyOn (fun i => changeOfChart a (F.f i) (G.f i))
        (changeOfChart a F.h G.h) atTop A

def smoothOnCompacts {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set (Euclidean n)) (f : ℕ → Euclidean n → E) (h : Euclidean n → E) : Prop :=
  ContDiffOn ℝ ∞ h D ∧ ∀ A, IsCompact A → A ⊆ D →
    (∀ᶠ i in atTop, ∀ x ∈ A, ContDiffAt ℝ ∞ (f i) x) ∧
    ∀ k : ℕ, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ k (f i))
      (iteratedFDeriv ℝ k h) atTop A

def realization (s : ℕ → Slice n ρ K) [∀ i, MetricSpace (s i).X] (p : Y)
    (u : ∀ i, (s i).X → Y) (a L : ℝ)
    (F : ℕ → Series (n := n) (fun i => (s i).o) p u a L) : Prop :=
  ∃ (S : SmoothManifold n .euclidean Y) (g : P202.MetricData.RiemannianMetric S)
    (c : ℕ → ModelChart n .euclidean Y) (hc : ∀ j, c j ∈ S.smoothStructure.val)
    (d : ∀ i, ℕ → ModelChart n .euclidean (s i).X)
    (hd : ∀ i j, d i j ∈ (s i).S.smoothStructure.val),
    (∀ x y, lengthDistance g x y = dist x y) ∧ CompleteSpace Y ∧
    (∀ j, (c j).source = ball (F j).q a ∧
      (c j).target = {v | radial v.val < a} ∧
      (∀ v ∈ disk n a, (c j).symm ⟨v,by simp [modelSet]⟩ = (F j).h v) ∧
      (∀ i, (∃ E : TangentSpace (s i).S ((F j).b i) ≃ₗ[ℝ] Euclidean n,
        IsOrthonormalCoordinates (s i).g ((F j).b i) E ∧
        IsNormalChart (s i).g (s i).F ((F j).b i) E ρ (d i j)) ∧
        ∀ v, (d i j).symm ⟨v,by simp [modelSet]⟩ = (F j).f i v) ∧
      ∀ r t, smoothOnCompacts (disk n a)
        (fun i x => coefficients (s i).g (d i j) (hd i j) x r t)
        (fun x => coefficients g (c j) (hc j) x r t)) ∧
    ∀ j k, smoothOnCompacts (overlap a (F j).h (F k).q)
      (fun i => changeOfChart a ((F j).f i) ((F k).f i))
      (changeOfChart a (F j).h (F k).h)

def extraction : Prop :=
  ∀ (n : ℕ) (ρ : ℝ), 0 < ρ → ∀ (K : ℕ → ℝ) (s : ℕ → Slice n ρ K),
  ∃ (φ : ℕ → ℕ) (m : ∀ i, MetricSpace (s (φ i)).X)
    (Y : Type) (_ : MetricSpace Y) (_ : ProperSpace Y) (p : Y)
    (u : ∀ i, (s (φ i)).X → Y) (a L : ℝ)
    (F : ℕ → Series (n := n) (fun i => (s (φ i)).o) p u a L),
    StrictMono φ ∧ (∀ i x y, @dist _ (m i).toDist x y = lengthDistance (s (φ i)).g x y) ∧
    Geo05.LengthSpace Y ∧ Maps (fun i => (s (φ i)).X) (fun i => (s (φ i)).o) p u ∧
    0 < a ∧ 4*a < ρ ∧ 0 < L ∧ (F 0).q = p ∧ (∀ i, (F 0).b i = (s (φ i)).o) ∧
    DenseRange (fun j => (F j).q) ∧ realization (fun i => s (φ i)) p u a L F

end IndexGeometry.GEO12.LimitAtlas

namespace Specs.IndexGeometry.GEO12.LimitAtlas
def overlapType : Prop := _root_.IndexGeometry.GEO12.LimitAtlas.uniformOverlap
def extractionType : Prop := _root_.IndexGeometry.GEO12.LimitAtlas.extraction
end Specs.IndexGeometry.GEO12.LimitAtlas
