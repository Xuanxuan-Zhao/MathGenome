import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.OrdinaryDensity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.StrongGradient

noncomputable section
open scoped Manifold Topology ContDiff
open MeasureTheory Filter Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.LengthFirst
open IndexGeometry.GEO12.OrdinaryDensity
namespace IndexGeometry.GEO12.Terminal
variable {M : Manifold}

def zeroDensity (T : ℝ) (p : M) (l : ℝ → M → ℝ) (t : ℝ) :=
  (connectedComponent p).indicator (density (T-t) (l t))

def First (g : ℝ → RiemannianMetric M) (T A : ℝ) (p : M) (l : ℝ → M → ℝ) :=
  ∀ a : M, ∀ᵐ z ∂volume.restrict (region p a T),
    let x := (extChartAt M.model a).symm z.2
    MDifferentiableAt M.model 𝓘(ℝ, ℝ) (l z.1) x ∧
    DifferentiableAt ℝ (fun s => l s x) z.1 ∧
    Real.sqrt (gradSq (g z.1) (l z.1) x) ≤
      A * ((Real.sqrt (T-z.1))⁻¹ + (distance (g z.1) p x).toReal / (T-z.1)) ∧
    -2 * deriv (fun s => l s x) z.1 + gradSq (g z.1) (l z.1) x -
      scalar (g z.1) x + l z.1 x / (T-z.1) = 0

open SupportDistribution
abbrev Z (n : ℕ) := Domain 1 n
def dt {n} (f : Z n → ℝ) (z : Z n) := deriv (fun s => f (fun _ => s, z.2)) (z.1 0)
def tau {n} (z : Z n) := -z.1 0
def gaussian {n} (f : Z n → ℝ) (z : Z n) :=
  (4 * Real.pi * tau z) ^ (-(n : ℝ) / 2) * Real.exp (-f z)

def Weak {n} (U : Set (Z n)) (G : MetricField 1 n) (F : Z n → ℝ) :=
  IntegrableOn (fun z => F z * SupportDistribution.density G z) U ∧
  0 ≤ ∫ z in U, F z * SupportDistribution.density G z

def Differential {n} (U : Set (Z n)) (G : MetricField 1 n) (R D f : Z n → ℝ) (A : ℝ) :=
  LocallyLipschitzOn U f ∧
  (∀ᵐ z ∂volume.restrict U, DifferentiableAt ℝ f z ∧
    Real.sqrt (SupportDistribution.pairing G f f z) ≤ A * ((Real.sqrt (tau z))⁻¹ + D z / tau z) ∧
    -2 * dt f z + SupportDistribution.pairing G f f z - R z + f z / tau z = 0) ∧
  ∀ φ, test U φ → (∀ z ∈ U, 0 ≤ φ z) →
    Weak U G (fun z => (SupportDistribution.pairing G f f z - R z + (n - f z) / tau z) * φ z +
      2 * SupportDistribution.pairing G f φ z) ∧
    Weak U G (fun z => (dt (gaussian f) z - R z * gaussian f z) * φ z -
      SupportDistribution.pairing G (gaussian f) φ z)

def scaledMetric (g : ℝ → RiemannianMetric M) (T r : ℝ) (e : Model M → M) :
    MetricField 1 M.dim := fun z =>
  let L := mfderiv 𝓘(ℝ, Model M) M.model e z.2
  Matrix.of fun i j => r * (g (T + z.1 0 / r)).g (e z.2)
    (L (SupportDistribution.e i)) (L (SupportDistribution.e j))

def CompactLimit {n} (U : Set (Z n)) (F : ℕ → Z n → ℝ) (f : Z n → ℝ) :=
  ∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn F f atTop K

/-- Local form on any fixed spatial comparison chart. Only C⁰ convergence
of the metric, scalar curvature and functions is requested. D may be any
continuous local asymptotic upper bound for the rescaled base distance. -/
def Charts (g : ℝ → RiemannianMetric M) (T A : ℝ) (p : M) (l : ℝ → M → ℝ) :=
  ∀ (O : Set (Model M)) (I : Set ℝ), IsOpen O → IsOpen I → I ⊆ Iio 0 →
  ∀ (r : ℕ → ℝ) (e : ℕ → Model M → M), (∀ k, 0 < r k) →
    (∀ k, ∀ s ∈ I, 0 < T + s / r k) →
    (∀ k, MapsTo (e k) O (connectedComponent p) ∧ InjOn (e k) O ∧
      ContMDiffOn 𝓘(ℝ, Model M) M.model ∞ (e k) O ∧
      ∀ x ∈ O, Function.Bijective (mfderiv 𝓘(ℝ, Model M) M.model (e k) x)) →
    let U : Set (Z M.dim) := ((fun t : V 1 => t 0) ⁻¹' I) ×ˢ O
    ∀ (G : MetricField 1 M.dim) (R D f : Z M.dim → ℝ),
    Regular U G → ContinuousOn R U → ContinuousOn D U →
    (∀ i j, CompactLimit U (fun k z => scaledMetric g T (r k) (e k) z i j)
      (fun z => G z i j)) →
    CompactLimit U (fun k z => scalar (g (T + z.1 0 / r k)) (e k z.2) / r k) R →
    (∀ K, IsCompact K → K ⊆ U → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ z ∈ K,
      Real.sqrt (r k) * (distance (g (T + z.1 0 / r k)) p (e k z.2)).toReal ≤ D z + ε) →
    CompactLimit U (fun k z => l (T + z.1 0 / r k) (e k z.2)) f →
    Differential U G R D f A
end IndexGeometry.GEO12.Terminal

namespace Specs.IndexGeometry.GEO12.Terminal
open _root_.IndexGeometry.GEO12.Terminal
local instance (M : Manifold) : MeasurableSpace M := borel M

def compactness : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
  Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
  ∀ (p : M) (b : ℕ → ℝ), (∀ k, b k ∈ Ioo 0 T) → StrictMono b → Tendsto b atTop (𝓝 T) →
  ∃ (u : ℕ → ℕ) (l : ℝ → M → ℝ), StrictMono u ∧
    TendstoLocallyUniformlyOn (fun i (z : ℝ × M) => ordinary g (b (u i)) p z.1 z.2)
      (fun z => l z.1 z.2) atTop (Ioo 0 T ×ˢ connectedComponent p)

def growth : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
  Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
  ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ (p : M) (l : ℝ → M → ℝ), Singular g T p l →
  ∀ t ∈ Ioo 0 T, ∀ x ∈ connectedComponent p,
    let q := (distance (g t) p x).toReal ^ 2 / (T-t)
    c * q - B ≤ l t x ∧ l t x ≤ B * (1 + q)

def regularity : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
  Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
  ∀ (p : M) (l : ℝ → M → ℝ), Singular g T p l →
  ∀ a, LocallyLipschitzOn (region p a T) (chartPull a l)

def differential : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
  Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
  ∃ A : ℝ, 0 < A ∧ ∀ (p : M) (l : ℝ → M → ℝ), Singular g T p l →
  First g T A p l ∧ Trace g T p l ∧ Subsolution g T p (zeroDensity T p l)

def massBound : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
  Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
  ∀ (p : M) (l : ℝ → M → ℝ), Singular g T p l →
  ∀ (V : ∀ t, Volume (g t)), ∀ t ∈ Ioo 0 T,
    Integrable (zeroDensity T p l t) (V t).measure.μ ∧
    (∫ x, zeroDensity T p l t x ∂(V t).measure.μ) ≤ 1

def pointed : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
  Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
  ∃ A : ℝ, 0 < A ∧ ∀ (p : M) (l : ℝ → M → ℝ), Singular g T p l →
  Charts g T A p l
end Specs.IndexGeometry.GEO12.Terminal
