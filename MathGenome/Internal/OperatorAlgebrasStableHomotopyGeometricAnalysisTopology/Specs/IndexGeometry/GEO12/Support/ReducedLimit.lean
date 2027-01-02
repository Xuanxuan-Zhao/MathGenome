import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A01
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Pointed
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.OrdinaryChartCalculus

noncomputable section
open scoped Manifold Topology ENNReal
open MeasureTheory Filter Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.Pointed
open IndexGeometry.GEO12.OrdinaryChartCalculus
namespace IndexGeometry.GEO12.ReducedLimit
local instance (M : Manifold) : MeasurableSpace M := borel M
variable {M N : Manifold}

def massAt {k : RiemannianMetric M} (V : Volume k) (τ : ℝ) (f : M → ℝ) :=
  ∫ x, density τ f x ∂V.measure.μ

def original {g : ℝ → RiemannianMetric M} (V : ∀ t, Volume (g t))
    (T : ℝ) (l : ℝ → M → ℝ) (t : ℝ) := massAt (V t) (T-t) (l t)

def identities (h : ℝ → RiemannianMetric N) (q : N) (f : ℝ → N → ℝ) :=
  ∃ A : ℝ, 0 < A ∧ ∀ a : N,
    Terminal.Differential {z | z.1 0 < 0 ∧ z.2 ∈ (extChartAt N.model a).target}
      (field h a) (lift a fun s => scalar (h s))
      (lift a fun s x => (distance (h s) q x).toReal) (lift a f) A

def gaussianBound {k : RiemannianMetric M} (V : Volume k) (p : M) (s : ℝ)
    (f : M → ℝ) (A c : ℝ) :=
  Integrable (density (-s) f) V.measure.μ ∧
  (∀ x, 0 < density (-s) f x ∧ density (-s) f x ≤
    A * Real.exp (-c * (distance k p x).toReal ^ 2)) ∧
  ∀ R : ℝ, 0 < R →
    (∫ x in {x | ENNReal.ofReal R ≤ distance k p x}, density (-s) f x ∂V.measure.μ)
      ≤ A * Real.exp (-c * R^2)

def rescaled (T : ℝ) (r : ℕ → ℝ) (l : ℝ → M → ℝ) (j : ℕ) (s : ℝ) :=
  l (T + s / r j)

def estimates (T : ℝ) (r : ℕ → ℝ) (p : M) (q : N)
    {k : ℕ → ℝ → RiemannianMetric M} {h : ℝ → RiemannianMetric N}
    (W : ∀ j s, Volume (k j s)) (U : ∀ s, Volume (h s))
    (l : ℝ → M → ℝ) (f : ℝ → N → ℝ) :=
  ∀ I : Set ℝ, IsCompact I → I ⊆ Iio 0 →
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      (∀ s ∈ I, gaussianBound (U s) q s (f s) A c) ∧
      ∀ᶠ j in atTop, ∀ s ∈ I, gaussianBound (W j s) p s (rescaled T r l j s) A c

def covers {p : M} {q : N} (E : Comparison (A := fun _ => M) q (fun _ => p))
    (k : ℕ → ℝ → RiemannianMetric M) :=
  ∀ I : Set ℝ, IsCompact I → I ⊆ Iio 0 → ∀ R : ℝ, 0 < R →
    ∃ K : Set N, IsCompact K ∧ ∀ᶠ j in atTop, K ⊆ E.domain j ∧
      ∀ s ∈ I, {x | distance (k j s) p x < ENNReal.ofReal R} ⊆ E.map j '' K

def masses {g : ℝ → RiemannianMetric M} (V : ∀ t, Volume (g t))
    (T : ℝ) (r : ℕ → ℝ) {k : ℕ → ℝ → RiemannianMetric M} {h : ℝ → RiemannianMetric N}
    (W : ∀ j s, Volume (k j s)) (U : ∀ s, Volume (h s))
    (l : ℝ → M → ℝ) (f : ℝ → N → ℝ) (u : ℕ → ℕ) :=
  ∃ m ∈ Ioc (0 : ℝ) 1, Tendsto (original V T l) (𝓝[<] T) (𝓝 m) ∧
    ∀ s : ℝ, s < 0 →
      massAt (U s) (-s) (f s) = m ∧
      (∀ᶠ j in atTop, massAt (W j s) (-s) (rescaled T r l j s) =
        original V T l (T+s/r j)) ∧
      Tendsto (fun i => massAt (W (u i) s) (-s) (rescaled T r l (u i) s))
        atTop (𝓝 (massAt (U s) (-s) (f s)))
end IndexGeometry.GEO12.ReducedLimit

namespace Specs.IndexGeometry.GEO12.ReducedLimit
open _root_.IndexGeometry.GEO12.ReducedLimit

def monotonicity : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T : ℝ), ClosedTypeI g T →
  ∀ (p : M) (l : ℝ → M → ℝ), Singular g T p l → ∀ V : ∀ t, Volume (g t),
    MonotoneOn (original V T l) (Ioo 0 T) ∧
    ∀ t ∈ Ioo 0 T, original V T l t ∈ Ioc 0 1

def extraction : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T : ℝ), ClosedTypeI g T →
  ∀ (p : M) (l : ℝ → M → ℝ), Singular g T p l →
  ∀ r : ℕ → ℝ, (∀ j, 0 < r j) → Tendsto r atTop atTop →
  ∀ k : ℕ → ℝ → RiemannianMetric M,
  (∀ j, ∀ s ∈ Ico (-r j * T) 0, ∀ x v w,
    (k j s).g x v w = r j * (g (T + s / r j)).g x v w) →
  ∀ (N : Manifold) (q : N) (h : ℝ → RiemannianMetric N),
  ConnectedSpace N → N.model.boundary N = ∅ → IsFlow h (Iio 0) →
  (∀ s < 0, completeMetric (h s)) →
  ∀ E : Comparison (A := fun _ => M) q (fun _ => p),
  flowAlong E (fun j => Ico (-r j * T) 0) k (Iio 0) h →
    covers E k ∧
    ∃ (u : ℕ → ℕ) (f : ℝ → N → ℝ), StrictMono u ∧
      TendstoLocallyUniformlyOn
        (fun i (z : ℝ × N) => rescaled T r l (u i) z.1 (E.map (u i) z.2))
        (fun z => f z.1 z.2) atTop (Iio 0 ×ˢ univ) ∧
      identities h q f ∧
      (∃ (V : ∀ t, Volume (g t)) (W : ∀ j s, Volume (k j s)) (U : ∀ s, Volume (h s)),
        estimates T r p q W U l f ∧ masses V T r W U l f u)
end Specs.IndexGeometry.GEO12.ReducedLimit
