import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD02_01
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Topology.UniformSpace.Ascoli

noncomputable section
set_option synthInstance.maxSize 4096
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology
open Set Filter MeasureTheory
namespace IndexGeometry.GEO12.GaugeCompact
open Gauge BoundaryHodge
abbrev Covector (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := X →L[ℝ] V
abbrev One (r : ℕ) := Covector (Mat r)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def BoundedJets (U : Set X) (f : ℕ → X → E) : Prop :=
  ∀ K : Set X, IsCompact K → K ⊆ U → ∀ k : ℕ, ∃ C : ℝ,
    ∀ n x, x ∈ K → ‖iteratedFDeriv ℝ k (f n) x‖ ≤ C

def SmoothLimit (U : Set X) (f : ℕ → X → E) (g : X → E) : Prop :=
  ContDiffOn ℝ ∞ g U ∧ ∀ k : ℕ, TendstoLocallyUniformlyOn
    (fun n => iteratedFDeriv ℝ k (f n)) (iteratedFDeriv ℝ k g) atTop U

variable {r : ℕ} {T : Type} [TopologicalSpace T]
def vec (i : D) : X := EuclideanSpace.single i 1

def field (A : X → One r) (x : X) (i j : D) :=
  fderiv ℝ A x (vec i) (vec j) - fderiv ℝ A x (vec j) (vec i) +
  (A x (vec i) * A x (vec j) - A x (vec j) * A x (vec i))

def mass (m : Metrics T) (t : T) (G : StructureGroup r) (A : X → One r) (x : X) :=
  m.density t x * NormalGauge.tensorSq m t G x (field A x) / 2

/-- Both indices raised, including the coordinate volume density. -/
def flux (m : Metrics T) (t : T) (A : X → One r) (i j : D) (x : X) :=
  ∑ k, ∑ l, (m.density t x * m.inv t x i k * m.inv t x j l) • field A x k l

def YMEquation (m : Metrics T) (t : T) (A : X → One r) : Prop :=
  ∀ x ∈ (ball : Set X), ∀ j : D, (∑ i : D,
    (fderiv ℝ (flux m t A i j) x (vec i) +
    (A x (vec i) * flux m t A i j x - flux m t A i j x * A x (vec i)))) = 0

def PotentialOn (G : StructureGroup r) (U : Set X) (A : X → One r) : Prop :=
  ContDiffOn ℝ ∞ A U ∧ ∀ x ∈ U, ∀ v, A x v ∈ G.lie

def FrameOn (G : StructureGroup r) (U : Set X) (g : X → Mat r) : Prop :=
  ContDiffOn ℝ ∞ g U ∧ ∀ x ∈ U, g x ∈ G.carrier

/-- Overlaps and changes of base coordinates in the first chart. -/
structure Cover (I : Type) where
  dom : I → Set X
  opened : ∀ i, IsOpen (dom i)
  overlap : I → I → Set X
  change : I → I → X → X
  op : ∀ i j, IsOpen (overlap i j)
  sub : ∀ i j, overlap i j ⊆ dom i
  maps : ∀ i j, MapsTo (change i j) (overlap i j) (dom j)
  smooth : ∀ i j, ContDiffOn ℝ ∞ (change i j) (overlap i j)
  diag : ∀ i, overlap i i = dom i
  triple : ∀ i j k, MapsTo (change i j) (overlap i j ∩ overlap i k) (overlap j k)

variable {I : Type}
def Compatible (G : StructureGroup r) (c : Cover I) (A : I → X → One r)
    (g : I → I → X → Mat r) : Prop :=
  (∀ i, PotentialOn G (c.dom i) (A i)) ∧
  (∀ i j, FrameOn G (c.overlap i j) (g i j)) ∧
  (∀ i x, x ∈ c.dom i → g i i x = 1) ∧
  (∀ i j k x, x ∈ c.overlap i j ∩ c.overlap i k →
    g i j x * g j k (c.change i j x) = g i k x) ∧
  ∀ i j x, x ∈ c.overlap i j → ∀ v,
    fderiv ℝ (g i j) x v =
      g i j x * A j (c.change i j x) (fderiv ℝ (c.change i j) x v) - A i x v * g i j x

end IndexGeometry.GEO12.GaugeCompact

namespace Specs.IndexGeometry.GEO12.GaugeCompact
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Gauge
open _root_.IndexGeometry.GEO12.BoundaryHodge _root_.IndexGeometry.GEO12.GaugeCompact

def localBounds : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (m : Metrics T)
    (r : ℕ) (G : StructureGroup r), ∃ ε : ℝ, 0 < ε ∧
  ∀ (t : ℕ → T) (A : ℕ → X → One r),
    (∀ n, PotentialOn G ball (A n) ∧ YMEquation m (t n) (A n) ∧
      Integrable (mass m (t n) G (A n)) μ ∧ (∫ x, mass m (t n) G (A n) x ∂μ) < ε) →
    let U := Metric.ball (0 : X) (1/2)
    ∃ (g : ℕ → X → Mat r) (a : ℕ → X → One r), BoundedJets U a ∧
      ∀ n, FrameOn G U (g n) ∧ PotentialOn G U (a n) ∧
        ∀ x ∈ U, ∀ v, fderiv ℝ (g n) x v = g n x * a n x v - A n x v * g n x

def extraction : Prop :=
  ∀ (I : Type) [Countable I] (c : Cover I) (r : ℕ) (G : StructureGroup r)
    (A : ℕ → I → X → One r) (g : ℕ → I → I → X → Mat r),
    (∀ n, Compatible G c (A n) (g n)) →
    (∀ i, BoundedJets (c.dom i) (fun n => A n i)) →
    ∃ (φ : ℕ → ℕ) (a : I → X → One r) (h : I → I → X → Mat r),
      StrictMono φ ∧ Compatible G c a h ∧
      (∀ i, SmoothLimit (c.dom i) (fun n => A (φ n) i) (a i)) ∧
      ∀ i j, SmoothLimit (c.overlap i j) (fun n => g (φ n) i j) (h i j)
end Specs.IndexGeometry.GEO12.GaugeCompact
