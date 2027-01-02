import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeCompact
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ContDiff Manifold Matrix Matrix.Norms.Elementwise NNReal ENNReal
namespace IndexGeometry.GEO12.Concentration
open Geometry Gauge GaugeCompact BoundaryHodge
variable {M : Manifold} {r : ℕ} {G : StructureGroup r} {g : RiemannianMetric M}

scoped instance manifoldBorel (M : Manifold) : MeasurableSpace M := borel M
scoped instance manifoldBorelSpace (M : Manifold) : BorelSpace M := ⟨rfl⟩

structure Solution (g : RiemannianMetric M) (G : StructureGroup r) where
  B : Principal M G
  A : M → Form M r 1
  ym : YangMills B g A
  F : M → Form M r 2
  curvature : ∀ a, Curvature (B.patch a) (A a) (F a)

def Solution.asd (D : Solution g G) (d : M.dim = 4) (o : Orientation M) :=
  ∀ a x, x ∈ D.B.patch a →
    hodgeStar g o x (show 2+2 = M.dim from d.symm) (D.F a x) (-D.F a x)

/-- Full squared curvature, without the Yang–Mills functional's extra factor 1/2. -/
def Solution.measure (D : Solution g G) (P : ChartPartition M) : Measure M :=
  Measure.sum fun i : P.indices =>
    let a := P.center i
    let e := extChartAt M.model a
    Measure.map e.symm ((volume.restrict (e '' P.piece i)).withDensity fun z =>
      let x := e.symm z
      ENNReal.ofReal (formPair g (fun u v => G.inner u v) (D.F x) (D.F x) x *
        Real.sqrt (Matrix.of fun j k => g.g x (chartFrame a x j) (chartFrame a x k)).det))

/-- Columns in each old trivialization of a single frame over the coordinate region. -/
def LocalFrame (D : Solution g G) (e : OpenPartialHomeomorph X M)
    (u : M → M → Mat r) : Prop :=
  (∀ a, SmoothMatrix (e.target ∩ D.B.patch a) (u a) ∧
    ∀ y ∈ e.target ∩ D.B.patch a, u a y ∈ G.carrier) ∧
  ∀ a b y, y ∈ e.target ∩ D.B.patch a ∩ D.B.patch b →
    D.B.t a b y * u b y = u a y

def coeffs (D : Solution g G) (e : OpenPartialHomeomorph X M)
    (u : M → M → Mat r) (z : X) (i : BoundaryHodge.D) : Mat r :=
  transform (D.A (e z)) (u (e z)) (e z) (mfderiv 𝓘(ℝ,X) M.model e z (vec i))

/-- Limit frames are the chosen principal bundle charts at x. The old frames
may depend on the subsequence index. Their pairwise changes converge as well. -/
def LocalConvergence (S : Finset M) (D : ℕ → Solution g G) (L : Solution g G) : Prop :=
  ∃ (e : M → OpenPartialHomeomorph X M) (u : M → ℕ → M → M → Mat r),
  (∀ x ∉ S, x ∈ (e x).target ∧ (e x).target ⊆ L.B.patch x \ (S : Set M) ∧
    ContMDiffOn 𝓘(ℝ,X) M.model ∞ (e x) (e x).source ∧
    ContMDiffOn M.model 𝓘(ℝ,X) ∞ (e x).symm (e x).target ∧
    (∀ n, LocalFrame (D n) (e x) (u x n)) ∧
    SmoothLimit (e x).source (fun n => coeffs (D n) (e x) (u x n))
      (fun z i => part (L.A x) (e x z) (mfderiv 𝓘(ℝ,X) M.model (e x) z (vec i)))) ∧
  ∀ x ∉ S, ∀ y ∉ S, SmoothLimit ((e x).source ∩ (e x) ⁻¹' (e y).target)
    (fun n z => (u x n (e x z) (e x z))ᴴ * u y n (e x z) (e x z))
    (L.B.t x y ∘ e x)


open scoped _root_.Manifold
set_option synthInstance.maxSize 4096

/-- An atlas need only be chosen on the unmarked open set. -/
structure LocalChart (M : Manifold) where
  e : OpenPartialHomeomorph X M
  smooth : ContMDiffOn 𝓘(ℝ,X) M.model ∞ e e.source
  inverse : ContMDiffOn M.model 𝓘(ℝ,X) ∞ e.symm e.target

noncomputable def chartCover {I : Type} (c : I → LocalChart M) : Cover I where
  dom i := (c i).e.source
  opened i := (c i).e.open_source
  overlap i j := (c i).e.source ∩ (c i).e ⁻¹' (c j).e.target
  change i j := (c j).e.symm ∘ (c i).e
  op i j := (c i).e.continuousOn.isOpen_inter_preimage (c i).e.open_source (c j).e.open_target
  sub _ _ := inter_subset_left
  maps _ j := fun _ hx => (c j).e.map_target hx.2
  smooth i j := ((c j).inverse.comp ((c i).smooth.mono inter_subset_left)
    (fun _ h => h.2)).contDiffOn
  diag i := inter_eq_self_of_subset_left (fun _ h => (c i).e.map_source h)
  triple i j k := by
    intro x hx
    refine ⟨(c j).e.map_target hx.1.2,?_⟩
    change (c j).e ((c j).e.symm ((c i).e x)) ∈ (c k).e.target
    rw [(c j).e.right_inv hx.1.2]
    exact hx.2.2

/-- A local potential expressed in a single frame, computed using any old
trivialization at the point in question. -/
structure Represents (s : Solution g G) (c : LocalChart M)
    (u : M → M → Mat r) (a : X → One r) : Prop where
  frame : LocalFrame s c.e u
  potential : PotentialOn G c.e.source a
  formula : ∀ z ∈ c.e.source, ∀ p, c.e z ∈ s.B.patch p → ∀ v,
    a z v = transform (s.A p) (u p) (c.e z) (mfderiv 𝓘(ℝ,X) M.model c.e z v)

noncomputable def frameChange (u w : M → M → Mat r) (x : M) :=
  (u x x)ᴴ * w x x

/-- A fixed scaled chart, including the factor removed from the pullback metric. -/
structure ChartMetric (g : RiemannianMetric M) (c : LocalChart M) where
  T : Type
  [top : TopologicalSpace T]
  m : @Metrics T top
  t : T
  sub : c.e.source ⊆ (ball : Set X)
  scale : ℝ
  pos : 0 < scale
  gram : ∀ z ∈ c.e.source, ∀ i j : D,
    let d := mfderiv 𝓘(ℝ,X) M.model c.e z
    g.g (c.e z) (d (vec i)) (d (vec j)) = scale ^ 2 * (m.inv t z)⁻¹ i j

structure GaugeSequence (S : ℕ → Solution g G) (c : LocalChart M) where
  metric : ChartMetric g c
  u : ℕ → M → M → Mat r
  a : ℕ → X → One r
  rep : ∀ n, Represents (S n) c (u n) (a n)
  bounds : BoundedJets c.e.source a

variable {S : ℕ → Solution g G} {I : Type} {C : I → LocalChart M}

structure AtlasLimit (q : ∀ i, GaugeSequence S (C i)) where
  ψ : ℕ → ℕ
  mono : StrictMono ψ
  A : I → X → One r
  t : I → I → X → Mat r
  compat : Compatible G (chartCover C) A t
  pot : ∀ i, SmoothLimit (C i).e.source (fun n => (q i).a (ψ n)) (A i)
  trans : ∀ i j, SmoothLimit ((chartCover C).overlap i j)
    (fun n => frameChange ((q i).u (ψ n)) ((q j).u (ψ n)) ∘ (C i).e) (t i j)

variable {q : ∀ i, GaugeSequence S (C i)} {F : Finset M}

def InPatch (L : Solution g G) (c : LocalChart M) (x : M) (A : X → One r) : Prop :=
  c.e.target ⊆ L.B.patch x ∧ ∀ z ∈ c.e.source, ∀ v,
    part (L.A x) (c.e z) (mfderiv 𝓘(ℝ,X) M.model c.e z v) = A z v

/-- Identify the old charts in an extension. At marked points the extension can
use new trivializations. -/
structure Realizes (H : AtlasLimit q) (F : Finset M) (L : Solution g G) where
  idx : ∀ x, x ∉ F → I
  center : ∀ x hx, x ∈ (C (idx x hx)).e.target
  patch : ∀ x hx, InPatch L (C (idx x hx)) x (H.A (idx x hx))
  overlap : ∀ x hx y hy, EqOn (L.B.t x y ∘ (C (idx x hx)).e)
    (H.t (idx x hx) (idx y hy)) ((chartCover C).overlap (idx x hx) (idx y hy))

end IndexGeometry.GEO12.Concentration

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.Gauge _root_.IndexGeometry.GEO12.Concentration

def uhlenbeckCompactnessType : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (d : M.dim = 4) (g : RiemannianMetric M)
    {r : ℕ} (G : StructureGroup r), ∃ ε : ℝ≥0, 0 < ε ∧
  ∀ (P : ChartPartition M) (D : ℕ → Solution g G) (C : ℝ≥0),
    (∀ n, (D n).measure P univ ≤ C) →
  ∃ (φ : ℕ → ℕ) (S : Finset M) (L : Solution g G) (α : M → ℝ≥0)
    (μ : ℕ → FiniteMeasure M) (ν : FiniteMeasure M),
    StrictMono φ ∧ LocalConvergence S (D ∘ φ) L ∧
    (∀ n, (μ n : Measure M) = (D (φ n)).measure P) ∧
    Tendsto μ atTop (𝓝 ν) ∧ (∀ x ∈ S, ε ≤ α x) ∧
    (ν : Measure M) = L.measure P + ∑ x ∈ S, (α x : ℝ≥0∞) • Measure.dirac x ∧
    ∀ o : Orientation M, (∀ j, (D j).asd d o) → L.asd d o
end Specs.IndexGeometry.GEO12
