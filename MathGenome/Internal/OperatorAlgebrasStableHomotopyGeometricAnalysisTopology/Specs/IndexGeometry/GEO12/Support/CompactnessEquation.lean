import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD02_05

noncomputable section
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set
namespace IndexGeometry.GEO12.Support.CompactnessEquation
open Geometry Gauge GaugeCompact BoundaryHodge Concentration
set_option synthInstance.maxSize 4096

def FluxOn {M : Manifold} {g : RiemannianMetric M} {c : LocalChart M}
    {r : ℕ} (m : ChartMetric g c) (a : X → One r) : Prop :=
  let _ := m.top
  ∀ x ∈ c.e.source, ∀ j : D, (∑ i : D,
    (fderiv ℝ (flux m.m m.t a i j) x (vec i) +
    (a x (vec i) * flux m.m m.t a i j x - flux m.m m.t a i j x * a x (vec i)))) = 0

end IndexGeometry.GEO12.Support.CompactnessEquation

namespace Specs.IndexGeometry.GEO12.CompactnessEquation
open _root_.IndexGeometry.GEO12
open Geometry Gauge GaugeCompact BoundaryHodge Concentration Support.CompactnessEquation

def localYM_iffType : Prop :=
  ∀ {M : Manifold}, M.dim = 4 → ∀ {g : RiemannianMetric M} {r : ℕ}
    {c : LocalChart M} (m : ChartMetric g c) (A : Gauge.Form M r 1) (a : X → One r),
    SmoothOnForm c.e.target A →
    (∀ z ∈ c.e.source, ∀ v, a z v = part A (c.e z) (mfderiv 𝓘(ℝ,X) M.model c.e z v)) →
    (YangMillsOn c.e.target g A ↔ FluxOn m a)

def representedFluxType : Prop :=
  ∀ {M : Manifold}, Closed M → M.dim = 4 → ∀ {g : RiemannianMetric M} {r : ℕ}
    {G : StructureGroup r} (s : Solution g G) {c : LocalChart M}
    (m : ChartMetric g c) {u : M → M → Mat r} {a : X → One r},
    Represents s c u a → FluxOn m a

def representedYMType : Prop :=
  ∀ {M : Manifold}, Closed M → M.dim = 4 → ∀ {g : RiemannianMetric M} {r : ℕ}
    {G : StructureGroup r} (s : Solution g G) {c : LocalChart M}
    (m : ChartMetric g c), c.e.source = (ball : Set X) →
    ∀ {u : M → M → Mat r} {a : X → One r}, Represents s c u a →
    let _ := m.top
    YMEquation m.m m.t a

end Specs.IndexGeometry.GEO12.CompactnessEquation
