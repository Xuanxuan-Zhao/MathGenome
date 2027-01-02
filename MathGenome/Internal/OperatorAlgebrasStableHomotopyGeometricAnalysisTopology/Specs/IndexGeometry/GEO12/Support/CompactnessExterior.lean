import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD02_05

noncomputable section
open Set Filter Topology
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
namespace IndexGeometry.GEO12.Concentration
open Geometry Gauge GaugeCompact BoundaryHodge
set_option synthInstance.maxSize 4096
variable {M : Manifold} {r : ℕ} {g : RiemannianMetric M} {G : StructureGroup r}
  {S : ℕ → Solution g G} {I : Type} {C : I → LocalChart M}
  {q : ∀ i, GaugeSequence S (C i)}

structure Exterior (H : AtlasLimit q) where
  A : I → Gauge.Form M r 1
  F : I → Gauge.Form M r 2
  t : I → I → M → Mat r
  smooth : ∀ i j, SmoothMatrix ((C i).e.target ∩ (C j).e.target) (t i j)
  group : ∀ i j x, x ∈ (C i).e.target ∩ (C j).e.target → t i j x ∈ G.carrier
  diagonal : ∀ i x, x ∈ (C i).e.target → t i i x = 1
  cocycle : ∀ i j k x, x ∈ (C i).e.target ∩ (C j).e.target ∩ (C k).e.target →
    t i j x * t j k x = t i k x
  transition : ∀ i j, EqOn (t i j) (H.t i j ∘ (C i).e.symm) ((C i).e.target ∩ (C j).e.target)
  regular : ∀ i, SmoothOnForm (C i).e.target (A i)
  lie : ∀ i x, x ∈ (C i).e.target → ∀ v, part (A i) x v ∈ G.lie
  change : ∀ i j x, x ∈ (C i).e.target ∩ (C j).e.target → ∀ v,
    part (A j) x v = transform (A i) (t i j) x v
  pull : ∀ i z, z ∈ (C i).e.source → ∀ v,
    part (A i) ((C i).e z) (mfderiv 𝓘(ℝ,X) M.model (C i).e z v) = H.A i z v
  ym : ∀ i, YangMillsOn (C i).e.target g (A i)
  curvature : ∀ i, Curvature (C i).e.target (A i) (F i)
  curvatureLie : ∀ i x, x ∈ (C i).e.target → ∀ v, F i x v ∈ G.lie
  curvatureChange : ∀ i j x, x ∈ (C i).e.target ∩ (C j).e.target → ∀ v,
    F j x v = (t i j x)ᴴ * F i x v * t i j x
  asd : ∀ (d : M.dim = 4) (o : Orientation M), (∀ n, (S n).asd d o) →
    ∀ i x, x ∈ (C i).e.target →
      hodgeStar g o x (show 2+2 = M.dim from d.symm) (F i x) (-F i x)
  energy : ∀ i x, x ∈ (C i).e.target →
    Tendsto (fun n => formPair g (fun u v => G.inner u v)
      ((S (H.ψ n)).F x) ((S (H.ψ n)).F x) x) atTop
      (𝓝 (formPair g (fun u v => G.inner u v) (F i) (F i) x))

end IndexGeometry.GEO12.Concentration

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12
open Geometry Gauge Concentration

def exteriorLimitType : Prop :=
  ∀ {M : Manifold}, Closed M → M.dim = 4 → ∀ {g : RiemannianMetric M}
    {r : ℕ} {G : StructureGroup r} {S : ℕ → Solution g G} {I : Type}
    {C : I → LocalChart M} {q : ∀ i, GaugeSequence S (C i)} (H : AtlasLimit q),
    Nonempty (Exterior H)

end Specs.IndexGeometry.GEO12
