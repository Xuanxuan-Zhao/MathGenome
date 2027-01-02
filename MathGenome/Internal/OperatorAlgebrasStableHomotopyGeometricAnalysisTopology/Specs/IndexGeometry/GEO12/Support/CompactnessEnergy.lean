import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CompactnessExterior
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD02_04

noncomputable section
open Set Filter Topology MeasureTheory
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise ENNReal
namespace IndexGeometry.GEO12.Concentration
open Geometry Gauge GaugeCompact BoundaryHodge Specs.IndexGeometry.GEO12
set_option synthInstance.maxSize 4096
variable {M : Manifold} {r : ℕ} {g : RiemannianMetric M} {G : StructureGroup r}
  {S : ℕ → Solution g G} {I : Type} {C : I → LocalChart M}
  {q : ∀ i, GaugeSequence S (C i)} {H : AtlasLimit q}

def restrictExterior (E : Exterior H) (F : Finset M)
    (cover : (⋃ i, (C i).e.target) = (F : Set M)ᶜ)
    (dim : M.dim = 4) (c : LocalChart M) (R : ℝ) (pos : 0 < R)
    (src : c.e.source = Metric.ball 0 R) (inside : Disjoint c.e.target (M.model.boundary M))
    (isolated : ∀ x ∈ c.e.target, x ∈ F → x = c.e 0) :
    BallAtlas ⟨M,dim,g,R,pos,c.e,src,c.smooth,c.inverse,inside⟩ G where
  I := I
  U i := (C i).e.target ∩ c.e '' (Metric.ball 0 R \ {0})
  opened i := (C i).e.open_target.inter (c.e.isOpen_image_of_subset_source
    (Metric.isOpen_ball.sdiff isClosed_singleton) (by rw [src]; exact sdiff_subset))
  cover := by
    dsimp only
    rw [← iUnion_inter, cover]
    apply inter_eq_self_of_subset_right
    rintro _ ⟨z,hz,rfl⟩ h
    have hs : z ∈ c.e.source := src.symm ▸ hz.1
    exact hz.2 (c.e.injOn hs (by rw [src]; exact Metric.mem_ball_self pos)
      (isolated _ (c.e.map_source hs) h))
  t := E.t
  smooth i j a b := (E.smooth i j a b).mono fun _ h => ⟨h.1.1,h.2.1⟩
  group i j x h := E.group i j x ⟨h.1.1,h.2.1⟩
  diagonal i x h := E.diagonal i x h.1
  cocycle i j k x h := E.cocycle i j k x ⟨⟨h.1.1.1,h.1.2.1⟩,h.2.1⟩
  A := E.A
  potential i V o h := E.regular i V o (h.trans inter_subset_left)
  lie i x h := E.lie i x h.1
  change i j x h := E.change i j x ⟨h.1.1,h.2.1⟩
  ym i := by
    obtain ⟨B,⟨s,k⟩,y⟩ := E.ym i
    exact ⟨B,⟨fun V o h => s V o (h.trans inter_subset_left),
      fun x h => k x h.1⟩,fun x h => y x h.1⟩
  F := E.F
  curv i := ⟨fun V o h => (E.curvature i).1 V o (h.trans inter_subset_left),
    fun x h => (E.curvature i).2 x h.1⟩

def chartEnergy (D : Solution g G) (c : LocalChart M) (z : X) :=
  let J := mfderiv 𝓘(ℝ,X) M.model c.e z
  formPair g (fun u v => G.inner u v) (D.F (c.e z)) (D.F (c.e z)) (c.e z) *
    Real.sqrt (Matrix.of fun i j : BoundaryHodge.D =>
      g.g (c.e z) (J (vec i)) (J (vec j))).det

end IndexGeometry.GEO12.Concentration

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12 Geometry Gauge Concentration

def punctureEnergyType : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (dim : M.dim = 4) {g : RiemannianMetric M}
    {r : ℕ} {G : StructureGroup r} {S : ℕ → Solution g G} {I : Type}
    {C : I → LocalChart M} {q : ∀ i, GaugeSequence S (C i)} {H : AtlasLimit q}
    (E : Exterior H) (F : Finset M) (cover : (⋃ i, (C i).e.target) = (F : Set M)ᶜ)
    (P : ChartPartition M) (ρ : ℕ → FiniteMeasure M) (ν : FiniteMeasure M),
    Tendsto ρ atTop (𝓝 ν) → (∀ n, (ρ n : Measure M) = (S n).measure P) →
    (∀ n (c : LocalChart M), (S n).measure P c.e.target =
      ∫⁻ z in c.e.source, ENNReal.ofReal (chartEnergy (S n) c z)) →
    ∀ (c : LocalChart M) (R : ℝ) (pos : 0 < R)
      (src : c.e.source = Metric.ball 0 R) (inside : Disjoint c.e.target (M.model.boundary M)),
      c.e 0 ∈ F → ∀ (isolated : ∀ x ∈ c.e.target, x ∈ F → x = c.e 0),
      IntegrableOn (restrictExterior E F cover dim c R pos src inside isolated).energy
        (Metric.ball 0 R \ {0})
end Specs.IndexGeometry.GEO12
