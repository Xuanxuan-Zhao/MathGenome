import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSurfaceJets
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSurfaceCurve
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C4_1

namespace JointTopology.GenericSurface
noncomputable section
open SmoothManifolds JetAtlas SurfaceGerm SurfaceGerm.SurfaceCurve Filter Topology
universe u v
variable {α β : ModelKind} {M : Type u} {N : Type v}
  [TopologicalSpace M] [TopologicalSpace N] {S : Manifold 2 α M} {T : Manifold 2 β N}

abbrev E := ModelData.Euclidean 2
def pair : E ≃L[ℝ] Plane := ContinuousLinearEquiv.ofFinrankEq (by simp [E, ModelData.Euclidean, Plane, Module.finrank_prod])
def planeMap (G : E → E) : Plane → Plane := pair ∘ G ∘ pair.symm
def pos (c : Chart S) (x : M) := pair (c.val x).val

def InCharts (f : SmoothMaps S T) (x : M) (c : Chart S) (d : Chart T) (G : E → E) :=
  x ∈ c.val.source ∧ f.val x ∈ d.val.source ∧ ChartExtension c.val d.val f.val x G

def maps (S : Manifold 2 α M) (T : Manifold 2 β N) : Set (SmoothMaps S T) :=
  {f | ∀ x c d G, InCharts f x c d G → Good (planeMap G) (pos c x)}

def cusps (f : SmoothMaps S T) : Set M :=
  {x | ∃ c d G, InCharts f x c d G ∧ IsCusp (planeMap G) (pos c x)}

def singular (f : SmoothMaps S T) : Set M :=
  {x | ∃ c d G, InCharts f x c d G ∧ ¬ Function.Injective (fderiv ℝ (planeMap G) (pos c x))}

def statement : Prop :=
  ∀ {α β : ModelKind} {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]
    [CompactSpace M] (S : Manifold 2 α M) (T : Manifold 2 β N),
    IsBoundaryless S → IsBoundaryless T →
    letI := smoothTopology S T
    IsOpen (maps S T) ∧ Dense (maps S T) ∧
    ∀ f ∈ maps S T, (cusps f).Finite ∧ (∀ x ∈ cusps f, ∀ᶠ y in 𝓝 x, y ∈ cusps f → y = x) ∧
      ∀ x c d G, InCharts f x c d G →
        let g := planeMap G
        let z := pos c x
        (x ∈ cusps f ↔ IsCusp g z) ∧ (x ∈ singular f ↔ RankOne g z) ∧
        (x ∈ singular f → ∃ a, LocalChange a z 0 ∧
          ∀ᶠ y in 𝓝 x, y ∈ singular f ↔ (a (pos c y)).1 = 0) ∧
        (IsFold g z → KernelDimensions g z = (1,0)) ∧
        (IsCusp g z → KernelDimensions g z = (1,1))
end
end JointTopology.GenericSurface
