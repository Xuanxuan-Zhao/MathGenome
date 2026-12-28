import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth
import Mathlib.Topology.Bases

namespace JointTopology
open SmoothManifolds SmoothManifolds.ModelData Filter Topology
noncomputable section
universe u v
variable {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]

def SmoothMaps (S : Manifold m a M) (T : Manifold n b N) : Type (max u v) :=
  {f : M → N // IsSmooth S T f}

def ChartExtension (c : ModelChart m a M) (d : ModelChart n b N)
    (f : M → N) (x : M) (G : Euclidean m → Euclidean n) : Prop :=
  ∃ U : Set (Euclidean m), IsOpen U ∧ (c x).val ∈ U ∧
    ContDiffOn ℝ (⊤ : ℕ∞) G U ∧
    (fun y => G (c y).val) =ᶠ[𝓝 x] (fun y => (d (f y)).val)

/-- Order zero includes the chart value. Only valid chart pairs at the point
are tested below, so the fallback is never used in a chart ball. -/
def chartDerivative (c : ModelChart m a M) (d : ModelChart n b N)
    (f : M → N) (x : M) (j : ℕ) : Euclidean m [×j]→L[ℝ] Euclidean n :=
  by
  classical
  exact if h : ∃ G, ChartExtension c d f x G then
    iteratedFDeriv ℝ j h.choose (c x).val else 0

def chartBall (S : Manifold m a M) (T : Manifold n b N)
    (c : ModelChart m a M) (d : ModelChart n b N)
    (K : Set M) (f : SmoothMaps S T) (r : ℕ) (ε : ℝ) : Set (SmoothMaps S T) :=
  {g | Set.MapsTo g.val K d.source ∧
    ∀ x ∈ K, ∀ j ≤ r,
      ‖chartDerivative c d g.val x j - chartDerivative c d f.val x j‖ < ε}

/-- Finite orders up to k, with all finite orders allowed for k = ⊤.
Finite intersections of these chart conditions form a basis. -/
def mapTopology (S : Manifold m a M) (T : Manifold n b N) (k : ℕ∞) : TopologicalSpace (SmoothMaps S T) :=
  TopologicalSpace.generateFrom {B |
    ∃ c ∈ S.smoothStructure.val, ∃ d ∈ T.smoothStructure.val,
    ∃ K : Set M, IsCompact K ∧ K ⊆ c.source ∧
    ∃ f : SmoothMaps S T, Set.MapsTo f.val K d.source ∧
    ∃ r : ℕ, (r : ℕ∞) ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧
      B = chartBall S T c d K f r ε}

def smoothTopology (S : Manifold m a M) (T : Manifold n b N) : TopologicalSpace (SmoothMaps S T) :=
  mapTopology S T ⊤

variable {X : Type u} [TopologicalSpace X]

def IsResidual (A : Set X) : Prop :=
  ∃ U : ℕ → Set X, (∀ i, IsOpen (U i) ∧ Dense (U i)) ∧ A = ⋂ i, U i

namespace MapContracts

def SmoothMapsType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N), Type (max u v)

def SmoothMapsValue : SmoothMapsType := @SmoothMaps

def ChartExtensionType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (c : ModelChart m a M) (d : ModelChart n b N)
    (f : M → N) (x : M) (G : Euclidean m → Euclidean n), Prop

def ChartExtensionValue : ChartExtensionType := @ChartExtension

def chartDerivativeType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (c : ModelChart m a M) (d : ModelChart n b N)
    (f : M → N) (x : M) (j : ℕ), Euclidean m [×j]→L[ℝ] Euclidean n

def chartDerivativeValue : chartDerivativeType := @chartDerivative

def chartBallType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N)
    (c : ModelChart m a M) (d : ModelChart n b N)
    (K : Set M) (f : SmoothMaps S T) (r : ℕ) (ε : ℝ), Set (SmoothMaps S T)

def chartBallValue : chartBallType := @chartBall

def mapTopologyType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N) (k : ℕ∞), TopologicalSpace (SmoothMaps S T)

def mapTopologyValue : mapTopologyType := @mapTopology

def smoothTopologyType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N), TopologicalSpace (SmoothMaps S T)

def smoothTopologyValue : smoothTopologyType := @smoothTopology

def IsResidualType :=
  ∀ {X : Type u} [TopologicalSpace X]
    (A : Set X), Prop

def IsResidualValue : IsResidualType := @IsResidual

def chartDerivative_eqType :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {n : ℕ} {b : ModelKind} {N : Type v} [TopologicalSpace N]
    (S : Manifold m a M) (T : Manifold n b N)
    (f : SmoothMaps S T) (c : ModelChart m a M) (d : ModelChart n b N) (x : M),
    c ∈ S.smoothStructure.val → d ∈ T.smoothStructure.val →
    x ∈ c.source → f.val x ∈ d.source →
    (∃ G, ChartExtension c d f.val x G) ∧
    ∀ G, ChartExtension c d f.val x G → ∀ j : ℕ,
      chartDerivative c d f.val x j = iteratedFDeriv ℝ j G (c x).val

end MapContracts
end
end JointTopology
