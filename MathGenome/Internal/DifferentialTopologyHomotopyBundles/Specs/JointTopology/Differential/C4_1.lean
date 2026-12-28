import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DJetTest
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBaire

namespace JointTopology.Multijet
open SmoothManifolds SmoothManifolds.ModelData JetAtlas JetTest Set
universe u v

def transverseMaps {m n r q : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {S : Manifold m a M} {T : Manifold n b N}
    [TopologicalSpace (Jet S T r)]
    (e : Index S T → OpenPartialHomeomorph (Jet S T r) (JetCoordinates m n r))
    (Z : Set (Power S T r q)) : Set (SmoothMaps S T) :=
  {f | ∀ x : Fin q → M, Function.Injective x → jets r f x ∈ Z → Transverse e Z f x}

def generalType : Prop :=
  ∀ {m n r q : ℕ} {a b : ModelKind} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N] {S : Manifold m a M} {T : Manifold n b N},
    IsBoundaryless S → IsBoundaryless T → 1 ≤ q →
    ∀ [TopologicalSpace (Jet S T r)]
    (e : Index S T → OpenPartialHomeomorph (Jet S T r) (JetCoordinates m n r)), Compatible e →
    ∀ (Z : Set (Power S T r q)), Embedded e Z →
    letI := smoothTopology S T
    IsResidual (transverseMaps e Z) ∧ Dense (transverseMaps e Z)

def bandType : Prop :=
  ∀ {m r q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold m a M} {T : Manifold 1 .euclidean ℝ},
    IsBoundaryless S → Standard T → 1 ≤ q →
    ∀ [TopologicalSpace (Jet S T r)]
    (e : Index S T → OpenPartialHomeomorph (Jet S T r) (JetCoordinates m 1 r)), Compatible e →
    ∀ (Z : Set (Power S T r q)), Embedded e Z →
    ∀ u₀ : SmoothMaps S T,
    letI := smoothTopology S T
    let A := (Subtype.val : band u₀ → SmoothMaps S T) ⁻¹' transverseMaps e Z
    IsResidual A ∧ Dense A

end JointTopology.Multijet
