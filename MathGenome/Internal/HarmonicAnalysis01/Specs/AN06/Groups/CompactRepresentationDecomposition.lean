import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.UnitaryRepresentationData
import Mathlib.Analysis.InnerProductSpace.Orthogonal

namespace Specs.AN06.Groups.CompactRepresentationDecomposition

open _root_.AN06.Groups (UnitaryRepresentation)

universe u v

/-- The original action is an internal Hilbert sum of finite-dimensional irreducible
unitary actions. The inclusions of the summands intertwine their actions with the
original action, and their algebraic sum is dense. The family may be empty. -/
def decomposition : Prop :=
  ∀ {G : Type u} {V : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : UnitaryRepresentation G V),
    ∃ S : Set (Submodule ℂ V),
      (∀ W : S, FiniteDimensional ℂ (W.val : Submodule ℂ V) ∧
        ∃ σ : UnitaryRepresentation G (W.val : Submodule ℂ V),
          σ.IsIrreducible ∧ ∀ x w, (σ x w : V) = ρ x (w : V)) ∧
      OrthogonalFamily ℂ (fun W : S => ↥W.val) (fun W => W.val.subtypeₗᵢ) ∧
      (⨆ W : S, W.val).topologicalClosure = ⊤

end Specs.AN06.Groups.CompactRepresentationDecomposition
