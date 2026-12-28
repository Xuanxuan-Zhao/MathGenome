import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDiskCollar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DRelativeJets

noncomputable section
namespace JointTopology.DiskFill
open SmoothManifolds PairData DiskCollar Set RegularLevelData

def lens : Set Plane := {p | height p.1 ≤ p.2 ∧ p.2 ≤ 0}
def core : Set Plane := {p | height p.1 < p.2 ∧ p.2 < 0}

/-- The fixed region is taken in the ambient plane, so even points on
the outside edge of the thickening have fixed germs. -/
def fillType : Prop :=
  ∀ {m : ℕ} {a : ModelKind} {M : Type} [TopologicalSpace M]
    {S : Manifold m a M} {L : Axis} {T : Ambient m},
    IsBoundaryless S → 3 ≤ m → HasStandardEuclideanChart T →
    ∀ {f : M → World m}, IsSmooth S T f →
    ∀ {g h : SmoothMaps L S} {U : Set Plane} {ψ : Plane → World m},
    Collar T f g h U ψ →
    ∃ (K C : Set Plane) (φ : Plane → World m),
      IsCompact K ∧ Convex ℝ K ∧ lens ⊆ interior K ∧
      K \ core ⊆ interior C ∧ closure (interior C) = C ∧ C ⊆ U ∧
      EqOn φ ψ C ∧ Collar T f g h (interior K) φ ∧
      ∀ p ∈ core, φ p ∉ range f
end JointTopology.DiskFill
