import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HBarCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCubeSphere

open P202Specs.Topology
open scoped unitInterval
universe u
namespace JointTopology.Homotopy.Bar

def classifyingSpaceSpec : Prop :=
  CoverSpec.cells.{u} ∧ CoverSpec.principal.{u} ∧ CoverSpec.contraction.{u} ∧
  CoverSpec.natural.{u} ∧
  (∀ (G : Type u) [Group G] (n : ℕ), Subsingleton (HigherPi (n+2) (BG G) (vertex G))) ∧
  ∃ e : ∀ (G : Type u) [Group G], Pi1 (BG G) (vertex G) ≃* G,
    (∀ (G : Type u) [Group G] (a : Path (vertex G) (vertex G))
      (l : C(I, EG G)), l 0 = identityVertex G → barMap G ∘ l = a →
        (action G).act (identityVertex G) (e G (loopClass a))⁻¹ = l 1) ∧
    ∀ {G H : Type u} [Group G] [Group H] (f : G →* H)
      (h : mapB f (vertex G) = vertex H) (a : Pi1 (BG G) (vertex G)),
      e H ((PointedMap.induced ⟨(mapB f).hom, h⟩) a) = f (e G a)

end JointTopology.Homotopy.Bar
