import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGrass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPi

namespace JointTopology.Bundles.Grass.Expected

def compactFramesType : Prop := ∀ {𝕜 : Type} [RCLike 𝕜] {r : ℕ}
  {K : Set (Stiefel 𝕜 r ⊤)}, IsCompact K →
    ∃ N : ℕ, K ⊆ Set.range (extend (s := ↑N) le_top)

def compactPlanesType : Prop := ∀ {𝕜 : Type} [RCLike 𝕜] {r : ℕ}
  {K : Set (Plane 𝕜 r ⊤)}, IsCompact K →
    ∃ N : ℕ, K ⊆ Set.range (extendPlane (s := ↑N) le_top)

def compactOrientedType : Prop := ∀ {r : ℕ}
  {K : Set (Oriented r ⊤)}, IsCompact K →
    ∃ N : ℕ, K ⊆ Set.range (extendOriented (s := ↑N) le_top)

def weakStiefelType : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (r : ℕ),
  PathConnectedSpace (Stiefel 𝕜 r ⊤) ∧
  ∀ (n : ℕ) (a : Stiefel 𝕜 r ⊤),
    Subsingleton (JointTopology.Homotopy.HPi.Spec.positivePi n _ a)

end JointTopology.Bundles.Grass.Expected
