import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BGrassCW
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BCellCoh

noncomputable section
open CategoryTheory P202Specs.CohomologyPairs
namespace JointTopology.Bundles.Grass.Stability
universe v

def stableThrough {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (i : X → Y) (b : ℕ) : Prop :=
  ∃ h : Continuous i, ∀ (M : Type v) [AddCommGroup M] (q : ℤ), q + 2 ≤ (b : ℤ) →
    IsIso ((ordinaryCohomologyFunctor ℤ M q).map
      (TopCat.ofHom (⟨i,h⟩ : C(X,Y))).op)

def ordinaryType : Prop :=
  ∀ (K : Type) [RCLike K] (r N : ℕ), 1 ≤ r → r ≤ N →
    stableThrough.{v} (extendPlane (𝕜 := K) (r := r) (s := ↑N) le_top)
      (Module.finrank ℝ K * (N + 1 - r))

def orientedType : Prop :=
  ∀ (r N : ℕ), 1 ≤ r → r ≤ N →
    stableThrough.{v} (extendOriented (r := r) (s := ↑N) le_top) (N + 1 - r)

end JointTopology.Bundles.Grass.Stability
