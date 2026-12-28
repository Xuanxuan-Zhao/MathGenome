import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRealize
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.Topology.Homotopy.Basic

open CategoryTheory MonoidalCategory P202.Cellular Convexity
open scoped Simplicial
universe u
namespace JointTopology.Realization

def prismSpec : Prop :=
  ∀ X : SSet.{u}, ∃ e : |X ⊗ Δ[1]| ≃ₜ unitInterval × |X|,
    (∀ (n : ℕ) (x : X _⦋n⦌) (b : Δ[1] _⦋n⦌) (t : StandardSimplex n),
      e (chart (X ⊗ Δ[1]) n (x, b) t) =
        (StdSimplex.homeomorphI (t.map (SSet.stdSimplex.objEquiv b)), chart X n x t)) ∧
    ∀ (Y : SSet.{u}) (f g : X ⟶ Y) (H : SSet.Homotopy f g),
      ∃ F : ContinuousMap.Homotopy (SSet.toTop.map f).hom (SSet.toTop.map g).hom,
        ∀ p, F p = SSet.toTop.map H.h (e.symm p)

end JointTopology.Realization
