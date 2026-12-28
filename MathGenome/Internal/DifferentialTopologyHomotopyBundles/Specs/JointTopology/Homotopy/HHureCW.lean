import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HHureLayer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HDiskClass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CellChains

noncomputable section
universe u
open P202.Cellular P202Specs.RelativeFundamentalClass
namespace JointTopology.Homotopy.HHureCW.Spec
open HDiskClass.Spec

/-- Relative degree n+2. Since all cells of smaller dimension are in A,
the vertex and absence of edges can equally be read in X. -/
def comparison (h : Family.{u}) : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] (A : Subcomplex X)
    (v : A.carrier) (n : ℕ),
    (∀ k : ℕ, k < 2 → skeleton X k = {v.val}) →
    skeletonLT X (n+2) ⊆ A.carrier →
    Function.Bijective (h n X A.carrier v) ∧
    ∀ i : ℕ, i < n+2 → Subsingleton ((R i).obj (boundaryPair X A.carrier))

/-- Keep the simultaneous normalization, naturality, additivity and
absolute specialization for the passage through CW approximation. -/
def cw : Prop :=
  ∃ (z : ∀ n, Volume.{u} (n+1)) (h : Family.{u}) (f : Absolute.{u}),
    (∀ n, ∃ e : Volume.{u} (n+1) ≃ₗ[ℤ] ℤ, e (z n) = 1) ∧
    formula z h ∧ natural h ∧ additive h ∧ compatible h ∧ specializes h f ∧
      sphereFormula f ∧ comparison h

end JointTopology.Homotopy.HHureCW.Spec
