import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.ReducedBar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPi

open CategoryTheory Opposite KTheoryFoundations.ReducedBarSpec
open JointTopology.Homotopy.HPi.Spec
open scoped Simplicial unitInterval

namespace IndexGeometry.TOP05.PowerRealization

def expected : Prop :=
  ∀ (D : ReducedSimplicialBar.{0}) (X : SimplicialSpace.{0})
    (f : (realizedRows D).space ⟶ X),
    (∀ n, weakEquivalence (f.app n).hom) →
    (∀ n, UCompactlyGeneratedSpace.{0} (X.obj n)) →
    (∀ n, T2Space (X.obj n)) →
    (∀ (n : ℕ) (S : Fin n → Prop),
      let A : Set (X.obj (op ⦋n⦌)) :=
        match n, S with
        | 0, _ => ∅
        | m+1, T => {x | ∃ i : Fin (m+1), T i ∧ x ∈ Set.range (X.map (SimplexCategory.σ i).op)}
      ∃ (u : C(X.obj (op ⦋n⦌), I)) (H : C(I × X.obj (op ⦋n⦌), X.obj (op ⦋n⦌))),
        (∀ x, u x = 0 ↔ x ∈ A) ∧ (∀ x, H (0, x) = x) ∧
        (∀ t x, x ∈ A → H (t, x) = x) ∧ (∀ x, u x < 1 → H (1, x) ∈ A)) →
    weakEquivalence (realizeMap f).hom

end IndexGeometry.TOP05.PowerRealization
