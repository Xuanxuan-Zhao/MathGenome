import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CW
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HPi

open P202.Cellular
universe u v

namespace JointTopology.Homotopy.HEM.Spec

/-- A labelled K(A,r+1) on the given CW complex. As in HPi, index zero
means the fundamental group. A is an abstract group (discrete coefficients),
with additive groups supplied as Multiplicative A. -/
structure Model (A : Type v) [Group A] (r : ℕ) (X : Type u)
    [TopologicalSpace X] [CWStructure X] where
  point : X
  vertex : point ∈ skeleton X 0
  connected : ConnectedSpace X
  label : HPi.Spec.positivePi r X point ≃* A
  vanishes : ∀ j : ℕ, j ≠ r → Subsingleton (HPi.Spec.positivePi j X point)

abbrev labelledType := ∀ (A : Type v) [Group A] (_ : ℕ) (X : Type u)
  [TopologicalSpace X] [CWStructure X], Type (max u v)

abbrev labelled : labelledType.{u,v} := fun A _ r X _ _ => Model A r X

abbrev sparseType := ∀ {A : Type v} [Group A] {r : ℕ} {X : Type u}
  [TopologicalSpace X] [CWStructure X], Model A r X → Prop

/-- Extra cell restrictions in the existence theorem. In degree one
the condition on intermediate cells is vacuous. -/
def sparse {A : Type v} [Group A] {r : ℕ} {X : Type u}
    [TopologicalSpace X] [CWStructure X] (_ : Model A r X) : Prop :=
  (∃! _ : Cell X 0, True) ∧ ∀ j : ℕ, 0 < j → j < r + 1 → IsEmpty (Cell X j)

end JointTopology.Homotopy.HEM.Spec
