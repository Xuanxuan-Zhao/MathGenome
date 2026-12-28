import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRelCompact
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_4

open P202Specs.Topology
namespace JointTopology.Homotopy.HAttConn.Spec
open HRel.Spec C1_4.Spec
universe u

def connectivity : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {A : Set X} {d : ℕ}, 1 ≤ d →
    CWSpec.lowerBound X A d → relativeConnected (d - 1) A

def stagedConnectivity : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {A : Set X} {d : ℕ}, 1 ≤ d →
    ∀ R : StagedAttachment X A, (∀ c, d ≤ R.dim c) → relativeConnected (d - 1) A

def comparison : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {A : Set X} {d : ℕ}, 1 ≤ d →
    CWSpec.lowerBound X A d →
    Function.Surjective (componentMap (⟨Subtype.val, continuous_subtype_val⟩ : C(A,X))) ∧
    (1 < d → Function.Bijective (componentMap (⟨Subtype.val, continuous_subtype_val⟩ : C(A,X)))) ∧
    ∀ (x : A) (n : ℕ),
      (n + 1 < d → Function.Surjective (higherInduced n (incl x))) ∧
      (n + 2 < d → Function.Bijective (higherInduced n (incl x)))

end JointTopology.Homotopy.HAttConn.Spec
