import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ConnectedLift

noncomputable section
open JointTopology.Homotopy.HRel.Spec P202.Cellular
universe u
namespace IndexGeometry.TOP05.ExcisionSpec

variable {X : Type u} [TopologicalSpace X]

/-- The intersection viewed inside the first member of the triad. -/
abbrev overlap (U V : Set X) : Set U := Subtype.val ⁻¹' V

def inclusion (U V : Set X) (x : overlap U V) (n : ℕ) :
    relativePi n (overlap U V) x → relativePi n V ⟨x.val.val, x.property⟩ :=
  induced n (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) (fun _ h => h) rfl

/-- The horizontal dimension n represents relative degree j = n + 1. -/
def excision : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] (U V : Subcomplex X),
    U.carrier ∪ V.carrier = Set.univ →
    PathConnectedSpace ↥(U.carrier ∩ V.carrier : Set X) →
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    relativeConnected a (overlap U.carrier V.carrier) →
    relativeConnected b (overlap V.carrier U.carrier) →
    ∀ (x : overlap U.carrier V.carrier) (n : ℕ),
      (n + 1 < a + b → Function.Bijective (inclusion U.carrier V.carrier x n)) ∧
      (n + 1 = a + b → Function.Surjective (inclusion U.carrier V.carrier x n))

end IndexGeometry.TOP05.ExcisionSpec
