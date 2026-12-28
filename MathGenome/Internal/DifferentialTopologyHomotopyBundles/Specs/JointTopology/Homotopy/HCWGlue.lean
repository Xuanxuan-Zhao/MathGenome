import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CW
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.PlusCellModel

noncomputable section
open P202.Cellular P202.Attachments Set Topology
universe u
namespace JointTopology.HCWGlueSpec

/-- A closed inclusion identifying precisely the parametrized cells of a subcomplex. -/
def SubcomplexMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [CWStructure X] [CWStructure Y] (i : C(X,Y)) : Prop :=
  IsClosedEmbedding i ∧ ∃ A : Subcomplex Y, A.carrier = range i ∧
    ∃ e : ∀ m, Cell X m ≃ A.cells m, ∀ m c,
      characteristic Y m (e m c).val = i.comp (characteristic X m c)

/-- The actual quotient by the boundary relations, including the empty family. -/
def attach : Prop :=
  ∀ (X : TopCat.{u}) [CWStructure X] (J : Type u) (r : ℕ)
    (a : J → C(Sphere r, X)), (∀ j, range (a j) ⊆ skeletonLT X r) →
    ∃ W : KTheoryFoundations.PlusCellModelSpec.AttachmentCW r a,
      letI := W.cw
      SubcomplexMap (P202.Attachments.inclusion (fun _ : J => r) a)

/-- Any sequence of CW extensions, in particular successive disk adjunctions.
The union carries the final topology. Its cells are exactly the stage cells. -/
def unionCW : Prop :=
  ∀ (X : ℕ → Type u) [∀ n, TopologicalSpace (X n)] [∀ n, CWStructure (X n)]
    (i : ∀ n, C(X n, X (n+1))), (∀ n, SubcomplexMap (i n)) →
    ∀ (Y : Type u) [TopologicalSpace Y] (f : ∀ n, C(X n,Y)),
    (∀ n, Function.Injective (f n)) → (∀ n, (f (n+1)).comp (i n) = f n) →
    (∀ y, ∃ n, y ∈ range (f n)) →
    (∀ B : Set Y, IsClosed B ↔ ∀ n, IsClosed (f n ⁻¹' B)) →
    ∃ _ : CWStructure Y, (∀ n, SubcomplexMap (f n)) ∧
      ∀ m (c : Cell Y m), ∃ (n : ℕ) (d : Cell (X n) m),
        characteristic Y m c = (f n).comp (characteristic (X n) m d)

end JointTopology.HCWGlueSpec
