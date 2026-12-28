import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

open CategoryTheory Limits SSet
open scoped Simplicial
universe u

namespace Specs.JointTopology.Homotopy

/-- TOP-04, line 9121. Uniqueness includes the dimension and the order map. -/
def simplexDecomposition : Prop :=
  ∀ (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌),
    ∃! a : Σ m : ℕ, (⦋n⦌ ⟶ ⦋m⦌) × X.nonDegenerate m,
      Function.Surjective a.2.1.toOrderHom ∧ x = X.map a.2.1.op a.2.2.val

open SSet.relativeCellComplexOfMono in
/-- TOP-04, lines 9134–37 and 9686–88. The coproduct map l has one
boundary inclusion per Cell i d, a missing nondegenerate d-simplex. -/
def skeletalAttachments : Prop :=
  ∀ {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i],
    skeletonOfMono i 0 = Subcomplex.range i ∧
    (⨆ d : ℕ, skeletonOfMono i d) = ⊤ ∧
    ∀ d : ℕ, IsPushout (t i d) (l i d) (r i d) (b i d)

/-- Boundary lifting implies lifting against all simplicial inclusions. -/
def liftAgainstMonos : Prop :=
  ∀ {A B : SSet.{u}} (p : A ⟶ B),
    (∀ n : ℕ, HasLiftingProperty (SSet.boundary.{u} n).ι p) →
    ∀ {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i], HasLiftingProperty i p

end Specs.JointTopology.Homotopy
