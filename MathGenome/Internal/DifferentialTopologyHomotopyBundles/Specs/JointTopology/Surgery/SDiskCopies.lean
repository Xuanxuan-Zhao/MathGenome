import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Orientation

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
open CategoryTheory Topology
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open JointTopology.DiskSpec
namespace JointTopology.DiskCopies

def disks (I : Type) (k : ℕ) : Pair.{0} :=
  ⟨TopCat.of (Σ _ : I, disk k), {x | x.2 ∈ (diskPair k).subspace}⟩

def summand (I : Type) (k : ℕ) (i : I) : diskPair k ⟶ disks I k :=
  ⟨TopCat.sigmaι (fun _ : I => disk k) i, fun _ h => h⟩

/-- The attaching quotient identifies only wall points with points of the old stage.
No finiteness assumption on the sheets is needed. -/
structure Attachment {P Q : Pair.{0}} (f : P ⟶ Q) : Prop where
  closed : IsClosed Q.subspace
  quotient : IsQuotientMap (Sum.elim (Subtype.val : Q.sub → Q.space) f.map)
  wall : ∀ x, f.map x ∈ Q.subspace ↔ x ∈ P.subspace
  injective : Set.InjOn f.map P.subspaceᶜ

abbrev H (P : Pair.{0}) (j : ℤ) := relativeHomology ℤ ℤ P j
abbrev pushH (j : ℤ) {P Q : Pair.{0}} (f : P ⟶ Q) :=
  (relativeHomologyFunctor ℤ ℤ j).map f

def copiesType : Prop :=
  ∀ (I : Type) (k : ℕ) (Q : Pair.{0}) (f : disks I k ⟶ Q), Attachment f →
    (∀ j : ℤ, ∃ e : (I →₀ H (diskPair k) j) ≃ₗ[ℤ] H Q j,
      ∀ i a, e (Finsupp.single i a) = pushH j (summand I k i ≫ f) a) ∧
    (∀ j : ℤ, j ≠ k → Subsingleton (H Q j)) ∧
    Function.Bijective (pushH k (intoLocal k)) ∧
    ∀ o : I → H (punctured k) k, (∀ i, IsGenerator ℤ (o i)) →
      ∃ g : I → H (diskPair k) k, (∀ i, pushH k (intoLocal k) (g i) = o i) ∧
        (∀ i, IsGenerator ℤ (g i)) ∧
        ∃ b : (I →₀ ℤ) ≃ₗ[ℤ] H Q k,
          ∀ i, b (Finsupp.single i 1) = pushH k (summand I k i ≫ f) (g i)

end JointTopology.DiskCopies
