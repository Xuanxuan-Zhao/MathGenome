import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SWhitehead

namespace JointTopology.Surgery.Whitehead.Expected
open KTheoryFoundations
open scoped MonoidAlgebra
universe u

/-- An integral matrix, viewed over the group ring by scalar inclusion,
can be reduced at its original size. -/
def IntegerReduction : Prop :=
  ∀ (G : Type u) [Group G] {n : ℕ} (A : FiniteGL ℤ n),
    reduction (G := G) ⟨n, FiniteGL.map (Int.castRingHom ℤ[G]) n A⟩ ⟨n, 1⟩

/-- For a trivial group this covers every matrix over its group ring. -/
def TrivialGroupReduction : Prop :=
  ∀ {G : Type u} [Group G] [Subsingleton G] {n : ℕ} (A : FiniteGL ℤ[G] n),
    reduction (G := G) ⟨n, A⟩ ⟨n, 1⟩

end JointTopology.Surgery.Whitehead.Expected
