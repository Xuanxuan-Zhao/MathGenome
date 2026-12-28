import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SWhitehead

namespace JointTopology.Surgery.C6_9.Expected
open KTheoryFoundations
open scoped MonoidAlgebra
universe u

/-- The explicit unit, its inverse and the obstruction at the one-by-one stage. -/
def Example : Prop :=
  ∀ {G : Type u} [Group G] (t : G), Nat.card G = 5 →
    (∀ x, x ∈ Subgroup.zpowers t) →
    ∃ a : (ℤ[G])ˣ,
      a.val = 1 - MonoidAlgebra.single t 1 - MonoidAlgebra.single t⁻¹ 1 ∧
      a.inv = 1 - MonoidAlgebra.single (t ^ 2) 1 - MonoidAlgebra.single (t ^ 3) 1 ∧
      (∀ n : ℕ, 0 < n →
        (WhiteheadGroup.mk G (KOne.of (StableGL.ofUnit ℤ[G] a))) ^ n ≠ 1) ∧
      ¬ Whitehead.reducesToIdentity (FiniteGL.unitDiagonal (n := 1) le_rfl a)

end JointTopology.Surgery.C6_9.Expected
