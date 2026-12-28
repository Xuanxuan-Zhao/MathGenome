import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DDoubles
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DMovePoints

namespace JointTopology.CancelZeros
open SmoothManifolds ModelData DoubleData BundleDefs Filter Topology
universe u

/-- A closed coordinate ball pulled back along a diffeomorphism, with
the change supported in its interior. -/
def cancelType : Prop :=
  ∀ {m : ℕ} {k l : ModelKind} {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] [ConnectedSpace M]
    {S : Manifold m k M} {T : Manifold (m+m) l N} {f : M → N},
    IsClosedManifold S → 2 ≤ m →
    ∀ (B : NormalBundle S T f) (t : DetData.SmoothOrientation T)
      (σ : NormalSection B), {x | σ.val x = 0}.Finite →
    ∀ a b : M, a ≠ b → ∀ s : ℝ, HasZeroSign B t σ a s →
    HasZeroSign B t σ b (-s) →
    ∃ E : Manifold m .euclidean M, IsSmooth S E id ∧ IsSmooth E S id ∧
    ∃ c ∈ E.smoothStructure.val, ∃ h : M → M, IsDiffeomorphism S S h ∧
    ∃ r : ℝ, 0 < r ∧ h a = a ∧ a ∈ c.source ∧ h b ∈ c.source ∧
      let e := (EuclideanSpace.equiv (Fin m) ℝ).symm
      let d := fun z : ModelSpace m .euclidean => dist (e z.val) (e (c a).val)
      d (c (h b)) < r ∧
      (∀ z, d z ≤ r → z ∈ c.target ∧
        ∀ x, σ.val x = 0 → x ≠ a → x ≠ b → h x ≠ c.symm z) ∧
      ∃ τ : NormalSection B,
        (∀ x, τ.val x = 0 ↔ σ.val x = 0 ∧ x ≠ a ∧ x ≠ b) ∧
        (∀ x, (∀ z, d z < r → h x ≠ c.symm z) →
          ∀ᶠ y in 𝓝 x, τ.val y = σ.val y) ∧
        ∀ x, x ≠ a → x ≠ b → ∀ q, HasZeroSign B t τ x q ↔ HasZeroSign B t σ x q

end JointTopology.CancelZeros
