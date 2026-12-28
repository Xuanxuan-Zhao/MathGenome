import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSimplices
import Mathlib.AlgebraicTopology.SimplicialSet.Splitting
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

open CategoryTheory Limits SSet
open scoped Simplicial
universe u

namespace JointTopology.Homotopy

/-- The elementwise form of the canonical splitting of a simplicial set. -/
theorem simplexDecomposition (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) :
    ∃! a : Σ m : ℕ, (⦋n⦌ ⟶ ⦋m⦌) × X.nonDegenerate m,
      Function.Surjective a.2.1.toOrderHom ∧ x = X.map a.2.1.op a.2.2.val := by
  obtain ⟨m, f, hf, y, hy⟩ := X.exists_nonDegenerate x
  refine ⟨⟨m, f, y⟩, ⟨SimplexCategory.epi_iff_surjective.mp hf, hy⟩, ?_⟩
  rintro ⟨k, g, z⟩ ⟨hg, hz⟩
  have : Epi g := SimplexCategory.epi_iff_surjective.mpr hg
  obtain rfl := X.unique_nonDegenerate_dim x f y hy g z hz
  obtain rfl := X.unique_nonDegenerate_map x f y hy g z hz
  obtain rfl := X.unique_nonDegenerate_simplex x f y hy f z hz
  rfl

open SSet.relativeCellComplexOfMono in
theorem skeletalAttachments {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    skeletonOfMono i 0 = Subcomplex.range i ∧
    (⨆ d : ℕ, skeletonOfMono i d) = ⊤ ∧
    ∀ d : ℕ, IsPushout (t i d) (l i d) (r i d) (b i d) :=
  ⟨skeletonOfMono_zero i, iSup_skeletonOfMono i, isPushout i⟩

theorem liftAgainstMonos {A B : SSet.{u}} (p : A ⟶ B)
    (hp : ∀ n : ℕ, HasLiftingProperty (SSet.boundary.{u} n).ι p)
    {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] : HasLiftingProperty i p := by
  have h : (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hp n
  exact h i (by infer_instance)

end JointTopology.Homotopy
