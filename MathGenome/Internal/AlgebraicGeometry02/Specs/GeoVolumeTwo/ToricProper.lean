import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricOrbits
import Mathlib.AlgebraicGeometry.Morphisms.Proper

open AlgebraicGeometry CategoryTheory
namespace GeoVolumeTwo.ToricProperSpec
open Toric
universe u

def completeness : Prop :=
  ∀ {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    {Δ : Set (Set (RealSpace N))} (A : Model k Δ),
    IsProper A.X.hom ↔ support Δ = Set.univ

/-- The two embeddings are dense open immersions by Model.openT and Model.dense.
The equality thus gives an isomorphism of dense opens over the target. -/
def subdivision : Prop :=
  ∀ {k : Type u} [Field k] {N : Type u} [AddCommGroup N]
    {Δ Θ : Set (Set (RealSpace N))} (A : Model k Δ) (B : Model k Θ),
    Subdivides Δ Θ → ∀ p, Induced A B (RingHom.id k) LinearMap.id p →
      IsProper p ∧ A.embedding.left ≫ p = B.embedding.left

end GeoVolumeTwo.ToricProperSpec
