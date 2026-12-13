import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.StarProjective
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ToricSmooth

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
namespace GeoVolumeTwo.BIR01Spec
open Toric
universe u

/-- Both models have embeddings of the same split torus.
Their dense open images witness birationality. The pullback identifies the
whole inverse image of each regular chart with that chart. -/
def resolution : Prop :=
  ∀ {k N : Type u} [Field k] [AddCommGroup N] {Δ : Set (Set (RealSpace N))}
    (B : Model k Δ),
    ∃ (Γ : Set (Set (RealSpace N))) (A : Model k Γ) (p : A.X.left ⟶ B.X.left),
      Subdivides Γ Δ ∧ (∀ σ ∈ Γ, Regular σ) ∧ Smooth A.X.hom ∧
      Induced A B (RingHom.id k) LinearMap.id p ∧ IsProper p ∧
      A.embedding.left ≫ p = B.embedding.left ∧
      (∃ L : LineBundle A.X.left, IsRelativelyAmple p L) ∧
      (∀ U : B.X.left.affineOpens, ClassicallyProjective (p ∣_ U.1)) ∧
      ∀ σ (s : σ ∈ Δ), Regular σ → ∃ t : σ ∈ Γ,
        IsPullback (A.j σ t) (𝟙 (chartSpec k σ)) p (B.j σ s)

end GeoVolumeTwo.BIR01Spec
