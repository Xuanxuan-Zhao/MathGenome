import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.StarSupport
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SupportBundle

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
namespace GeoVolumeTwo.StarProjectiveSpec
open Toric SupportSpec
universe u

/-- The unique toric map for the identity lattice map is the composite,
by functoriality. On a common cone its base change is the chart identity. -/
def projective : Prop :=
  ∀ {k N : Type u} [Field k] [AddCommGroup N] {Δ Γ : Set (Set (RealSpace N))}
    (A : Model k Γ) (B : Model k Δ), StarSequence Δ Γ →
    Subdivides Γ Δ ∧
    (∃! p, Induced A B (RingHom.id k) LinearMap.id p) ∧
    ∀ p, Induced A B (RingHom.id k) LinearMap.id p →
      IsProper p ∧ A.embedding.left ≫ p = B.embedding.left ∧
      (∃ (h : RealSpace N → ℝ) (L : LineBundle A.X.left),
        IntegralSupport Δ Γ h ∧ Support Γ Δ h ∧ Frames A h L ∧ IsRelativelyAmple p L) ∧
      (∀ U : B.X.left.affineOpens, ClassicallyProjective (p ∣_ U.1)) ∧
      ∀ σ (s : σ ∈ Δ) (t : σ ∈ Γ),
        IsPullback (A.j σ t) (𝟙 (chartSpec k σ)) p (B.j σ s)

end GeoVolumeTwo.StarProjectiveSpec
