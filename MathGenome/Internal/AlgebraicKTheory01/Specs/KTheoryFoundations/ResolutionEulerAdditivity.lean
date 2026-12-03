import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ResolutionEulerIndependence

/-! The Euler relation for a short exact sequence of right modules. -/

universe u v

namespace KTheoryFoundations.Specs

/-- Given finite projective resolutions of the ends, the middle module has one,
and every finite projective resolution of the middle has the additive Euler class. -/
def FiniteProjectiveResolutionEulerAdditivity : Prop :=
  ∀ {R : Type u} [Ring R] {L M N : Type v}
    [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]
    [Module Rᵐᵒᵖ L] [Module Rᵐᵒᵖ M] [Module Rᵐᵒᵖ N]
    (i : L →ₗ[Rᵐᵒᵖ] M) (p : M →ₗ[Rᵐᵒᵖ] N),
    Function.Injective i → Function.Exact i p → Function.Surjective p →
    ∀ (P : FiniteProjectiveResolution R L) (Q : FiniteProjectiveResolution R N),
      ∃ _ : FiniteProjectiveResolution R M,
        ∀ S : FiniteProjectiveResolution R M, S.euler = P.euler + Q.euler

end KTheoryFoundations.Specs
