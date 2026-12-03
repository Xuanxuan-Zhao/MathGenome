import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ModuleGZero
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ResolutionEulerIndependence

/-! The comparison of projective and finite-module Grothendieck groups. -/

universe u v

namespace KTheoryFoundations.Specs.A07

open C02Modules

/-- Over a right Noetherian ring where every finite right module admits a finite
projective resolution, the inclusion induces an isomorphism. Its inverse on the
class of a module is the alternating sum of any such resolution. -/
def EulerKZeroComparison : Prop :=
  ∀ (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ],
    (∀ M : finiteModuleCategoryValue.{u, max u v} R,
      Nonempty (FiniteProjectiveResolution R M.obj)) →
    ∃ e : KZero R ≃+ gZeroValue.{u, max u v} R,
      e.toAddMonoidHom = comparisonValue.{u, v} R ∧
      ∀ (M : finiteModuleCategoryValue.{u, max u v} R)
        (P : FiniteProjectiveResolution R M.obj), e.symm (ofValue M) = P.euler

end KTheoryFoundations.Specs.A07
