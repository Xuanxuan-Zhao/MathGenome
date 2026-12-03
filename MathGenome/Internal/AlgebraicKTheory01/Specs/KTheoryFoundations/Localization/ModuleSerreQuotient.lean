import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.FiniteTorsionModules
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.SerreQuotient

/-!
# The Serre quotient of finite modules by localization torsion
-/

open CategoryTheory CategoryTheory.Limits

universe u v

namespace KTheoryFoundations.Specs.D05ModuleQuotient

/-- For every commutative Noetherian ring and every multiplicative subset, the Serre
quotient by the finite torsion modules is exactly equivalent to the category of finite
modules over the localized ring. Under the equivalence, the quotient functor identifies
with module localization. The size parameter allows the modules to be taken in the
same universe as the ring. -/
def ExactEquivalence : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] [Small.{v} R] (S : Submonoid R),
    let A := D05Torsion.FiniteModules.{u, v} R
    let P := D05Torsion.torsionPropertyValue.{u, v} R S
    ∃ ab : Abelian A,
      letI : Abelian A := ab
      ∃ serre : P.IsSerreClass,
        letI : P.IsSerreClass := serre
        ∃ e : D04Serre.quotient P ≌ D05Torsion.FiniteModules.{u, v} (Localization S),
          Nonempty (D04Serre.quotientFunctor P ⋙ e.functor ≅ D05Torsion.localizationValue R S) ∧
            PreservesFiniteLimits e.functor ∧ PreservesFiniteColimits e.functor ∧
            PreservesFiniteLimits e.inverse ∧ PreservesFiniteColimits e.inverse

end KTheoryFoundations.Specs.D05ModuleQuotient
