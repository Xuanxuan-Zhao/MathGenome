import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowCycleGroups
import MathGenome.Internal.CommutativeAlgebraDeepening.Specs.CommutativeAlgebraNotes.FinitePrimeFiltration
import Mathlib.AlgebraicGeometry.Stalk

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.ChowCycleSpecs
open scoped BigOperators

universe u

namespace Specs.SchemeFoundations.StalkPrimeFiltrationMultiplicity

/-- The point associated to a prime of the stalk at (x) is a generization of (x). -/
theorem generizes (P : Scheme.{u}) (x : P) (q : PrimeSpectrum (P.presheaf.stalk x)) :
    P.fromSpecStalk x q ⤳ x := by
  have h : P.fromSpecStalk x q ∈ Set.range (P.fromSpecStalk x) := ⟨q, rfl⟩
  rwa [Scheme.range_fromSpecStalk] at h

/-- The actual generization maps exhibit the target ring and module stalks as
localizations at the specified prime. -/
def stalkLocalizationType : Prop :=
  ∀ (P : Scheme.{u}) [IsLocallyNoetherian P] (F : P.Modules), IsCoherent F →
    ∀ (x : P) (q : PrimeSpectrum (P.presheaf.stalk x)),
    let y := P.fromSpecStalk x q
    let R := P.presheaf.stalk x
    let S := P.presheaf.stalk y
    let f := (P.presheaf.stalkSpecializes (generizes P x q)).hom
    letI : Algebra R S := f.toAlgebra
    letI : Module R (ModuleStalk F y) := Module.compHom (ModuleStalk F y) f
    IsLocalization q.asIdeal.primeCompl S ∧
      ∃ g : ModuleStalk F x →ₗ[R] ModuleStalk F y,
        (∀ m, g m = F.presheaf.stalkSpecializes (generizes P x q) m) ∧
        IsLocalizedModule q.asIdeal.primeCompl g

/-- At a prime with no proper subprime in the support, the actual stalk length equals
the number of times the prime occurs in the filtration. -/
def lengthEqCountType : Prop :=
  ∀ (P : Scheme.{u}) [IsLocallyNoetherian P] (F : P.Modules), IsCoherent F →
    ∀ (x : P) (U : CommutativeAlgebraNotes.PrimeFiltration (P.presheaf.stalk x) (ModuleStalk F x))
      (q : PrimeSpectrum (P.presheaf.stalk x)),
      (∀ q' ∈ Module.support (P.presheaf.stalk x) (ModuleStalk F x), q' ≤ q → q' = q) →
      let y := P.fromSpecStalk x q
      Module.length (P.presheaf.stalk y) (ModuleStalk F y) =
        by classical exact ∑ i : Fin U.length, (if U.prime i = q then 1 else 0 : ℕ∞)

end Specs.SchemeFoundations.StalkPrimeFiltrationMultiplicity
