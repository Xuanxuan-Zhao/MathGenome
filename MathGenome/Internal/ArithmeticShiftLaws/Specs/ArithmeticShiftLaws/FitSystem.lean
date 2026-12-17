import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Germs
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeSpaces
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic

namespace ArithmeticShiftLaws.FitSystemSpec

open scoped BigOperators

/-- The table is multilinear in the exceptional coordinates and linear in the
tail variable. The latter is curried so it is present even when the prime set is empty. -/
abbrev FitTable (F : ℕ → ℂ) (Q₀ : Finset ℕ) :=
  MultilinearMap ℂ (fun p : Q₀ => PrimeSpacesSpec.PrimeSpace F (p : ℕ))
    (GermsSpec.RowDual F →ₗ[ℂ] ℂ)

/-- Feasible data for the finite minimization theorem. The intrinsic multiplication,
finite exceptional prime set, and table are inputs. -/
structure FitSystem (F : ℕ → ℂ) (B : GermsSpec.IntrinsicData F)
    (Q₀ : Finset ℕ) (T : FitTable F Q₀)
    (A : Type) [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A] where
  subalgebra : Subalgebra ℂ A
  π :
    letI := B.toGermAlgebra.toCommRing
    letI := B.toGermAlgebra.toAlgebra
    subalgebra →ₐ[ℂ] GermsSpec.RowDual F
  surjective_π : Function.Surjective π
  j : ∀ p : Q₀, PrimeSpacesSpec.PrimeSpace F (p : ℕ) →ₗ[ℂ] A
  j_unit : ∀ p : Q₀, j p (PrimeSpacesSpec.primeSpaceUnit F (p : ℕ)) = 1
  L : A →ₗ[ℂ] ℂ
  fit : ∀ (x : subalgebra) (ξ : ∀ p : Q₀, PrimeSpacesSpec.PrimeSpace F (p : ℕ)),
    L ((x : A) * ∏ p : Q₀, j p (ξ p)) = T ξ (π x)

abbrev FitTableType := type_of% @FitTable
abbrev FitSystemType := type_of% @FitSystem
abbrev fitSystemValue := FitSystem

end ArithmeticShiftLaws.FitSystemSpec
