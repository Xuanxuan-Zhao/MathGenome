import MathGenome.Internal.CommutativeAlgebraDeepening.Specs.CommutativeAlgebraNotes.IdealTorsion
import MathGenome.Internal.AdvancedCommutativeAlgebra.Specs.AdvCommAlg.CohenMacaulay.Definitions
import Mathlib.RingTheory.KrullDimension.Polynomial

/-! Local cohomology for the annihilator induction in GEO02-D03-A02.
The coefficient ring stays fixed when the modules are quotients or subquotients. -/

open CategoryTheory
open Specs.CommutativeAlgebraNotes.IdealTorsion
open AdvCommAlg.CohenMacaulay.Specs (CohenMacaulayRingValue)

namespace JointGeometry.Specs.GEO02_D03_A02_Cohomology

universe u

/-- Degree-zero local cohomology is the functor of supported sections. -/
def degreeZeroSectionsType : Prop :=
  ∀ {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R),
    Nonempty (localCohomology.{u} I 0 ≅ idealTorsionFunctor I)

/-- Supported sections are precisely the elements killed by some ideal power. -/
def memSupportedSectionsType : Prop :=
  ∀ {R : Type u} [CommRing R] (I : Ideal R) (M : ModuleCat.{u} R) (x : M),
    x ∈ idealTorsion I M ↔ ∃ n : ℕ, 1 ≤ n ∧ ∀ a ∈ I ^ n, a • x = 0

/-- An annihilating scalar also annihilates all local cohomology groups. -/
def scalarAnnihilatesLocalCohomologyType : Prop :=
  ∀ {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (M : ModuleCat.{u} R) (q : ℤ) (a : R),
    (∀ x : M, a • x = 0) → ∀ x : (localCohomology I q).obj M, a • x = 0

/-- Powers annihilating the adjacent terms of the long exact sequence
add to give an annihilating power for the intervening term. -/
def localCohomologyAnnihilatorPowersType : Prop :=
  ∀ {R : Type u} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    {S : ShortComplex (ModuleCat.{u} R)} (_ : S.ShortExact) (q : ℤ)
    (t : R) (a b : ℕ),
    let H := fun q M => (localCohomology I q).obj M
    ((∀ x : H (q - 1) S.X₃, t ^ a • x = 0) →
      (∀ x : H q S.X₂, t ^ b • x = 0) →
      ∀ x : H q S.X₁, t ^ (a + b) • x = 0) ∧
    ((∀ x : H q S.X₁, t ^ a • x = 0) →
      (∀ x : H q S.X₃, t ^ b • x = 0) →
      ∀ x : H q S.X₂, t ^ (a + b) • x = 0) ∧
    ((∀ x : H q S.X₂, t ^ a • x = 0) →
      (∀ x : H (q + 1) S.X₁, t ^ b • x = 0) →
      ∀ x : H q S.X₃, t ^ (a + b) • x = 0)

/-- There is no local cohomology with empty support. -/
def localCohomologyEmptySupportType : Prop :=
  ∀ {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) (q : ℤ),
    Subsingleton ((localCohomology (⊤ : Ideal R) q).obj M)

/-- For support of positive or zero codimension, the height of the ideal gives
the vanishing range for local cohomology of a Cohen–Macaulay ring. -/
def localCohomologyBelowHeightType : Prop :=
  ∀ {R : Type u} [CommRing R] [IsNoetherianRing R],
    CohenMacaulayRingValue R → ∀ (I : Ideal R) (q : ℕ),
    (q : ℕ∞) < I.height →
    Subsingleton ((localCohomology I (q : ℤ)).obj (ModuleCat.of R R))

/-- In a polynomial ring the codimension of a nonempty closed subset is
the number of variables minus the dimension of its coordinate ring. -/
def polynomialLocalCohomologyBelowCodimensionType : Prop :=
  ∀ (K : Type u) [Field K] (m : ℕ),
    let R := MvPolynomial (Fin m) K
    ∀ (I : Ideal R) (e q : ℕ), ringKrullDim (R ⧸ I) = e → q < m - e →
      Subsingleton ((localCohomology I (q : ℤ)).obj (ModuleCat.of R R))

end JointGeometry.Specs.GEO02_D03_A02_Cohomology
