import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.TermConditions

universe s u w

namespace UniversalAlgebra.JonssonSufficiencySpec

/-- A Jónsson sequence of terms forces the distributive law on congruences. -/
def AlgebraType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} {n : ℕ}
    {t : Fin (n + 1) → Term S (Fin 3)},
    TermConditionsSpec.jonssonValue M t → TermConditionsSpec.algebraDistributiveValue M

/-- One sequence satisfying the identities throughout a class of set algebras
gives congruence distributivity in each of its members. -/
def ClassType : Prop :=
  ∀ {S : Signature.{s}} {K : SetAlgClass.{s, w} S},
    SetTermConditionsSpec.hasJonssonValue K → SetTermConditionsSpec.classDistributiveValue K

end UniversalAlgebra.JonssonSufficiencySpec
