import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruence
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Substitution

universe s x

namespace UniversalAlgebra

variable {S : Signature.{s}} {X : Type x}

/-- Finite derivability from a set of identities over the common variable set `X`.
The rules apply to arbitrary variable sets, including the infinite sets used in C08. -/
inductive EquationalDerivation (E : Set (Term S X × Term S X)) :
    Term S X → Term S X → Prop where
  | premise {p q} : (p, q) ∈ E → EquationalDerivation E p q
  | refl (p) : EquationalDerivation E p p
  | symm {p q} : EquationalDerivation E p q → EquationalDerivation E q p
  | trans {p q r} :
      EquationalDerivation E p q → EquationalDerivation E q r → EquationalDerivation E p r
  | app (σ : S.Symbol) {p q : Fin (S.arity σ) → Term S X} :
      (∀ i, EquationalDerivation E (p i) (q i)) →
        EquationalDerivation E (Term.app σ p) (Term.app σ q)
  | subst (f : X → Term S X) {p q} :
      EquationalDerivation E p q →
        EquationalDerivation E (SubstitutionSpec.substValue f p) (SubstitutionSpec.substValue f q)

namespace DerivationsSpec

open AbsoluteTermAlgebraSpec (algebraValue)

def CongruenceType :=
  ∀ {S : Signature.{s}} {X : Type x},
    Set (Term S X × Term S X) → Congruence (algebraValue S X)

def congruenceValue (E : Set (Term S X × Term S X)) : Congruence (algebraValue S X) where
  toSetoid :=
    { r := EquationalDerivation E
      iseqv := ⟨EquationalDerivation.refl, EquationalDerivation.symm,
        EquationalDerivation.trans⟩ }
  compatible σ _ _ := EquationalDerivation.app σ

end DerivationsSpec
end UniversalAlgebra
