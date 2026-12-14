import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSymbols

namespace LocalUniformity.Eisenstein.RecipSpec

def jacobiStatement : Prop :=
  ∀ (P : NonzeroIdeal), P.val.IsPrime → (3 : Integer) ∉ P.val →
    ∀ A : MulChar (Integer ⧸ P.val) ℂ, (∀ a, A a = residueSymbol 3 P a) →
      primeJacobiSum P A A = -embedding (normalizedGenerator P)

def gaussCubeStatement : Prop :=
  ∀ (P : NonzeroIdeal), P.val.IsPrime → (3 : Integer) ∉ P.val →
    ∀ A : MulChar (Integer ⧸ P.val) ℂ, (∀ a, A a = residueSymbol 3 P a) →
      primeGaussSum P A ^ 3 = -embedding (normalizedGenerator P) * (idealNorm P : ℂ)

def reciprocityStatement : Prop :=
  ∀ (I J : NonzeroIdeal) (a b : Integer),
    principal a = I.val → principal b = J.val →
    IsPrimary a → IsPrimary b → I.val ⊔ J.val = ⊤ →
    cubicSymbol J a = cubicSymbol I b

def omegaSupplementStatement : Prop :=
  ∀ (I : NonzeroIdeal) (d : Integer) (i j : ℤ),
    principal d = I.val → i ∈ ({-1, 0, 1} : Set ℤ) → j ∈ ({-1, 0, 1} : Set ℤ) →
    d - (1 + ramifiedInteger ^ 2 * (i : Integer) + ramifiedInteger ^ 3 * (j : Integer))
      ∈ principal 9 →
    cubicSymbol I integralOmega = omega ^ i

def lambdaSupplementStatement : Prop :=
  ∀ (I : NonzeroIdeal) (d : Integer) (i j : ℤ),
    principal d = I.val → i ∈ ({-1, 0, 1} : Set ℤ) → j ∈ ({-1, 0, 1} : Set ℤ) →
    d - (1 + ramifiedInteger ^ 2 * (i : Integer) + ramifiedInteger ^ 3 * (j : Integer))
      ∈ principal 9 →
    cubicSymbol I ramifiedInteger = omega ^ (-j)

end LocalUniformity.Eisenstein.RecipSpec
