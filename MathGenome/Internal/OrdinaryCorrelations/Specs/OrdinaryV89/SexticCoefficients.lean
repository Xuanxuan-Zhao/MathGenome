import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic

namespace OrdinaryV89

noncomputable section

/-- The nonprincipal character modulo three, with values in `ℂ`. -/
def epsilonThree : DirichletCharacter ℂ 3 :=
  (quadraticChar (ZMod 3)).ringHomComp (Int.castRingHom ℂ)

/-- The character component of the exceptions, recorded with the actual primitive level.
The principal entry is at level one. -/
def sexticExceptionalCharacters : Set (Σ q : ℕ, DirichletCharacter ℂ q) :=
  {⟨1, 1⟩, ⟨3, epsilonThree⟩}

/-- A pair set aside in the finite coefficient estimate. -/
def sexticExceptional {q : ℕ} (ψ : DirichletCharacter ℂ q) (v : ℝ) : Prop :=
  (⟨q, ψ⟩ : Σ q : ℕ, DirichletCharacter ℂ q) ∈ sexticExceptionalCharacters ∧ |v| ≤ 2

/-- The height parameter `Q_ω` for the pair `ω = (ψ, v)`. -/
def sexticHeight {q : ℕ} (ψ : DirichletCharacter ℂ q) (v : ℝ) : ℝ :=
  2 * (ψ.conductor : ℝ) * (3 + |v|)

/-- The fixed radius used for the polynomial test in Appendix B. -/
def sexticRadius : ℝ :=
  Real.exp (1 / 10 ^ 6)

/-- The summand in (rr-B) before division by the factorial. -/
def sexticCoefficientTerm {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (m : ℕ) (p : Nat.Primes) (a : ℕ+) : ℂ :=
  characterSequence ψ (p : ℕ) ^ (a : ℕ) *
    LocalUniformity.archimedeanTwist ((a : ℕ) * v) (p : ℕ) *
    (Real.log (((p : ℕ) ^ (a : ℕ) : ℕ) : ℝ) : ℂ) ^ m /
    ((a : ℕ) * ((p : ℕ) : ℂ) ^ (2 * (a : ℕ)))

/-- The prime-power coefficient `B_m(ψ,v)` in (rr-B), used for `1 ≤ m`.
The formula applies to the exceptional pairs as well. -/
def sexticCoefficient {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q)
    (v : ℝ) (m : ℕ) : ℂ :=
  (∑' pa : Nat.Primes × ℕ+, sexticCoefficientTerm ψ v m pa.1 pa.2) / (m.factorial : ℂ)

namespace SexticCoefficientsSpec

def epsilonThreeType := DirichletCharacter ℂ 3

def sexticExceptionalCharactersType := Set (Σ q : ℕ, DirichletCharacter ℂ q)

def sexticExceptionalType := ∀ {q : ℕ}, DirichletCharacter ℂ q → ℝ → Prop

def sexticHeightType := ∀ {q : ℕ}, DirichletCharacter ℂ q → ℝ → ℝ

def sexticRadiusType := ℝ

def sexticCoefficientTermType :=
  ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ → ℕ → Nat.Primes → ℕ+ → ℂ

def sexticCoefficientType :=
  ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ → ℕ → ℂ

def epsilonThreeValuesStatement : Prop :=
  ∀ n : ℕ, characterSequence epsilonThree n =
    if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1

def epsilonThreePrimitiveStatement : Prop :=
  epsilonThree.IsPrimitive

end SexticCoefficientsSpec

end
end OrdinaryV89
