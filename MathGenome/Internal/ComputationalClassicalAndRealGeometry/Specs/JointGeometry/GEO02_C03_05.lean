import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_05_Standard
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_05_Points

/-! # Finite quotients and the standard monomial basis -/

universe u v

namespace Specs.JointGeometry.Groebner

open MvPolynomial

local notation "P[" n "," K "]" => MvPolynomial (Fin n) K

/-- The basis, the two finiteness tests, and the unit-ideal case of GEO02-C03-05. -/
def finiteQuotientStandardMonomialBasisType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (I : Ideal P[n,K]) (G : List P[n,K]), isGroebnerBasisValue m I G →
    (∃ b : Module.Basis (standardExponentsValue m I) K (P[n,K] ⧸ I),
      ∀ a, b a = Ideal.Quotient.mk I (monomial a.1 (1 : K))) ∧
    (FiniteDimensional K (P[n,K] ⧸ I) ↔
      ∀ i : Fin n, ∃ e : ℕ, 0 < e ∧ (X i : P[n,K]) ^ e ∈ initialIdealValue m I) ∧
    (FiniteDimensional K (P[n,K] ⧸ I) ↔
      (zeroLocus (AlgebraicClosure K) I).Finite) ∧
    (I = ⊤ → IsEmpty (standardExponentsValue m I) ∧ Subsingleton (P[n,K] ⧸ I))

/-- Enumeration uses the explicit leader exponents of the given Gröbner basis. -/
def standardMonomialEnumerationType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (I : Ideal P[n,K]) (G : List P[n,K]), isGroebnerBasisValue m I G →
    let leaders := G.map fun g i => m.degree g i
    (enumerateStandardExponentsValue leaders = none ↔
      ¬ FiniteDimensional K (P[n,K] ⧸ I)) ∧
    (enumerateStandardExponentsValue leaders = none ↔
      ¬ (zeroLocus (AlgebraicClosure K) I).Finite) ∧
    ∀ s, enumerateStandardExponentsValue leaders = some s →
      (∀ a : Fin n →₀ ℕ, (fun i => a i) ∈ s ↔ a ∈ standardExponentsValue m I) ∧
      ∀ i : Fin n, (X i : P[n,K]) ^ leaderBoxBoundValue leaders ∈ initialIdealValue m I

end Specs.JointGeometry.Groebner
