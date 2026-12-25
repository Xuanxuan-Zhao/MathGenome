import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_05_Standard
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_05_Points

/-! # Finite quotients and the standard monomial basis -/

universe u v

namespace JointGeometry.Groebner

open MvPolynomial

variable {n : ℕ} {K : Type u} [Field K]

local notation "P" => MvPolynomial (Fin n) K

/-- The standard monomials give a basis of the quotient over the coefficient field.
Pure powers in the initial ideal and finiteness of the geometric zero locus
both characterize finite dimension. -/
theorem finiteQuotientStandardMonomialBasis (m : MonomialOrder.{0, v} (Fin n))
    (I : Ideal P) (G : List P) (hG : isGroebnerBasis m I G) :
    (∃ b : Module.Basis (standardExponents m I) K (P ⧸ I),
      ∀ a, b a = Ideal.Quotient.mk I (monomial a.1 (1 : K))) ∧
    (FiniteDimensional K (P ⧸ I) ↔
      ∀ i : Fin n, ∃ e : ℕ, 0 < e ∧ (X i : P) ^ e ∈ initialIdeal m I) ∧
    (FiniteDimensional K (P ⧸ I) ↔ (zeroLocus (AlgebraicClosure K) I).Finite) ∧
    (I = ⊤ → IsEmpty (standardExponents m I) ∧ Subsingleton (P ⧸ I)) :=
  ⟨existsStandardMonomialBasis m I G hG, finiteDimensional_iff_purePowers m I G hG,
    finiteQuotientIffFiniteZeroLocus K (Fin n) I, (unitIdeal_standardMonomials m I G hG).2⟩

/-- Given the leader exponent vectors, finite enumeration uses only natural-number
comparisons and finite sets. Success gives exactly the basis indices. -/
theorem standardMonomialEnumeration (m : MonomialOrder.{0, v} (Fin n))
    (I : Ideal P) (G : List P) (hG : isGroebnerBasis m I G) :
    let leaders := G.map fun g i => m.degree g i
    (enumerateStandardExponents leaders = none ↔ ¬ FiniteDimensional K (P ⧸ I)) ∧
    (enumerateStandardExponents leaders = none ↔ ¬ (zeroLocus (AlgebraicClosure K) I).Finite) ∧
    ∀ s, enumerateStandardExponents leaders = some s →
      (∀ a : Fin n →₀ ℕ, (fun i => a i) ∈ s ↔ a ∈ standardExponents m I) ∧
      ∀ i : Fin n, (X i : P) ^ leaderBoxBound leaders ∈ initialIdeal m I := by
  have hnone := enumerateStandardExponents_eq_none_iff m I G hG
  have hfinite := (finiteQuotientStandardMonomialBasis m I G hG).2.2.1
  exact ⟨hnone, hnone.trans (not_congr hfinite), enumerateStandardExponents_eq_some m I G hG⟩

end JointGeometry.Groebner
