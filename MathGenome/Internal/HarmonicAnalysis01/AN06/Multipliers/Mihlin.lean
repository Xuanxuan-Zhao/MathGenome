import MathGenome.Internal.HarmonicAnalysis01.AN06.Multipliers.MihlinData
import MathGenome.Internal.FourierSobolev.P102.U3.Mihlin

/-! The classical Mihlin multiplier theorem on Euclidean space (AN06-D03-08). -/

open scoped NNReal

namespace AN06.Multipliers.Mihlin

open AN06.Fourier (Euclidean L2)

noncomputable section

abbrev Exponent := P102.U2.CZLpData.Exponent

abbrev StrongOperator (d : ℕ) (p : Exponent) := P102.U2.CZLpData.StrongOperator d p

/-- Agreement on the entire L²/Lᵖ intersection. -/
abbrev Agrees {d : ℕ} (T : L2 d →L[ℂ] L2 d) (p : Exponent) (R : StrongOperator d p) : Prop :=
  P102.U2.CZLpData.Agrees T p R

/-- Agreement on the full intersection for every pair of exponents. -/
abbrev PairwiseCompatible {d : ℕ} (R : ∀ p : Exponent, StrongOperator d p) : Prop :=
  P102.U2.CZLpData.PairwiseCompatible R

/-- The Mihlin bounds give the canonical L² multiplier and its unique bounded
extensions, with one constant for each dimension and exponent. -/
theorem mihlin (d : ℕ) (hd : 1 ≤ d) : ∃ C : Exponent → ℝ≥0,
    ∀ (m : Euclidean d → ℂ) (A : ℝ), SymbolBound m A →
      ∃ T : L2 d →L[ℂ] L2 d, HasL2Symbol T m ∧ ‖T‖ ≤ A ∧
        ∃ R : ∀ p : Exponent, StrongOperator d p,
          (∀ p, ‖R p‖ ≤ (C p : ℝ) * A) ∧
          (∀ p, Agrees T p (R p)) ∧ PairwiseCompatible R ∧
          (∀ (p : Exponent) (S : StrongOperator d p), Agrees T p S → S = R p) := by
  obtain ⟨C, hC⟩ := P102.U3.Mihlin.mihlin d hd
  refine ⟨C, ?_⟩
  intro m A hm
  exact hC m A (P102.U3.Mihlin.symbol_bound_nonneg hd hm) hm

/-- The a.e. Plancherel identity determines the L² operator. -/
theorem l2_unique (d : ℕ) (m : Euclidean d → ℂ) (T U : L2 d →L[ℂ] L2 d)
    (hT : HasL2Symbol T m) (hU : HasL2Symbol U m) : T = U :=
  P102.U3.Mihlin.l2_unique d m T U hT hU

/-- The L² symbol identity is invariant under changes at frequency zero. -/
theorem origin_irrelevant (d : ℕ) (hd : 1 ≤ d) (m n : Euclidean d → ℂ)
    (hmn : ∀ ξ, ξ ≠ 0 → m ξ = n ξ) (T : L2 d →L[ℂ] L2 d) :
    HasL2Symbol T m ↔ HasL2Symbol T n :=
  P102.U3.Mihlin.origin_irrelevant d hd m n hmn T

/-- Changing the symbol at zero preserves the bounded extension on each Lᵖ. -/
theorem extensions_eq_of_eq_off_origin (d : ℕ) (hd : 1 ≤ d) (m n : Euclidean d → ℂ)
    (hmn : ∀ ξ, ξ ≠ 0 → m ξ = n ξ) (T U : L2 d →L[ℂ] L2 d)
    (hT : HasL2Symbol T m) (hU : HasL2Symbol U n) (p : Exponent)
    (R S : StrongOperator d p) (hR : Agrees T p R) (hS : Agrees U p S) : R = S := by
  have hTU := l2_unique d n T U ((origin_irrelevant d hd m n hmn T).mp hT) hU
  subst U
  exact P102.U3.Mihlin.extension_unique T p R S hR hS

end

end AN06.Multipliers.Mihlin
