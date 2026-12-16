import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FormsDefs

open Filter OrdinaryV89
open scoped BigOperators Topology

namespace ShiftLimits.FixedSpec

/-- Theorem 1.2 of the adopted paper, with the positive-argument restriction
in the sum. Coprime multiplicativity includes the identically zero case. -/
noncomputable def fixedOrderStatement : Prop := by
  classical
  exact ∀ (k : ℕ) (hk : 2 ≤ k) (b : Fin k → ArithmeticSequence),
    (∀ i, OneBounded (b i)) →
    (∀ i, LocalUniformity.CoprimeMultiplicative (b i)) →
    C_s k (b ⟨0, Nat.zero_lt_of_lt hk⟩) →
    ∀ (L : Fin k → AffineForm), Function.Injective (fun i => (L i).ratio) →
    ∀ (ψ : ArithmeticSequence), BoundedPeriodic ψ →
      Tendsto (fun N : ℕ =>
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ∀ i, 0 < (L i).eval (n : ℤ)),
          ψ n * ∏ i, b i ((L i).eval (n : ℤ)).toNat) / (N : ℂ))
        atTop (𝓝 0)

/-- The implication C → E, with affine arguments extended by zero
at nonpositive inputs. -/
noncomputable def cToEStatement : Prop :=
  ∀ (b : ArithmeticSequence), C b →
    ∀ (k : ℕ) (hk : 2 ≤ k) (f : Fin k → ArithmeticSequence),
      f ⟨0, Nat.zero_lt_of_lt hk⟩ = b →
      (∀ i, OneBounded (f i)) →
      (∀ i, LocalUniformity.CoprimeMultiplicative (f i)) →
      ∀ (L : Fin k → AffineForm), Function.Injective (fun i => (L i).ratio) →
        Tendsto (fun N : ℕ =>
          (∑ n ∈ Finset.Icc 1 N, affineProduct L f (n : ℤ)) / (N : ℂ)) atTop (𝓝 0)

end ShiftLimits.FixedSpec
