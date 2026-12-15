import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CongruenceExpansion

open Filter
open scoped Topology

namespace OrdinaryV89.CongruenceExpansionSpec

open LocalUniformity.CongruenceExpansionSpec (recordCount)
open LocalUniformity.GramSpec (kappa)

/-- Lemma C.7 of the companion with the prime error at the width adopted in
Section 28. The estimate is uniform in both endpoint switches. -/
def congruenceExpansionStatement : Prop :=
  ∀ A₁ B L U C₀ : ℝ, 100 ≤ A₁ → 0 ≤ B → 0 < L → L ≤ U → 0 ≤ C₀ →
  ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (T D : ℝ → ℝ) (n k : ℝ → ℕ)
      (x : (N : ℝ) → Fin (k N) → ℝ) (a : (N : ℝ) → Fin (k N) → (ZMod (n N))ˣ),
      (∀ᶠ N in atTop, 0 < T N ∧ 1 ≤ D N ∧ 0 < n N ∧
        (n N : ℝ) ≤ N ^ B ∧ 0 < k N ∧
        (∀ i, L * N ≤ x N i ∧ x N i ≤ U * N) ∧
        (∀ i j, i ≠ j → 1 ≤ |x N i - x N j|)) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, D N ≤ Real.log N ^ ε) →
      Tendsto (fun N => kappa delta0 N (T N) * Real.log N ^ (2 * A₁)) atTop (𝓝 0) →
      ∀ᶠ N in atTop, ∀ includeLeft includeRight : Bool,
        (k N : ℝ) * ((primeBand (T N) includeLeft includeRight).card : ℝ) ^ 2 /
            D N ≤ (recordCount m (n N) (k N) (x N) (a N) (T N) C₀
              includeLeft includeRight : ℝ) →
        Real.sqrt (n N : ℝ) * N / (k N : ℝ) ≤ C * D N * Real.log N ^ (200 : ℕ)

end OrdinaryV89.CongruenceExpansionSpec
