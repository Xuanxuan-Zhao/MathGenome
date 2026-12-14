import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Gram
import Mathlib.Data.Nat.Totient

open Filter
open scoped Topology

namespace LocalUniformity.CongruenceExpansionSpec

/-- Number of characters trivial on the subgroup of mth powers. -/
noncomputable def kernelSize (m n : ℕ) : ℕ :=
  Nat.card {χ : DirichletCharacter ℂ n // χ ^ m = 1}

def kernelBoundStatement : Prop :=
  ∀ (m n : ℕ), 1 ≤ m → 0 < n → kernelSize m n ≤ (2 * m) ^ n.primeFactors.card

def totientRatioStatement : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    c * Real.sqrt (n : ℝ) ≤ (n.totient : ℝ) / kernelSize m n

/-- Count all ordered records with the prescribed positional tolerance and
congruence, counting each tuple of indices and prime values once. -/
noncomputable def recordCount (m n k : ℕ) (x : Fin k → ℝ) (a : Fin k → (ZMod n)ˣ)
    (T C₀ : ℝ) (includeLeft includeRight : Bool) : ℕ := by
  classical
  let P := GramSpec.primeBand T includeLeft includeRight
  exact ((((Finset.univ : Finset (Fin k)).product Finset.univ).product (P.product P)).filter
    fun ((i, j), (p, q)) =>
      |(p : ℝ) * x i - (q : ℝ) * x j| ≤ C₀ * T ∧ Nat.Coprime (p * q) n ∧
      (q : ZMod n) ^ m * (a i : ZMod n) = (p : ZMod n) ^ m * (a j : ZMod n)).card

/-- The uniform asymptotic estimate for one-separated lists at scale N.
The eventual implication is uniform in the endpoint choices. -/
def congruenceExpansionStatement : Prop :=
  ∀ Δ : ℝ, 0 < Δ → Δ ≤ WidthSpec.delta →
  ∀ A₁ B L U C₀ : ℝ, 100 ≤ A₁ → 0 ≤ B → 0 < L → L ≤ U → 0 ≤ C₀ →
  ∀ m : ℕ, 1 ≤ m → ∃ C : ℝ, 0 < C ∧
    ∀ (T D : ℝ → ℝ) (n k : ℝ → ℕ)
      (x : (N : ℝ) → Fin (k N) → ℝ) (a : (N : ℝ) → Fin (k N) → (ZMod (n N))ˣ),
      (∀ᶠ N in atTop, 0 < T N ∧ 1 ≤ D N ∧ 0 < n N ∧
        (n N : ℝ) ≤ N ^ B ∧ 0 < k N ∧
        (∀ i, L * N ≤ x N i ∧ x N i ≤ U * N) ∧
        (∀ i j, i ≠ j → 1 ≤ |x N i - x N j|)) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, D N ≤ Real.log N ^ ε) →
      Tendsto (fun N => GramSpec.kappa Δ N (T N) * Real.log N ^ (2 * A₁)) atTop (𝓝 0) →
      ∀ᶠ N in atTop, ∀ includeLeft includeRight : Bool,
        (k N : ℝ) * ((GramSpec.primeBand (T N) includeLeft includeRight).card : ℝ) ^ 2 /
            D N ≤ (recordCount m (n N) (k N) (x N) (a N) (T N) C₀
              includeLeft includeRight : ℝ) →
        Real.sqrt (n N : ℝ) * N / (k N : ℝ) ≤ C * D N * Real.log N ^ (200 : ℕ)

end LocalUniformity.CongruenceExpansionSpec
