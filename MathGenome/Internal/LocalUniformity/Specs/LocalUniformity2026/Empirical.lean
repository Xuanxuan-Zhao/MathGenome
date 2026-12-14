import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Responses
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Net

open Filter

namespace LocalUniformity.EmpiricalSpec

open ResponsesSpec

noncomputable section

/-- A single row's contribution. The omitted diagonal is set to zero. -/
def draw {primes : Finset ℕ} (N : ℕ) (rs : Residues primes)
    (Wc : ℕ → ℝ) (a : Rows primes) (q : Label primes) (r : Fin q.val)
    (B : IntegerSequence) (p : Label primes) : ℂ :=
  if p = q then 0 else
    ((p.val : ℝ) * q.val / N : ℝ) •
      ∑ i ∈ grid N q.val r ∩ grid N p.val (rs p),
        (Wc i : ℂ) * conjugate (B (progressionIndex q.val i)) *
          a p (progressionIndex p.val i)

def avoidLaw {primes : Finset ℕ} (ν : ℕ → ℝ) (q p : Label primes) : ℝ :=
  if p = q then 0 else ν p.val / (1 - ν q.val)

def drawEstimatesStatement : Prop :=
  ∀ {primes : Finset ℕ} (P h c D₀ D₁ : ℝ) (N : ℕ)
    (ν : ℕ → ℝ) (rs : Residues primes) (Wc : ℕ → ℝ) (a : Rows primes)
    (q : Label primes) (r : Fin q.val) (B : IntegerSequence),
    0 < P → 0 < h → 0 < c → c * (h * P) ≤ N →
    QuantSpec.PrimeBandLaw P primes ν → q.val ≤ N → ν q.val ≤ 1 / 2 →
    1 ≤ D₀ → 1 ≤ D₁ → ClippedWeight N D₀ Wc → Count N ν rs D₁ →
    (∀ p, OneBoundedOnIntegers (a p)) → OneBoundedOnIntegers B →
    let Z := draw N rs Wc a q r B
    let K := D₀ * (1 + 4 / c * (P / h))
    IsProbabilityWeight (Finset.univ : Finset (Label primes)) (avoidLaw ν q) ∧
    ‖(∑ p, avoidLaw ν q p • Z p) - response N ν rs Wc a q r B‖ ≤
      4 * massConstant * D₀ * D₁ / primes.card ∧
    (∀ p, ‖Z p‖ ≤ K) ∧
    (∑ p, avoidLaw ν q p * ‖Z p‖) ≤ 2 * massConstant * D₀ * D₁ ∧
    (∑ p, avoidLaw ν q p * ‖Z p‖ ^ 2) ≤ 2 * massConstant * D₀ * D₁ * K

/-- The integer-coordinate sampling conclusion, uniform over all data satisfying
the count event. The length bounds include each fixed local level after rounding. -/
def approximationStatement.{u} : Prop :=
  ∀ {ι : Type u} (l : Filter ι) (t h P X : ι → ℝ)
    (primes : ι → Finset ℕ) (ν : ι → ℕ → ℝ)
    (k factors : ℕ) (A C E c : ℝ) (J : ℕ),
    QuantSpec.LocalScale l t h P X primes ν →
    0 < A → 0 < C → 0 < E → 0 < c →
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ x in l, ∀ (N : ℕ) (D₀ D₁ : ℝ)
      (S T : Set IntegerSequence),
      c * (h x * P x) ≤ N → (N : ℝ) ≤ P x ^ J →
      CutoffBounds D₀ D₁ (Real.exp (t x ^ E)) →
      ControlledFamilyAt k factors (t x) C S →
      ControlledFamilyAt k factors (t x) C T →
      let ξ := Real.exp (-(t x ^ A)) / 1000
      let δ := ξ / (100 * massConstant * D₀ * D₁)
      ∃ (n : ℕ) (center : Fin n → IntegerSequence),
        NetSpec.IsInternalNet S (-1) N δ center ∧
        Real.log (n : ℝ) ≤ Real.exp (t x ^ F) ∧
        ∀ (rs : Residues (primes x)) (Wc : ℕ → ℝ) (a : Rows (primes x)),
        ClippedWeight N D₀ Wc → Count N (ν x) rs D₁ → (∀ p, a p ∈ S) →
        ∃ (s : Sample (primes x) (sampleSize (P x) (h x)))
          (j : Fin (sampleSize (P x) (h x)) → Fin n)
          (b : Rows (primes x)),
        (∀ v, b (s v) = center (j v)) ∧
        (∀ v, ∀ i ∈ grid N (s v).val (rs (s v)),
          ‖a (s v) (progressionIndex (s v).val i) -
            center (j v) (progressionIndex (s v).val i)‖ ≤ δ) ∧
        ∀ q, absent s q → ∀ (r : Fin q.val),
          absoluteMass N (empiricalLaw s) rs Wc (fun _ _ => 1) q r (fun _ => 1) ≤
            2 * massConstant * D₀ * D₁ ∧
          ∀ B ∈ T, ‖empiricalResponse N s rs Wc b q r B -
            response N (ν x) rs Wc a q r B‖ ≤ 5 * ξ

end
end LocalUniformity.EmpiricalSpec
