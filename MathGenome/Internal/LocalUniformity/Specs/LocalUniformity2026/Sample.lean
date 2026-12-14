import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Empirical
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SampleUniform

open Filter MeasureTheory
open scoped BigOperators

namespace LocalUniformity.SampleSpec

open ResponsesSpec SampleUniformSpec Classical

noncomputable section

/-- Off-diagonal pairing in the integer coordinates, with the clipped weight. -/
def offDiagonal {primes : Finset ℕ} (N : ℕ) (ν : ℕ → ℝ)
    (rs : Residues primes) (Wc : ℕ → ℝ) (a b : Rows primes) : ℂ :=
  ∑ q : Label primes, ν q.val • response N ν rs Wc a q (rs q) (b q)

def responseSup {primes : Finset ℕ} (N : ℕ) (ν : ℕ → ℝ)
    (rs : Residues primes) (Wc : ℕ → ℝ) (a : Rows primes)
    (q : Label primes) (r : Fin q.val) (T : Set IntegerSequence) : ℝ :=
  sSup ((fun B => ‖response N ν rs Wc a q r B‖) '' T)

def allResidueMean {primes : Finset ℕ} (N : ℕ) (ν : ℕ → ℝ)
    (rs : Residues primes) (Wc : ℕ → ℝ) (a : Rows primes)
    (tests : (q : Label primes) → Fin q.val → Set IntegerSequence) : ℝ :=
  ∑ q : Label primes, ν q.val *
    ((q.val : ℝ)⁻¹ * ∑ r : Fin q.val, responseSup N ν rs Wc a q r (tests q r))

def omittedMassStatement : Prop :=
  ∀ {primes : Finset ℕ} {m : ℕ} (P : ℝ) (ν : ℕ → ℝ)
    (s : Sample primes m), QuantSpec.PrimeBandLaw P primes ν →
    (∑ q : Inside s, ν q.val.val) ≤ 2 * (m : ℝ) / primes.card

/-- Fixed nets cover all lengths up to L. The weight at each length is
prescribed before drawing the current residues. The row array can depend on
all residues. The exceptional set is defined without the count event. -/
def samplingStatement.{u} : Prop :=
  ∀ {ι : Type u} (l : Filter ι) (t h P X : ι → ℝ)
    (primes : ι → Finset ℕ) (ν : ι → ℕ → ℝ)
    (A C c : ℝ) (J : ℕ), QuantSpec.LocalScale l t h P X primes ν →
    0 < A → 0 < C → 0 < c →
    ∀ E : ℝ, 0 < E → ∀ᶠ x in l,
      ∀ (L K H : ℕ) (D₀ D₁ : ℝ) (S T : Set IntegerSequence)
        (center : Fin K → IntegerSequence) (test : Fin H → IntegerSequence),
        (L : ℝ) ≤ P x ^ J →
        CutoffBounds D₀ D₁ (Real.exp (t x ^ C)) →
        (∀ a ∈ S, OneBoundedOnIntegers a) →
        (∀ B ∈ T, OneBoundedOnIntegers B) →
        let ρ := Real.exp (-(t x ^ A))
        let ξ := ρ / 1000
        let m := sampleSize (P x) (h x)
        NetSpec.IsInternalNet S (-1) L (mesh D₀ D₁ ξ) center →
        NetSpec.IsInternalNet T (-1) L (mesh D₀ D₁ ξ) test →
        Real.log (K : ℝ) ≤ Real.exp (t x ^ C) →
        Real.log (H : ℝ) ≤ Real.exp (t x ^ C) →
        ∀ (Wc : Fin L → ℕ → ℝ)
          (tests : Fin L → (q : Label (primes x)) → Fin q.val → Set IntegerSequence),
          (∀ n q r, tests n q r ⊆ T) →
          let bad := exceptional m L (ν x) Wc tests center D₀ D₁ ξ
          (residueMeasure (primes x)).real bad ≤ Real.exp (-(t x ^ E)) ∧
          ∀ (n : Fin L) (rs : Residues (primes x)),
            rs ∉ bad →
            let N := n.val + 1
            c * (h x * P x) ≤ N →
            ClippedWeight N D₀ (Wc n) → Count N (ν x) rs D₁ →
            ∀ a : Rows (primes x), (∀ p, a p ∈ S) →
            (∃ (s : Sample (primes x) m) (j : Fin m → Fin K),
              (∀ v, ∀ i ∈ grid N (s v).val (rs (s v)),
                ‖a (s v) (progressionIndex (s v).val i) -
                  center (j v) (progressionIndex (s v).val i)‖ ≤ mesh D₀ D₁ ξ) ∧
              ∀ q, absent s q → ∀ r : Fin q.val,
                absoluteMass N (empiricalLaw s) rs (Wc n) (fun _ _ => 1) q r (fun _ => 1) ≤
                  2 * massConstant * D₀ * D₁ ∧
                ∀ B ∈ T, ‖empiricalResponse N s rs (Wc n) (netRows s center j) q r B -
                  response N (ν x) rs (Wc n) a q r B‖ ≤ 5 * ξ) ∧
            ∀ b : Rows (primes x), (∀ q, b q ∈ tests n q (rs q)) →
              ρ ≤ ‖offDiagonal N (ν x) rs (Wc n) a b‖ →
              ρ / 2 ≤ allResidueMean N (ν x) rs (Wc n) a (tests n)

/-- The entropy hypothesis of the sampling theorem is available for the
controlled test families, including fixed products, at the required mesh. -/
def controlledNetsStatement.{u} : Prop :=
  ∀ {ι : Type u} (l : Filter ι) (t h P : ι → ℝ) (k factors J : ℕ) (A C E : ℝ),
    QuantSpec.GrowthRegime l t h P → 0 < A → 0 < C → 0 < E →
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ x in l, ∀ (L : ℕ) (D₀ D₁ : ℝ)
      (S : Set IntegerSequence),
      (L : ℝ) ≤ P x ^ J → CutoffBounds D₀ D₁ (Real.exp (t x ^ E)) →
      ControlledFamilyAt k factors (t x) C S →
      let ξ := Real.exp (-(t x ^ A)) / 1000
      ∃ (K : ℕ) (center : Fin K → IntegerSequence),
        NetSpec.IsInternalNet S (-1) L (mesh D₀ D₁ ξ) center ∧
        Real.log (K : ℝ) ≤ Real.exp (t x ^ F)

end
end LocalUniformity.SampleSpec
