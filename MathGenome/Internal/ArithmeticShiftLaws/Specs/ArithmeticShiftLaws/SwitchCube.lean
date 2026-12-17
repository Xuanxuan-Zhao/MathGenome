import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.SwitchLaw

open scoped ENNReal BigOperators

namespace ArithmeticShiftLaws.SwitchCubeSpec

open SwitchLawSpec BinExperimentSpec

/-- The vertex indexed by the choices of first or second draw in each colour. -/
def cubeVertex {k : ℕ} (x : SwitchSample k) (m' : Fin k → ℕ) (e : Fin k → Bool) : ℕ :=
  x.1 * ∏ i, if e i then m' i else x.2.2 i

abbrev cubeVertexType := type_of% @cubeVertex

/-- A dense event contains every vertex with probability at least the
(2^k)-th power of the lower bound for a single draw. -/
noncomputable def switchCubeStatement : Prop := by
  classical
  exact ∀ {k : ℕ} (N : ℕ) (α β ε : ℝ) (P : Finset ℕ) (Q : Fin k → Finset ℕ)
    (w : ℝ → ℝ), 0 < N → 0 < ε → α < β →
    (∀ p ∈ P, (p : ℝ) ≤ (N : ℝ) ^ α) → IsPrimeSplit P Q → IsBinWindow w →
    (((Finset.Icc 1 N).filter fun n => ¬ HasLargePrime ((N : ℝ) ^ β) n).card : ℝ)
      ≤ ε * N / 2 →
    ∀ E : Finset ℕ, E ⊆ Finset.Icc 1 N → ε * N ≤ (E.card : ℝ) →
      let T := ∑' x, switchMass N β P Q w x
      ∃ (law : PMF (SwitchSample k)) (doubled : PMF (SwitchSample k × (Fin k → ℕ))),
        (∀ x, law x = switchMass N β P Q w x / T) ∧
        (∀ x m', doubled (x, m') = switchDoubleMass N β P Q w x m' / T) ∧
        (∀ x, (∑' m', doubled (x, m')) = law x) ∧
        (ENNReal.ofReal (Real.exp (-4 * (k : ℝ)) * ε / 2)) ^ (2 ^ k) ≤
          ∑' y : SwitchSample k × (Fin k → ℕ),
            if ∀ e : Fin k → Bool, cubeVertex y.1 y.2 e ∈ E then doubled y else 0

end ArithmeticShiftLaws.SwitchCubeSpec
