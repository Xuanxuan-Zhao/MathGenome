import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.OrbitBound
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SquareRemoval

open scoped BigOperators

namespace LocalUniformity.OrderSpec

noncomputable section

/-- The unweighted Liouville correlation of a subset of the shifts 1 through J. -/
def correlation {J : ℕ} (s : Finset (Fin J)) (X ω : ℝ) : ℂ :=
  logAverage X ω (fun n => ∏ j ∈ s, liouville (n + (j.val + 1)))

/-- The choice of cutoff precedes the use of the period of the new weight. -/
def cutoffWeight (p : Option ℝ) (w : ArithmeticSequence) : ArithmeticSequence :=
  fun n => w n * (p.elim 1 fun P => SquareRemovalSpec.cutoff P n)

/-- The covering contribution at length J, with times 0 through J. -/
def coverError {Y : Type*} [MetricSpace Y] (T : Y → Y)
    (q : ℕ) (δ : ℝ) (J : ℕ) : ℝ :=
  2 * Real.sqrt
    (2 * Real.log (4 * (q : ℝ) * ((orbitBallCoverNumber T δ (J + 1)).toNat : ℝ)) / J)

/-- Finite dependence of the log-Sarnak estimate. A and B normalize F and w.
The cutoff error, continuity tolerance, covering contribution, endpoint error and
finite correlation discrepancy each use at most one eighth of the normalized budget. -/
def parameterOrderStatement : Prop :=
  ∀ {Y : Type*} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    (T : Y → Y), Continuous T → HasZeroOrbitBallEntropy T →
    ∀ (F : Y → ℂ), Continuous F → ∀ w : ArithmeticSequence, BoundedPeriodic w →
    ∀ f : ArithmeticSequence, (f = liouville ∨ f = moebius) →
    ∀ ε : ℝ, 0 < ε →
    ∃ A B : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ (∀ y, ‖F y‖ ≤ A) ∧
      (∀ n, 0 < n → ‖w n‖ ≤ B) ∧
    let E := ε / (A * B)
    ∃ p : Option ℝ, ((f = liouville ∧ p = none) ∨
        (f = moebius ∧ ∃ P, p = some P ∧ 2 ≤ P)) ∧
      (∀ X ω, LogAdmissible X ω →
        ‖logAverage X ω (fun n => (‖f n -
          cutoffWeight p (fun _ => 1) n * liouville n‖ : ℂ))‖ ≤ E / 8) ∧
    ∃ q : ℕ, 0 < q ∧ (∀ n, 0 < n → cutoffWeight p w (n + q) = cutoffWeight p w n) ∧
    ∃ η δ : ℝ, 0 < η ∧ η ≤ E / 8 ∧ 0 < δ ∧
      (∀ y z, dist y z < δ → ‖F y / (A : ℂ) - F z / (A : ℂ)‖ ≤ η) ∧
    ∃ J : ℕ, 0 < J ∧ coverError T q δ J ≤ E / 8 ∧
    ∃ K τ : ℝ, 0 < K ∧ 0 < τ ∧ (2 : ℝ) ^ J * τ = E / 8 ∧
      (∀ X ω, LogAdmissible X ω → K / Real.log ω ≤ E / 8 →
        (∀ s : Finset (Fin J), s.Nonempty → ‖correlation s X ω‖ ≤ τ) →
        (⨆ y : Y, ‖logAverage X ω (fun n => w n * f n * F ((T^[n]) y))‖) < ε) ∧
      ∃ Ω : ℝ, ∀ X ω, LogAdmissible X ω → Ω ≤ ω →
        K / Real.log ω ≤ E / 8 ∧
          ∀ s : Finset (Fin J), s.Nonempty → ‖correlation s X ω‖ ≤ τ

end
end LocalUniformity.OrderSpec
