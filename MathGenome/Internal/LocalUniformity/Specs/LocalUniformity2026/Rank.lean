import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvRankData

namespace LocalUniformity.RankSpec

open InvRankDataSpec InvSizeSpec

/-- A fixed power small enough to absorb the interval cube counting constants. -/
def derivativeThreshold (s : ℕ) (δ : ℝ) : ℝ :=
  δ ^ (2 ^ (s + 1) + (s + 2) ^ (s + 2) + 4)

/-- A large interval cube norm gives a power-dense set of positive derivatives
with a power lower bound on their interval norms. -/
def manyDerivativesStatement : Prop :=
  ∀ (s N : ℕ) (δ : ℝ) (f : IntegerSequence), 2 ≤ s → 0 < δ → δ < 1 / 2 →
    0 < N → (N : ℝ)⁻¹ ≤ derivativeThreshold s δ →
    OneBoundedOnSegment N f →
    δ ≤ CubeSpec.intervalGowers (s + 1) ⟨0, (N : ℝ)⟩ f →
    ∃ H : Finset ℕ, H ⊆ initialSegment N ∧
      derivativeThreshold s δ * (N : ℝ) ≤ (H.card : ℝ) ∧
      ∀ h ∈ H, derivativeThreshold s δ ≤
        CubeSpec.intervalGowers s ⟨0, (N : ℝ)⟩ (derivative N f h)

/-- Initialize Appendix R's rank invariant from the exact lower-order inverse
assertion, using the constant-one test for the fixed multidegree factor. -/
def initializeStatement.{u,v} : Prop :=
  ∀ s : ℕ, 2 ≤ s → InverseAtOrder.{u,v} s →
    ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      let A := inverseParameter δ
      ∀ N : ℕ, LongEnough A C N → ∀ f : IntegerSequence,
        OneBoundedOnSegment N f →
        δ ≤ CubeSpec.intervalGowers (s + 1) ⟨0, (N : ℝ)⟩ f →
        ∃ (H : Finset ℕ) (φ : ShiftTest.{u,v} (s - 1)),
          H ⊆ initialSegment N ∧ Dense A C H.card N ∧
          φ.IsControlled A C ∧ HasFourShiftProperty A C H φ ∧
          (∀ h n : ℤ, φ.eval h n = 1) ∧
          ∀ h ∈ H, ∃ B : Nilsequence.{u,v} (s - 1),
            B.IsControlled A C ∧ RankAtMost B.manifold (s - 1) ∧
            LargeMean A C (finiteAverage (initialSegment N) fun n =>
              derivative N f h n * φ.eval h n * B.eval n)

end LocalUniformity.RankSpec
