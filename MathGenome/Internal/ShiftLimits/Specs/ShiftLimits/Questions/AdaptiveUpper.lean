import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Questions.QuotientWord

open MeasureTheory
open scoped ENNReal

namespace ShiftLimits.AdaptiveUpperSpec

open GrowingTestsSpec QuotientWordSpec

noncomputable section

variable {G : Type*} [CommGroup G] {B : Type*} {J : B → Type*}
  [∀ s, CommGroup (J s)] {m : ℕ}

/-- The label tags the observation so the image alphabets can vary with the label. -/
def adaptiveObservation (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G)
    (S : ℕ → B) (φ : ∀ s, (Fin m → G) →* J s) (n : ℕ) : Sigma J :=
  ⟨S n, φ (S n) (residueWord q P m n)⟩

def adaptiveEntropy [Finite B] [∀ s, Finite (J s)] (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G)
    (N : ℕ+) (S : ℕ → B) (φ : ∀ s, (Fin m → G) →* J s) : ℝ :=
  letI : MeasurableSpace B := ⊤
  letI : MeasurableSingletonClass B := ⟨fun _ => trivial⟩
  EntropySpec.conditionalEntropyGivenBits (ProcessSpec.uniformPrefix N : Measure ℕ)
    (adaptiveObservation q P S φ) S

/-- The expected smaller of the sample-size bound and the image-size bound. -/
def adaptiveCapacity [Fintype B] [∀ s, Finite (J s)] (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G)
    (N : ℕ+) (S : ℕ → B) (φ : ∀ s, (Fin m → G) →* J s) : ℝ :=
  ∑ s, ((ProcessSpec.uniformPrefix N : Measure ℕ) (S ⁻¹' {s})).toReal *
    min (logSampleSize N)
      (Real.logb 2 (Nat.card ((Subgroup.pi Set.univ (fun _ : Fin m =>
        multiplicativityDefect q P)).map (φ s)) : ℝ))

/-- The upper half of the adaptive-observation formula, with uniform error.
The bound holds for all deterministic labels, in particular for sequences
whose label entropy is little-o of the log sample size. For a label with an
arbitrary ambient alphabet, use its range on `1, …, N` as `B` and extend its
value off the interval using the label at `1`. This preserves each sampled
label fibre and its corresponding target group and homomorphism. -/
def adaptiveUpperStatement : Prop :=
  ∀ {G : Type*} [CommGroup G] [Finite G] (q : ℕ+) (P : (ZMod (q : ℕ))ˣ → G)
    (D : ℝ), 1 ≤ D → ∀ ε : ℝ, 0 < ε →
    ∃ N₀ : ℕ, ∀ (N : ℕ+), N₀ ≤ (N : ℕ) → ∀ m : ℕ,
      1 ≤ m → (m : ℝ) ≤ (logSampleSize N) ^ D →
      ∀ {B : Type*} [Fintype B] {J : B → Type*}
        [∀ s, CommGroup (J s)] [∀ s, Finite (J s)]
        (S : ℕ → B) (φ : ∀ s, (Fin m → G) →* J s),
        adaptiveEntropy q P N S φ ≤ adaptiveCapacity q P N S φ + ε * logSampleSize N

end

end ShiftLimits.AdaptiveUpperSpec
