import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrDefWitness

open Filter
open scoped Topology

namespace YeChenII.HiWitnessScaleSpec

open DiskSpec (S)
open RatdefsSpec (Rat)
open LimitSpec (FreeUltrafilter freeFilter)
open TrDefWitnessSpec

/-- Restrict the same inverse branch to the disk in the new scale. -/
def WeakWitnessRescale : Prop :=
  ∀ {d : ℕ} {f : Rat d} {xStar p : S} {u v B : ℝ} {L : ℕ} {I : S → S},
    WeakWitness f xStar p u B L I → 0 < v →
    WeakWitness f xStar p v (B * max (u / v) (v / u)) L I

/-- Rescaling the target disk keeps the original physical clearance units. -/
def StrongWitnessRescale : Prop :=
  ∀ {d : ℕ} {f : Rat d} {xStar p : S} {u v B : ℝ} {units : S → ℝ}
    {L : ℕ} {I : S → S},
    StrongWitness f xStar p u units B L I → 0 < v →
    StrongWitness f xStar p v units (B * max (u / v) (v / u)) L I

def WeakWitnessMono : Prop :=
  ∀ {d : ℕ} {f : Rat d} {xStar p : S} {s B B' : ℝ} {L : ℕ} {I : S → S},
    WeakWitness f xStar p s B L I → B ≤ B' → WeakWitness f xStar p s B' L I

def StrongWitnessMono : Prop :=
  ∀ {d : ℕ} {f : Rat d} {xStar p : S} {s B B' : ℝ} {units : S → ℝ}
    {L : ℕ} {I : S → S},
    StrongWitness f xStar p s units B L I → B ≤ B' →
    StrongWitness f xStar p s units B' L I

def WeakWitnessSequenceIffBounded : Prop :=
  ∀ {d : ℕ} (U : FreeUltrafilter) (f : Rat d) (xStar p : S) (s : ℕ → ℝ),
    WeakWitnessSequence U f xStar p s ↔
      Tendsto s (freeFilter U) (𝓝 0) ∧
      ∃ C : ℕ, ∀ᶠ n in freeFilter U, leastWeakWitnessConstant f xStar p (s n) ≤ C

def StrongWitnessSequenceIffBounded : Prop :=
  ∀ {d : ℕ} (U : FreeUltrafilter) (f : Rat d) (xStar p : S) (s : ℕ → ℝ)
    (units : ℕ → S → ℝ),
    StrongWitnessSequence U f xStar p s units ↔
      Tendsto s (freeFilter U) (𝓝 0) ∧
      ∃ C : ℕ, ∀ᶠ n in freeFilter U, leastStrongWitnessConstant f xStar p (s n) (units n) ≤ C

/-- Each sequence of choices may initially have its own eventual constant.
The conclusion gives a single constant for every choice on a large set. -/
def WeakWitnessUniformOfChoices : Prop :=
  ∀ {d : ℕ} (U : FreeUltrafilter) (f : Rat d) (xStar p : S)
    (choices : ℕ → Finset ℕ) (s : ℕ → ℕ → ℝ),
    (∀ n, (choices n).Nonempty) →
    (∀ a : ℕ → ℕ, (∀ n, a n ∈ choices n) →
      ∃ B : ℝ, 8 ≤ B ∧ ∀ᶠ n in freeFilter U, ∃ (L : ℕ) (I : S → S),
        WeakWitness f xStar p (s n (a n)) B L I) →
    ∃ B : ℝ, 8 ≤ B ∧ ∀ᶠ n in freeFilter U, ∀ a ∈ choices n, ∃ (L : ℕ) (I : S → S),
      WeakWitness f xStar p (s n a) B L I

/-- Both the target scale and the clearance units can depend on the choice. -/
def StrongWitnessUniformOfChoices : Prop :=
  ∀ {d : ℕ} (U : FreeUltrafilter) (f : Rat d) (xStar p : S)
    (choices : ℕ → Finset ℕ) (s : ℕ → ℕ → ℝ) (units : ℕ → ℕ → S → ℝ),
    (∀ n, (choices n).Nonempty) →
    (∀ a : ℕ → ℕ, (∀ n, a n ∈ choices n) →
      ∃ B : ℝ, 8 ≤ B ∧ ∀ᶠ n in freeFilter U, ∃ (L : ℕ) (I : S → S),
        StrongWitness f xStar p (s n (a n)) (units n (a n)) B L I) →
    ∃ B : ℝ, 8 ≤ B ∧ ∀ᶠ n in freeFilter U, ∀ a ∈ choices n, ∃ (L : ℕ) (I : S → S),
      StrongWitness f xStar p (s n a) (units n a) B L I

end YeChenII.HiWitnessScaleSpec
