import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.PowerData

open Filter
open scoped Topology

namespace ShiftLimits.SelectPowerSpec

open PowerDataSpec

/-- Selection starts on the original cutoff sequence, including when no power is admissible. -/
def selection : Prop :=
  ∀ (f : Phase) (N : ℕ → ℕ+),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∃ d : PowerData f N, Tendsto (fun j => (selectedCutoffs d j : ℕ)) atTop atTop

/-- The simultaneous prime limits determine the completely multiplicative phase. -/
def persistentUniqueness : Prop :=
  ∀ {f : Phase} {N : ℕ → ℕ+} (d : PositivePowerData f N),
    ∃! w : Phase, ∀ p : ℕ, p.Prime →
      Tendsto (fun j =>
        ((f ^ (d.power : ℕ)) *
          (Phase.characterStar d.approximation.character *
            Phase.twist (d.approximation.frequency j)).conj) p) atTop (𝓝 (w p))

/-- A further extraction still realizes the least power of the original sequence. -/
def refinement : Prop :=
  ∀ {f : Phase} {N : ℕ → ℕ+} (d : PositivePowerData f N)
    (σ : ℕ → ℕ), StrictMono σ →
    ∃ e : PositivePowerData f N,
      e.power = d.power ∧ e.persistent = d.persistent ∧
      e.approximation.character = d.approximation.character ∧
      e.approximation.bound = d.approximation.bound ∧
      e.approximation.frequency = d.approximation.frequency ∘ σ ∧
      e.approximation.subsequence = d.approximation.subsequence ∘ σ

/-- The extracted cutoffs can themselves serve as the original sequence.
In the zero-power case this gives no admissible positive power on those cutoffs. -/
def rebasing : Prop :=
  ∀ {f : Phase} {N : ℕ → ℕ+} (d : PowerData f N) (σ : ℕ → ℕ), StrictMono σ →
    ∃ e : PowerData f (selectedCutoffs d ∘ σ),
      selectedPower e = selectedPower d ∧
      selectedCutoffs e = selectedCutoffs d ∘ σ ∧
      powerNoiseLaw e = powerNoiseLaw d ∘ σ

/-- Uniformly bounded conductors allow one fixed primitive character after extraction. -/
def fixedCharacter : Prop :=
  ∀ (χ : ℕ → LocalUniformity.ModelCharacter) (C : ℝ),
    (∀ j, ((χ j).character.conductor : ℝ) ≤ C) →
    ∃ (ψ : LocalUniformity.ModelCharacter) (σ : ℕ → ℕ), StrictMono σ ∧
      ∀ j, χ (σ j) = ψ

end ShiftLimits.SelectPowerSpec
