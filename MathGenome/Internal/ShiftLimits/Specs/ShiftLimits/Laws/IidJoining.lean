import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Entropy

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.IidJoiningSpec

open ProcessSpec EntropySpec

def blockInformationBoundsStatement : Prop :=
  ∀ {E F A B : Type*} [MeasurableSpace E] [MeasurableSpace F]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    (μ : ProcessLaw (E × F)) (ν : ProbabilityMeasure E) (ρ : ProcessLaw F),
    IsStationaryJoining₂ μ (iid ν) ρ →
    ∀ (Q : E → A) (R : F → B), Measurable Q → Measurable R →
      ∀ (q ℓ : ℕ), 0 < q → 0 < ℓ →
        let X := fun (n : ℕ) (x : Path (E × F)) (i : Fin n) => Q (x (i : ℕ)).1
        let Y := fun (n : ℕ) (x : Path (E × F)) (i : Fin n) => R (x (i : ℕ)).2
        let m := (μ : Measure (Path (E × F)))
        (q : ℝ) * mutualInformationBits m (X ℓ) (Y ℓ) ≤
          mutualInformationBits m (X (q * ℓ)) (Y (q * ℓ)) ∧
        mutualInformationBits m (X (q * ℓ)) (Y (q * ℓ)) ≤ letterEntropyBits m (Y (q * ℓ))

def zeroEntropyBlockGrowthStatement : Prop :=
  ∀ {F B : Type*} [MeasurableSpace F]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    (ρ : ProcessLaw F), Stationary ρ → processEntropy ρ = 0 →
    ∀ (R : F → B), Measurable R → ∀ (ℓ : ℕ), 0 < ℓ →
      Tendsto (fun q : ℕ => letterEntropyBits (ρ : Measure (Path F))
        (fun (x : Path F) (i : Fin (q * ℓ)) => R (x (i : ℕ))) / (q : ℝ)) atTop (𝓝 0)

def iidZeroEntropyJoiningStatement : Prop :=
  ∀ {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : ProcessLaw (E × F)) (ν : ProbabilityMeasure E) (ρ : ProcessLaw F),
    IsStationaryJoining₂ μ (iid ν) ρ → processEntropy ρ = 0 →
    (μ : Measure (Path (E × F))).map (fun x => ((fun i => (x i).1), (fun i => (x i).2))) =
      ((iid ν : ProcessLaw E) : Measure (Path E)).prod (ρ : Measure (Path F))

end ShiftLimits.IidJoiningSpec
