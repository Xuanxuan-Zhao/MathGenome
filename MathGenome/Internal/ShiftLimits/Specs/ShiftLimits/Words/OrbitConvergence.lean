import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Words.Coherence

open Filter MeasureTheory Set
open scoped Topology

namespace ShiftLimits.OrbitConvergenceSpec

open ProcessSpec EntropySpec ArcSpec CodeBoundSpec

noncomputable section

/-- At each site the joint alphabet records the circle coordinate and all finite-range phases. -/
abbrev OrbitAlphabet (s : ℕ → Set Circle) := Circle × (∀ j, s j)

/-- Convergence of a nonnegative error to zero in probability, including for a double sequence. -/
def ErrorVanishesInProbability {Ω ι : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (l : Filter ι) (err : ι → Ω → ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun j => (P : Measure Ω).real {x | ε ≤ err j x}) l (𝓝 0)

def orbitResidualLaw {s : ℕ → Set Circle} (Γ : ProcessLaw (OrbitAlphabet s)) (j : ℕ) :
    ProbabilityMeasure Circle :=
  Γ.map (fun x => (x 0).1 * (↑((x 0).2 j) : Circle)⁻¹)

def orbitConditionalLaw {s : ℕ → Set Circle} (Γ : ProcessLaw (OrbitAlphabet s))
    (j : ℕ) (i : ℤ) (x : Path (OrbitAlphabet s)) : ProbabilityMeasure Circle :=
  labelConditionalLaw Γ (fun y => (y i).1)
    (measurable_fst.comp (measurable_pi_apply i)) (fun y => (y i).2 j) ((x i).2 j)

abbrev errorVanishesInProbabilityType := type_of% @ErrorVanishesInProbability
abbrev orbitResidualLawType := type_of% @orbitResidualLaw
abbrev orbitConditionalLawType := type_of% @orbitConditionalLaw

/-- The orbit limit and the single-phase conditional limits live on the original joint path
space. The map adjoining the limit records the original paths as well. -/
def orbitConvergenceStatement : Prop :=
  ∀ {s : ℕ → Set Circle} [∀ j, Fintype (s j)] (α : ℝ), IsArcLength α →
    ∀ (Γ : ProcessLaw (OrbitAlphabet s)), Stationary Γ →
    ∀ (ν : ProbabilityMeasure Circle),
    Tendsto (fun j => entropyRate (Γ.map (fun x i => (x i).2 j))) atTop (𝓝 0) →
    WeakConverges atTop (orbitResidualLaw Γ) ν →
    Tendsto (fun j => arcEntropy α (orbitResidualLaw Γ j)) atTop
      (𝓝 (arcEntropyRate α (firstProcessMarginal Γ))) →
    let R := fun (j : ℕ) (i : ℤ) (x : Path (OrbitAlphabet s)) =>
      rotateLaw (↑((x i).2 j) : Circle) ν
    (∀ i, ErrorVanishesInProbability Γ (atTop ×ˢ atTop)
      (fun jk : ℕ × ℕ => fun x => arcDistance α (R jk.1 i x) (R jk.2 i x))) ∧
    ∃ K : Path (OrbitAlphabet s) → Path (ProbabilityMeasure Circle),
      Measurable K ∧
      (∀ x i, K x i ∈ range (fun v : Circle => rotateLaw v ν)) ∧
      Stationary (Γ.map (fun x i => (x i, K x i))) ∧
      (∀ i, ErrorVanishesInProbability Γ atTop
        (fun j x => arcDistance α (R j i x) (K x i))) ∧
      (∀ i, ErrorVanishesInProbability Γ atTop
        (fun j x => arcDistance α (orbitConditionalLaw Γ j i x) (K x i)))

end

end ShiftLimits.OrbitConvergenceSpec
