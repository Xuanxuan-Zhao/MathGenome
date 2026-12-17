import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RecoveryBridge
import Mathlib.Probability.ConditionalProbability

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open ShiftLimits.ProcessSpec ComplexShiftLimits.EntropySpec
open ShiftLimits.EntropySpec (letterEntropyBits pathCoding)

namespace ArithmeticShiftLaws.BlockConditionSpecs

noncomputable section

/-- Consecutive, disjoint blocks, with block zero starting at site zero. -/
def group {E : Type*} (q : ℕ+) (x : Path E) : Path (Fin (q : ℕ) → E) :=
  fun j r => x ((q : ℕ) * j + (r : ℕ))

/-- Read an integer site from a blocked path, including at negative sites. -/
def ungroup {E : Type*} (q : ℕ+) (x : Path (Fin (q : ℕ) → E)) : Path E :=
  fun i => x (i / (q : ℕ))
    ⟨(i % (q : ℕ)).toNat, by
      have hq : (0 : ℤ) < (q : ℕ) := by exact_mod_cast q.pos
      have h := Int.emod_lt_of_pos i hq
      omega⟩

def advance {E : Type*} (q : ℕ+) (x : Path E) : Path E :=
  fun j => x (j + (q : ℕ))

def conditioned {Ω : Type*} [MeasurableSpace Ω] (μ : ProbabilityMeasure Ω) (s : Set Ω)
    (hs : (μ : Measure Ω) s ≠ 0) : ProbabilityMeasure Ω :=
  ⟨cond (μ : Measure Ω) s, cond_isProbabilityMeasure hs⟩

def background {A E : Type*} (x : Path (A × E)) : Path A := fun i => (x i).1

def blockBackground {A E : Type*} {q : ℕ+}
    (x : Path (Fin (q : ℕ) → A × E)) : Path (Fin (q : ℕ) → A) :=
  fun j r => (x j r).1

/-- A finite test on the entire blocked path is allowed. Its successive outputs
are sampled at block times, and the estimate holds for each word length. -/
def QuantizedEntropyBound : Prop :=
  ∀ {A D : Type*} [MeasurableSpace A] [MeasurableSpace D]
    [MeasurableSingletonClass D] [Finite D]
    (μ : ProcessLaw A) (q : ℕ+) (s : Set (Path A)), MeasurableSet s →
    ∀ (_hm : (μ : Measure (Path A)) s = ((q : ℕ) : ℝ≥0∞)⁻¹),
    ∀ (P : Path (Fin (q : ℕ) → A) → D), Measurable P → ∀ n : ℕ,
      let f := word n ∘ pathCoding P ∘ group q
      letterEntropyBits (cond (μ : Measure (Path A)) s) f ≤
        (q : ℕ) * letterEntropyBits (μ : Measure (Path A)) f

/-- Conditioning and blocking preserve zero entropy, even for codes given by
finite measurable tests on the entire grouped path. -/
def ZeroBlockEntropy : Prop :=
  ∀ {A : Type*} [MeasurableSpace A]
    (μ : ProcessLaw A) (q : ℕ+) (s : Set (Path A)), MeasurableSet s →
    ∀ (hm : (μ : Measure (Path A)) s = ((q : ℕ) : ℝ≥0∞)⁻¹),
    Stationary μ → (advance q ⁻¹' s) =ᵐ[(μ : Measure (Path A))] s →
    processEntropy μ = 0 →
    let ν := (conditioned μ s (by simp [hm])).map (group q)
    Stationary ν ∧ ShiftLimits.EntropySpec.shiftEntropy ν = 0 ∧ processEntropy ν = 0

/-- On the conditioned, grouped joint law, the product identities still hold
for every finite collection of distinct original sites. Integer indexing of
those sites is equivalent to indexing by a block number and an offset. -/
def ConditionalProducts : Prop :=
  ∀ {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E))
    (q : ℕ+) (s : Set (Path A)), MeasurableSet s →
    ∀ (hm : (μ : Measure (Path (A × E))) (background ⁻¹' s) = ((q : ℕ) : ℝ≥0∞)⁻¹),
    (advance q ⁻¹' (background ⁻¹' s)) =ᵐ[(μ : Measure (Path (A × E)))] (background ⁻¹' s) →
    ConditionalLawSpec.isConditionalProductJoiningValue μ K →
    let ν := (conditioned μ (background ⁻¹' s) (by simp [hm])).map (group q)
    Stationary ν ∧ processEntropy (ν.map (blockBackground (q := q))) = 0 ∧
      ∀ J : Finset ℤ,
        IsConditionalLaw (ν : Measure _) (observedField (ν : Measure _) blockBackground univ)
          (fun x (i : J) => (ungroup q x i).2) (finiteKernelProduct (K ∘ ungroup q) J)

/-- The event can be given in the completed background field on the joint law. -/
def CompletedConditionalProducts : Prop :=
  ∀ {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    [StandardBorelSpace A] [StandardBorelSpace E]
    (μ : ProcessLaw (A × E)) (K : Path (A × E) → Path (ProbabilityMeasure E))
    (q : ℕ+) (s : Set (Path (A × E))),
    MeasurableSet[observedField (μ : Measure _) background univ] s →
    ∀ (hm : (μ : Measure (Path (A × E))) s = ((q : ℕ) : ℝ≥0∞)⁻¹),
    (advance q ⁻¹' s) =ᵐ[(μ : Measure (Path (A × E)))] s →
    ConditionalLawSpec.isConditionalProductJoiningValue μ K →
    let ν := (conditioned μ s (by simp [hm])).map (group q)
    Stationary ν ∧ processEntropy (ν.map (blockBackground (q := q))) = 0 ∧
      ∀ J : Finset ℤ,
        IsConditionalLaw (ν : Measure _) (observedField (ν : Measure _) blockBackground univ)
          (fun x (i : J) => (ungroup q x i).2) (finiteKernelProduct (K ∘ ungroup q) J)

end
end ArithmeticShiftLaws.BlockConditionSpecs
