import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AtomicEntropy
import Mathlib.Probability.Kernel.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.GroupTheory.Index

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ComplexShiftLimits.FiniteFibreEntropy.Specs

noncomputable section

/-- The unconditional lifted law, obtained by first sampling the base and then the fibre. -/
def lift {B X : Type*} [MeasurableSpace B] [MeasurableSpace X]
    (ν : ProbabilityMeasure B) (κ : Kernel B X) [IsMarkovKernel κ] :
    ProbabilityMeasure X :=
  ⟨(ν : Measure B).bind κ, isProbabilityMeasure_bind κ.aemeasurable
    (.of_forall fun _ ↦ inferInstance)⟩

set_option linter.checkUnivs false in
abbrev LiftType := type_of% @lift

/-- For a kernel concentrated on the actual fibres, a singleton can only come
from its projected point. This formula also holds at base points of mass zero. -/
def SingletonMass : Prop :=
  ∀ {B X : Type*} [MeasurableSpace B] [StandardBorelSpace B]
    [MeasurableSpace X] [StandardBorelSpace X]
    (ν : ProbabilityMeasure B) (κ : Kernel B X) [IsMarkovKernel κ]
    (p : X → B), Measurable p →
    (∀ᵐ b ∂(ν : Measure B), κ b (p ⁻¹' {b}) = 1) →
    ∀ x : X, (lift ν κ : Measure X) {x} = (ν : Measure B) {p x} * κ (p x) {x}

def FiniteUniform : Prop :=
  ∀ {B X : Type*} [MeasurableSpace B] [StandardBorelSpace B]
    [MeasurableSpace X] [StandardBorelSpace X]
    (ν : ProbabilityMeasure B) (κ : Kernel B X) [IsMarkovKernel κ]
    (p : X → B), Measurable p → ∀ n : ℕ, 0 < n →
    (∀ᵐ b ∂(ν : Measure B),
      κ b (p ⁻¹' {b}) = 1 ∧
      Nat.card {x : X // p x = b} = n ∧
      ∀ x y : X, p x = b → p y = b → κ b {x} = κ b {y}) →
    EntropySpec.atomicEntropy (lift ν κ) =
      EntropySpec.atomicEntropy ν + ENNReal.ofReal (Real.logb 2 n)

def Nonatomic : Prop :=
  ∀ {B X : Type*} [MeasurableSpace B] [StandardBorelSpace B]
    [MeasurableSpace X] [StandardBorelSpace X]
    (ν : ProbabilityMeasure B) (κ : Kernel B X) [IsMarkovKernel κ],
    (∀ᵐ b ∂(ν : Measure B), ∀ x : X, κ b {x} = 0) →
    EntropySpec.atomicEntropy (lift ν κ) = ⊤

/-- The uniform conditional laws on the roots of positive order, including a
base with any diffuse mass. -/
def UniformRoots : Prop :=
  ∀ (ν : ProbabilityMeasure Circle) (κ : Kernel Circle Circle) [IsMarkovKernel κ]
    (r : ℕ), 0 < r →
    (∀ᵐ w ∂(ν : Measure Circle),
      κ w ((fun z : Circle ↦ z ^ r) ⁻¹' {w}) = 1 ∧
      ∀ x y : Circle, x ^ r = w → y ^ r = w → κ w {x} = κ w {y}) →
    (∀ z : Circle, (lift ν κ : Measure Circle) {z} =
      (ν : Measure Circle) {z ^ r} / (r : ℝ≥0∞)) ∧
    EntropySpec.atomicEntropy (lift ν κ) =
      EntropySpec.atomicEntropy ν + ENNReal.ofReal (Real.logb 2 r)

/-- Coset Haar lifts, as used for the character projection of a lattice.
At full rank the kernel cardinality is the lattice index; at deficient
rank the kernel is infinite. The assertion uses the actual kernel size. -/
def HaarCosets : Prop :=
  ∀ {B X : Type*} [MeasurableSpace B] [StandardBorelSpace B] [Group B]
    [MeasurableSpace X] [StandardBorelSpace X] [Group X] [MeasurableMul X]
    (p : X →* B), Measurable p → ∀ (ν : ProbabilityMeasure B)
    (κ : Kernel B X) [IsMarkovKernel κ] (η : ProbabilityMeasure p.ker)
    [Measure.IsMulLeftInvariant (η : Measure p.ker)],
    (∀ᵐ b ∂(ν : Measure B), ∃ a : X, p a = b ∧
      κ b = (η : Measure p.ker).map (fun t : p.ker ↦ a * (t : X))) →
    (0 < Nat.card p.ker → (∀ x : X, (lift ν κ : Measure X) {x} =
        (ν : Measure B) {p x} / (Nat.card p.ker : ℝ≥0∞)) ∧
      EntropySpec.atomicEntropy (lift ν κ) =
        EntropySpec.atomicEntropy ν + ENNReal.ofReal (Real.logb 2 (Nat.card p.ker)))
    ∧ (Nat.card p.ker = 0 → EntropySpec.atomicEntropy (lift ν κ) = ⊤)

/-- Rewrite the finite Haar-fibre formula for a full-rank character projection
using the lattice index supplied by the kernel-cardinality computation. -/
def FiniteIndexLattice : Prop :=
  ∀ {s : ℕ} (v : Fin s → (Fin s → ℤ))
    (p : (Fin s → Circle) →* (Fin s → Circle)),
    (∀ z i, p z i = ∏ j, z j ^ v i j) →
    ∀ (ν : ProbabilityMeasure (Fin s → Circle))
    (κ : Kernel (Fin s → Circle) (Fin s → Circle)) [IsMarkovKernel κ]
    (η : ProbabilityMeasure p.ker) [Measure.IsMulLeftInvariant (η : Measure p.ker)],
    (∀ᵐ b ∂(ν : Measure (Fin s → Circle)), ∃ a, p a = b ∧
      κ b = (η : Measure p.ker).map (fun t : p.ker ↦ a * (t : Fin s → Circle))) →
    let index := (Submodule.span ℤ (Set.range v)).toAddSubgroup.index
    0 < index → Nat.card p.ker = index →
    (∀ z, (lift ν κ : Measure (Fin s → Circle)) {z} =
      (ν : Measure (Fin s → Circle)) {p z} / (index : ℝ≥0∞)) ∧
    EntropySpec.atomicEntropy (lift ν κ) =
      EntropySpec.atomicEntropy ν + ENNReal.ofReal (Real.logb 2 index)

/-- An injective Borel observation preserves entropy, including after
projection to the live coordinates of a lifted law. -/
def InjectiveObservation : Prop :=
  ∀ {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : ProbabilityMeasure X) (f : X → Y), Measurable f → Function.Injective f →
    EntropySpec.atomicEntropy (μ.map f) = EntropySpec.atomicEntropy μ

end
end ComplexShiftLimits.FiniteFibreEntropy.Specs
