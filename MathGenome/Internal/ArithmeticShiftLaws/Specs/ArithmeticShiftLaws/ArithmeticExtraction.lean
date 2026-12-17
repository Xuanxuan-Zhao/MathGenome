import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PhaseCorrections
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Extract

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.ArithmeticExtractionSpec

open CoreSpec ShiftLawSpec PhaseCorrectionsSpec ResidueSpecs
open ComplexShiftLimits.PowerCorrectionSpec

set_option synthInstance.maxSize 256
open ShiftLimits.ProcessSpec (shiftedRow)

noncomputable section

/-- Bounded coordinate tests obtained from the radial map onto the open unit disk. -/
def coordinateTest {r : ℕ} (i : Fin r) (x : Fin r → ℂ) : ℂ :=
  x i / ((1 + ‖x i‖ : ℝ) : ℂ)

abbrev PhaseIndex {r : ℕ} (M : Fin r × ℕ → ℕ) := Σ a, Fin (M a)

abbrev Observation (r : ℕ) := ℝ × Path (Fin r → ℂ)

abbrev Joining {r : ℕ} (M : Fin r × ℕ → ℕ) :=
  ((Observation r × profiniteIntValue) × PhaseReadings (PhaseIndex M)) × (PhaseIndex M → ℂ)

/-- All readings use the same sampled centre. -/
def observation {r : ℕ} (d : Fin r → ℂ) (X : ℕ → Fin r → ℂ) (N : ℕ+) (n : ℕ) :
    Observation r :=
  ((n : ℝ) / (N : ℕ), shiftedRow (signedExtension d X) n)

def localApproximant {r : ℕ} {M : Fin r × ℕ → ℕ} (a : Fin r × ℕ)
    (V : PhaseIndex M → Nat.Primes → ℕ → Circle) (C : PhaseIndex M → ℂ)
    (z : profiniteIntValue × (PhaseIndex M → Circle)) : ℂ :=
  ∑ b : Fin (M a), C ⟨a, b⟩ * ((z.2 ⟨a, b⟩ : ℂ) *
    residueCorrection (limitingCorrection (V ⟨a, b⟩)) z.1)

/-- A further joint limit retaining the prescribed marks and the phases for every
coordinate and precision. The same reconstruction works at all integer shifts. -/
def HasExtraction {r : ℕ} (d : Fin r → ℂ) (X : ℕ → ℕ → Fin r → ℂ)
    (N : ℕ → ℕ+) (ν : MarkedLaw (Fin r → ℂ)) : Prop :=
  ∃ (M : Fin r × ℕ → ℕ) (v : ℕ → PhaseIndex M → Phase) (c : ℕ → PhaseIndex M → ℂ)
    (φ : ℕ → ℕ) (V : PhaseIndex M → Nat.Primes → ℕ → Circle) (C : PhaseIndex M → ℂ)
    (μ : ProbabilityMeasure (Joining M))
    (Ψ : profiniteIntValue × (PhaseIndex M → Circle) → (Fin r → ℂ)),
    StrictMono φ ∧
    (∀ j b, ‖c j b‖ ≤ (M b.1 : ℝ)) ∧
    (∀ j b, IsMultiplicative (v j b)) ∧
    (∀ j b, IsCompletelyMultiplicative (completePart (v j b))) ∧
    (∀ a, limsup (fun j => prefixAverage (N j) (fun n =>
      ‖coordinateTest a.1 (X j n) - ∑ b : Fin (M a), c j ⟨a, b⟩ * (v j ⟨a, b⟩ n : ℂ)‖))
      atTop < (1 / 2 : ℝ) ^ a.2) ∧
    (∀ b p k, Tendsto (fun j => v (φ j) b (p.val ^ k)) atTop (𝓝 (V b p k))) ∧
    (∀ b, Tendsto (fun j => c (φ j) b) atTop (𝓝 (C b))) ∧
    Tendsto (fun j => (uniformPrefix (N (φ j)) (N (φ j)).pos).map (fun n : ℕ =>
      (((observation d (X (φ j)) (N (φ j)) n, (n : profiniteIntValue)),
        phaseReadings (v (φ j)) n), c (φ j)))) atTop (𝓝 μ) ∧
    μ.map (fun x => (x.1.1.2, x.1.1.1.1, x.1.1.1.2)) = ν ∧
    (∀ᵐ x ∂(μ : Measure (Joining M)), x.2 = C) ∧
    (∀ b, Measurable (residueCorrection (limitingCorrection (V b)))) ∧
    (∀ᵐ x ∂(μ : Measure (Joining M)), ∀ b h,
      (x.1.2.2.1 b h : ℂ) = (x.1.2.1 b h : ℂ) *
        residueCorrection (limitingCorrection (V b)) (translateValue h x.1.1.2)) ∧
    (∀ a h, (∫ x, ‖coordinateTest a.1 (x.1.1.1.2 h) -
      localApproximant a V C (translateValue h x.1.1.2, fun b => x.1.2.1 b h)‖
      ∂(μ : Measure (Joining M))) ≤ (1 / 2 : ℝ) ^ a.2) ∧
    Measurable Ψ ∧
    ∀ᵐ x ∂(μ : Measure (Joining M)), ∀ h,
      x.1.1.1.2 h = Ψ (translateValue h x.1.1.2, fun b => x.1.2.1 b h)

def markedExtractionStatement : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℂ) (X : ℕ → ℕ → Fin r → ℂ) (N : ℕ → ℕ+)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (ν : MarkedLaw (Fin r → ℂ)),
    PhaseClassSpec.InPhaseApproximationClass (fun j => (N j : ℕ)) ⟨fun j => (N j).pos, hN⟩ X →
    IsMarkedShiftLimit d X N ν →
    ∃ θ : ℕ → ℕ, StrictMono θ ∧
      IsPrefixLimitAlong (N ∘ θ) (fun j => markedEmpiricalLaw d (X (θ j)) (N (θ j))) ν ∧
      HasExtraction d (X ∘ θ) (N ∘ θ) ν

def ordinaryExtractionStatement : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℂ) (X : ℕ → ℕ → Fin r → ℂ) (N : ℕ → ℕ+)
    (hN : Tendsto (fun j => (N j : ℕ)) atTop atTop)
    (ν : ProcessLaw (Fin r → ℂ)),
    PhaseClassSpec.InPhaseApproximationClass (fun j => (N j : ℕ)) ⟨fun j => (N j).pos, hN⟩ X →
    IsOrdinaryShiftLimit d X N ν →
    ∃ (ν' : MarkedLaw (Fin r → ℂ)) (θ : ℕ → ℕ), StrictMono θ ∧
      IsPrefixLimitAlong (N ∘ θ) (fun j => markedEmpiricalLaw d (X (θ j)) (N (θ j))) ν' ∧
      ν'.map (fun x => x.2.2) = ν ∧ HasExtraction d (X ∘ θ) (N ∘ θ) ν'

end
end ArithmeticShiftLaws.ArithmeticExtractionSpec
