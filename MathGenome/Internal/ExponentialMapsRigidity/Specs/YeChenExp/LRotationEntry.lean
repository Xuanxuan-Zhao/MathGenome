import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LComponentData
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRotationDensity

open Filter Set Metric
open scoped Topology

namespace Specs.YeChenExp.LRotationEntry

open Limits LReturns Scales LAut

/-- A common elliptic chart for the automorphisms of the return group. -/
def RotationChart (c : ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ) (A : Set ℂ)
    (P Q : ℂ → ℂ) : Prop :=
  D12Complex.BiholomorphicPair Base.unitDisk A P Q ∧
    ∀ H : returnGroup c U r A, ∃ u : ℂ, ‖u‖ = 1 ∧
      EqOn (Q ∘ toPlaneMap (H : Aut A) ∘ P) (fun z => u * z) Base.unitDisk

/-- The angle of every positively realized rotation is irrational in turns. -/
def positive_return_rotation_irrational_type : Prop :=
  ∀ {c μ U r d a P Q t H θ}, LComponentData.LComponentData c μ U r d a →
    let A := returnComponent c U r d a
    RotationChart c U r A P Q →
    PositiveReturnLimit c U r A t H →
    EqOn (Q ∘ toPlaneMap H ∘ P) (fun z => (Circle.exp θ : ℂ) * z) Base.unitDisk →
    Irrational (θ / (2 * Real.pi))

/-- Orbit points in coordinates with unit of length `r n`. -/
noncomputable def normalizedOrbit (c : ℂ) (r : ℕ → ℝ) (x : ℕ → ℂ) (n j : ℕ) : ℂ :=
  (Exp.f c)^[j] (x n) / (r n : ℂ)

/-- The moduli on the entire finite orbit segment are bounded below by
the limiting terminal modulus up to a vanishing error. The first entry
is eventually in the image of a strictly smaller closed disk. -/
def rotation_first_entry_type : Prop :=
  ∀ {c μ U r d a P Q x w ρ} {k : ℕ → ℕ}, LComponentData.LComponentData c μ U r d a →
    let A := returnComponent c U r d a
    RotationChart c U r A P Q →
    (∃ E : Set ℂ, Bornology.IsBounded E ∧ (∀ n, x n ∈ E) ∧
      (∀ p ∈ E, Field.IsLebesguePoint μ p ∧ ‖μ p‖ = 1) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ p ∈ E, ∀ t : ℝ, 0 < t → t < δ →
        Field.meanNormError μ p t < ε) →
    w ∈ A → Tendsto (fun n => normalizedOrbit c r x n (k n)) (freeFilter U) (𝓝 w) →
    (∀ ε > 0, ∀ᶠ n in freeFilter U, ∀ j ≤ k n, ‖w‖ - ε ≤ ‖normalizedOrbit c r x n j‖) →
    ‖Q w‖ < ρ → ρ < 1 →
    (∀ i : ℕ → ℕ, (∀ᶠ n in freeFilter U, i n ≤ k n) →
      ∀ Z ∈ sphere (0 : ℂ) ρ,
        ¬ Tendsto (fun n => normalizedOrbit c r x n (i n)) (freeFilter U) (𝓝 (P Z))) ∧
    ∃ (s : ℕ → ℕ) (R : ℝ), 0 < R ∧ R < ρ ∧
      ∀ᶠ n in freeFilter U, s n ≤ k n ∧
        (∀ j < s n, normalizedOrbit c r x n j ∉ P '' ball 0 ρ) ∧
        normalizedOrbit c r x n (s n) ∈ P '' closedBall 0 R

end Specs.YeChenExp.LRotationEntry
