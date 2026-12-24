import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSourceBound
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CInverse
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Lebesgue

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Specs.YeChenExp.M144

open Base CPuzzleDef CHeightDef CWidthDef CInverse
open Specs.YeChenExp.Field (LocallyL1ConvergesOn pullback)
open Limits (CompactConvergesOn)

/-- The density-one condition in open disks, with the normalization used
in the Lebesgue differentiation theorem for planar area. -/
def DensityOneAt (E : Set ℂ) (a : ℂ) : Prop :=
  Tendsto (fun t : ℝ => planeArea.real (E ∩ disk a t) / (Real.pi * t ^ 2))
    (𝓝[>] 0) (𝓝 1)

/-- Proposition 14.4. The index filter can be the tail filter or a free
ultrafilter. The fixed inverse disk depends on the lower width bound and on
the fixed regime and history comparison constant. -/
def width_at_source_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (K : ℝ),
    MRegime.MRegime c μ → PuzzleBoundary c Γ → 1 ≤ K →
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (l : Filter ℕ) [l.NeBot], l ≤ atTop →
    ∀ (x : ℕ → ℂ) (q m : ℕ → ℕ),
    (∃ A : Set ℂ, IsCompact A ∧ (0 : ℂ) ∉ A ∧ ∀ n, x n ∈ A) →
    (∀ n, ‖μ (x n)‖ = 1) → M131.UniformDiskError μ x →
    (∀ n, 1 ≤ q n ∧ PuzzleAdmissible c Γ (x n) (q n) (m n)) →
    (∀ n, lagPoint c (x n) (q n) 0 ∈ centralPiece c Γ (m n)) →
    (∀ n i, 1 ≤ i → i ≤ q n →
      ‖lagPoint c (x n) (q n) 0‖ ≤ K * ‖lagPoint c (x n) (q n) i‖) →
    let y := fun n => lagPoint c (x n) (q n) 0
    let r := fun n => ‖y n‖
    let U := fun n => lagPiece c Γ (x n) (q n) (m n) (q n)
    let ρ := fun n => lagRadius c Γ (x n) (q n) (m n) (q n)
    let W := fun n => relativeWidth c Γ (x n) (q n) (m n) (q n)
    Tendsto r l (𝓝 0) →
    Tendsto (fun n => (lagHeight c Γ (x n) (q n) (m n) 0).toReal) l atTop →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in l, W n ≤ C) ∧ Tendsto ρ l (𝓝 0) ∧
    (∀ (χ ψ : ℕ → ℂ → ℂ),
      (∀ n, IsLagRiemannPair c Γ (x n) (q n) (m n) (q n) (χ n) (ψ n)) →
      ∀ (l' : Filter ℕ) [l'.NeBot], l' ≤ l →
      ∀ (Q : ℂ → ℂ) (α β : ℂ),
        CompactConvergesOn l' (fun _ => unitDisk) unitDisk
          (fun n z => (χ n z - x n) / deriv (χ n) 0) Q →
        Tendsto (fun n => starRingEnd ℂ (deriv (χ n) 0) / deriv (χ n) 0) l' (𝓝 α) →
        Tendsto (fun n => μ (x n)) l' (𝓝 β) →
        LocallyL1ConvergesOn l' (fun _ => unitDisk) unitDisk
          (fun n => pullback (χ n) μ) (M131.limitCoefficient Q (β * α))) ∧
    ∀ w : ℝ, 0 < w → (∀ᶠ n in l, w ≤ W n) →
      (∀ (χ ψ : ℕ → ℂ → ℂ),
        (∀ n, IsLagRiemannPair c Γ (x n) (q n) (m n) (q n) (χ n) (ψ n)) →
        ∀ (l' : Filter ℕ) [l'.NeBot], l' ≤ l →
        ∀ G : ℂ → ℂ,
          CompactConvergesOn l' (fun _ => unitDisk) unitDisk
            (fun n z => (Exp.f c)^[q n] (χ n z) / (r n : ℂ)) G →
          D12Complex.HolomorphicOn unitDisk G ∧
            ∀ z ∈ unitDisk, deriv G z ≠ 0 ∧ G z ≠ 0) ∧
      let R := δ * min 1 w
      ∃ h : ℕ → ℂ → ℂ,
        (∀ᶠ n in l, IsLagInverse c (U n) (q n) (x n) (relativeTerminal (y n)) R (h n)) ∧
        Tendsto (fun n => ‖deriv (h n) 0‖) l (𝓝 0) ∧
        ∀ (a : ℂ), (∀ n, x n = a) →
          ∀ E : Set ℂ, NullMeasurableSet E planeArea → DensityOneAt E a →
          ∀ v₀ ∈ disk 0 R, ∃ v : ℕ → ℂ,
            Tendsto v l (𝓝 v₀) ∧ ∀ᶠ n in l, v n ∈ disk 0 R ∧ h n (v n) ∈ E

end Specs.YeChenExp.M144
