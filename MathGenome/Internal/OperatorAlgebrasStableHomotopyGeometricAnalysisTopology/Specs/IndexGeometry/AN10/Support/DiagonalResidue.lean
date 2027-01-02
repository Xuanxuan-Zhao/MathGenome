import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.StarRegion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D04.Dixmier
import Mathlib.Analysis.InnerProductSpace.Trace

noncomputable section
namespace IndexGeometry.AN10.DiagonalResidue
open Torus StarRegion LogIdeal.Spec MeasureTheory Filter Topology

abbrev Seq (d : ℕ) (V : Type) [NormedAddCommGroup V] :=
  lp (fun _ : Freq d => V) 2

variable {d : ℕ} {V H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def block (b : C(S d, V →L[ℂ] V)) (k : Freq d) : V →L[ℂ] V :=
  if h : point k = 0 then 0 else
    ((2 * Real.pi * ‖point k‖)^d)⁻¹ • b ((homeomorphUnitSphereProd (E d)) ⟨point k,h⟩).1

def TraceLaws (ω : BoundedSequence →ₗ[ℂ] ℂ) (F : (H →L[ℂ] H) → ℂ) : Prop :=
  IsGeneralizedLimit ω ∧
  (∀ A B, MemLogIdeal A → MemLogIdeal B → F (A+B) = F A + F B) ∧
  (∀ (z : ℂ) A, MemLogIdeal A → F (z • A) = z * F A) ∧
  (∀ A B, MemLogIdeal A → F (A*B) = F (B*A)) ∧
  ∀ A, MemLogIdeal A → A.IsPositive →
    ∃ a : BoundedSequence, (∀ n, a n = (normalizedSum A n : ℂ)) ∧ F A = ω a

namespace Specs
def scalar : Prop :=
  ∀ {d : ℕ} [NeZero d] (b : C(S d, ℝ)), (∀ θ, 0 ≤ b θ) →
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : H ≃ₗᵢ[ℂ] Seq d ℂ),
  let r := (∫ θ, b θ ∂area d) / (d * (2 * Real.pi)^d)
  ∃ A : H →L[ℂ] H, (∀ x k, U (A x) k = (diagonal b k : ℂ) * U x k) ∧
    A.IsPositive ∧ MemLogIdeal A ∧
    Tendsto (fun n : ℕ+ => (n.val : ℝ) * mu A n) atTop (𝓝 r) ∧
    Tendsto (normalizedSum A) atTop (𝓝 r)

def matrix : Prop :=
  ∀ {d : ℕ} [NeZero d] (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V]
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : H ≃ₗᵢ[ℂ] Seq d V),
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ b : C(S d, V →L[ℂ] V),
    block b 0 = 0 ∧ ∃ A : H →L[ℂ] H, (∀ x k, U (A x) k = block b k (U x k)) ∧
    MemLogIdeal A ∧ logNorm A ≤ C₀ * ‖b‖ ∧
    ∀ ω F, TraceLaws ω F → F A =
      (∫ θ, LinearMap.trace ℂ V (b θ).toLinearMap ∂area d) /
        ((d : ℂ) * (2 * Real.pi)^d)
end Specs
end IndexGeometry.AN10.DiagonalResidue
