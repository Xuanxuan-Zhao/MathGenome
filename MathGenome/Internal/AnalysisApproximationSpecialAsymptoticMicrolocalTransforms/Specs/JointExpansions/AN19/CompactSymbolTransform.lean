import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.KernelLimit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C01_02

noncomputable section
open MeasureTheory TopologicalSpace
open scoped ContDiff
namespace JointExpansions.AN19.CompactSymbolTransform
open Bookkeeping
variable {n : ℕ}

abbrev Amplitude (n : ℕ) := E n × E n × E n → ℂ

/-- Global amplitude after extension by zero, with prescribed compact base bounds. -/
def Supported (X Y : Set (E n)) (m : ℝ) (p : Amplitude n) : Prop :=
  IsAmplitude Set.univ m p ∧ ∀ x y ξ, p (x,y,ξ) ≠ 0 → x ∈ X ∧ y ∈ Y

/-- M bounds the finite family of weighted amplitude seminorms through order N. -/
def Controlled (N : ℕ) (M m : ℝ) (p : Amplitude n) : Prop :=
  ∀ α γ β : MI n, degree α + degree γ + degree β ≤ N → ∀ x y ξ,
    ‖partials ((coords α).map (fun v => (v, 0, 0)) ++
      (coords γ).map (fun v => (0, v, 0)) ++ (coords β).map (fun v => (0, 0, v)))
      p (x,y,ξ)‖ ≤ M * rho ξ ^ (m - degree β)

def transform (p : Amplitude n) (η : E n) : Sym n :=
  fun w => fourier (fun z => p (w.1,w.1 + z,w.2)) η

def symbol (p : Amplitude n) : Sym n :=
  fun w => ((2 * (Real.pi : ℂ)) ^ n)⁻¹ *
    ∫ η, transform p η (w.1, w.2 + η)

namespace Expected

def decay : Prop :=
  ∀ {n : ℕ} {X Y : Set (E n)} {m : ℝ}, IsCompact X → IsCompact Y →
    ∀ (μ ν : MI n) (L : ℕ), ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ {p : Amplitude n} {M : ℝ}, Supported X Y m p → 0 ≤ M → Controlled N M m p →
    ∀ x η ξ, ‖mixed μ ν (transform p η) (x,ξ)‖ ≤
      C * M * rho η ^ (-(L : ℝ)) * rho ξ ^ (m - degree ν)

def reduction : Prop :=
  ∀ {n : ℕ} {X Y : Set (E n)} {m : ℝ} {p : Amplitude n},
    IsCompact X → IsCompact Y → Supported X Y m p →
    (∀ x ξ, Integrable (fun η => transform p η (x,ξ + η))) ∧
    UniformSymbol Set.univ m (symbol p) ∧ IsSymbol Set.univ m (symbol p) ∧
    (∀ x ξ, symbol p (x,ξ) ≠ 0 → x ∈ X) ∧
    ∀ K : Kernel (⊤ : Opens (E n)), IsAmplitudeKernel p K →
      ∀ u v : TestSpace (⊤ : Opens (E n)), kernelAction K u v = testPairing (Op (symbol p) u) v

end Expected
end JointExpansions.AN19.CompactSymbolTransform
