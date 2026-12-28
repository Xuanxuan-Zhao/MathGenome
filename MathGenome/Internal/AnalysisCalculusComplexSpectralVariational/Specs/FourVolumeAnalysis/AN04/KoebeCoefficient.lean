import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Univalent
import Mathlib.Topology.Algebra.InfiniteSum.Defs

namespace Specs.FourVolumeAnalysis.AN04.KoebeCoefficient
open _root_.FourVolumeAnalysis.AN04 _root_.D12Complex

def oddExterior_type : Prop :=
  ∀ f : ℂ → ℂ, NormalizedUnivalent f →
  ∃ (s F g : ℂ → ℂ) (b : ℕ → ℂ),
    HolomorphicOn unitDisk s ∧ s 0 = 1 ∧
    (∀ z ∈ unitDisk, s z ≠ 0 ∧ f z = z * s z ^ 2) ∧
    F = (fun z => z * s (z ^ 2)) ∧ NormalizedUnivalent F ∧
    (∀ z, F (-z) = -F z) ∧ (∀ z ∈ unitDisk, F z ^ 2 = f (z ^ 2)) ∧
    g = (fun z => (F z⁻¹)⁻¹) ∧ DifferentiableOn ℂ g {z | 1 < ‖z‖} ∧
    Set.InjOn g {z | 1 < ‖z‖} ∧ b 0 = 0 ∧ b 1 = -(secondCoefficient f / 2) ∧
    (∀ z : ℂ, 1 < ‖z‖ →
      HasSum (fun n : ℕ => b (n+1) / z^(n+1)) (g z - (z + b 0))) ∧
    (‖secondCoefficient f‖ = 2 → ∀ n, 1 < n → b n = 0)

def coefficientBound_type : Prop :=
  ∀ f : ℂ → ℂ, NormalizedUnivalent f → ‖secondCoefficient f‖ ≤ 2

def equalityCase_type : Prop :=
  ∀ f : ℂ → ℂ, NormalizedUnivalent f → ‖secondCoefficient f‖ = 2 →
    ∃ c : ℂ, ‖c‖ = 1 ∧ c = secondCoefficient f / 2 ∧
      ∀ z ∈ unitDisk, f z = z / (1 - c * z)^2

def koebeRotation_type : Prop :=
  ∀ c : ℂ, ‖c‖ = 1 → NormalizedUnivalent (fun z => z / (1 - c*z)^2) ∧
    secondCoefficient (fun z => z / (1 - c*z)^2) = 2*c

end Specs.FourVolumeAnalysis.AN04.KoebeCoefficient
