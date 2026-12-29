import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.QuantizationData

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.KernelLimit
variable {n : ℕ}

def offDiag (U : Opens (E n)) : Set (E n × E n) :=
  {z | z ∈ kernelDomain U ∧ z.1 ≠ z.2}

def left (a : Sym n) (w : E n × E n × E n) := a (w.1, w.2.2)

def RegularPart {U : Opens (E n)} (p : E n × E n × E n → ℂ)
    (K : Kernel U) (k : E n × E n → ℂ) : Prop :=
  ContDiffOn ℝ ∞ k (offDiag U) ∧
  (∀ φ : KernelTest U, tsupport φ ⊆ offDiag U → K φ = kernelPairing k φ) ∧
  ∀ χ, FrequencyCutoff χ → ∀ j : ℕ, ∀ S ⊆ offDiag U, IsCompact S →
    TendstoUniformlyOn (fun ε => iteratedFDeriv ℝ j (cutoffKernel p χ ε))
      (iteratedFDeriv ℝ j k) (𝓝[>] 0) S

def phaseInput {U : Opens (E n)} (a : Sym n) (u : TestSpace U) (ξ x : E n) :=
  Complex.exp (Complex.I * (dot x ξ : ℂ)) * (a (x, ξ) * fourier u ξ)

namespace Expected
def distributionLimit : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {p}, IsAmplitude (U : Set (E n)) m p →
    ∃! K : Kernel U, IsAmplitudeKernel p K

def regular : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {p} {K : Kernel U},
    IsAmplitude (U : Set (E n)) m p → IsAmplitudeKernel p K → ∃ k, RegularPart p K k

def localBounds : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {p} {K : Kernel U} {k}, RegularPart p K k →
    ∀ j : ℕ, ∀ S ⊆ offDiag U, IsCompact S →
    ∃ C : ℝ, ∀ z ∈ S, ‖iteratedFDeriv ℝ j k z‖ ≤ C

def uniformDecay : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} (j N : ℕ) (δ : ℝ), 0 < δ →
    ∃ (F : Finset (MI n × MI n)) (C : ℝ), 0 ≤ C ∧
    ∀ {a : Sym n} {K : Kernel U} {k}, UniformSymbol U m a →
    RegularPart (left a) K k → ∀ z ∈ offDiag U, δ ≤ ‖z.1 - z.2‖ →
    ‖z.1 - z.2‖ ^ N * ‖iteratedFDeriv ℝ j k z‖ ≤
      C * ∑ b ∈ F, symbolSeminorm U m b.1 b.2 a

def leftAmplitude : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {a}, IsSymbol (U : Set (E n)) m a → IsAmplitude (U : Set (E n)) m (left a)

def absolute : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {a}, IsSymbol (U : Set (E n)) m a →
    ∀ u : TestSpace U, ∀ j : ℕ, ∀ S ⊆ (U : Set _), IsCompact S →
    ∃ B : E n → ℝ, Integrable B ∧ ∀ ξ, ∀ x ∈ S,
      ‖iteratedFDeriv ℝ j (phaseInput a u ξ) x‖ ≤ B ξ

def agreement : Prop :=
  ∀ {n : ℕ} {U : Opens (E n)} {m : ℝ} {a} {K : Kernel U},
    IsSymbol (U : Set (E n)) m a → IsAmplitudeKernel (left a) K →
    ∀ u v : TestSpace U, kernelAction K u v = testPairing (Op a u) v

end Expected
end JointExpansions.AN19.KernelLimit
