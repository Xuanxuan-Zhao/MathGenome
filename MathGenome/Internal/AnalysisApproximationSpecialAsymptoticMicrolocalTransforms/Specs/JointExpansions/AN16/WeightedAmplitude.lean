import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.WeightedAdjoint
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.KernelLimit

noncomputable section
open Filter Topology TopologicalSpace MeasureTheory JointExpansions.AN19
open scoped ContDiff ComplexConjugate
namespace JointExpansions.AN16.WeightedAmplitude
variable {n : ℕ}

def EvenCut (χ : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ᶠ t in 𝓝 0, χ t = 1) ∧ ∀ t, χ (-t) = χ t

def radial (χ : ℝ → ℂ) (ξ : E n) := χ ‖ξ‖

def factor (w : RadonWeight n) (x z : E n) (v : Direction n) :=
  conj (w.val v (dot x v.val) x) * w.val v (dot x v.val) z

def unitDir (ξ : E n) (h : ξ ≠ 0) : Direction n :=
  ⟨‖ξ‖⁻¹ • ξ, by simp [mem_sphere_zero_iff_norm, norm_smul, h]⟩

def amp (w : RadonWeight n) (p : E n × E n × E n) : ℂ :=
  if h : p.2.2 ≠ 0 then
    (2 * (Real.pi : ℂ)) ^ (n-1) * ((‖p.2.2‖ ^ (1 - (n : ℝ)) : ℝ) : ℂ) *
      (factor w p.1 p.2.1 (unitDir p.2.2 h) +
       factor w p.1 p.2.1 (unitDir (-p.2.2) (neg_ne_zero.mpr h)))
  else 0

def high (w : RadonWeight n) (χ : ℝ → ℂ) (p : E n × E n × E n) :=
  (1 - radial χ p.2.2) * amp w p

def offset (w : RadonWeight n) (χ : ℝ → ℂ) (ε : ℝ) (q : E n × E n) :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ v : Direction n, factor w q.1 q.2 v *
    (∫ t : ℝ, Complex.exp (Complex.I * (dot (q.1 - q.2) v.val : ℂ) * t) * χ (ε*t))
    ∂surfaceMeasure n

abbrev whole (n : ℕ) : Opens (E n) := ⊤

def normalPair (w : RadonWeight n) (φ : KernelTest (whole n)) :=
  ∫ x, WeightedAdjoint.slice w φ x ∂weightedObjectMeasure n

namespace Expected
def cutoff : Prop := (∃ χ, EvenCut χ) ∧
  ∀ {n : ℕ} {χ}, EvenCut χ → FrequencyCutoff (radial (n := n) χ)

def leading : Prop := ∀ {n : ℕ} (w : RadonWeight n),
  ContDiffOn ℝ ∞ (amp w) {p | p.2.2 ≠ 0} ∧
  (∀ x z ξ, ξ ≠ 0 → ∀ r : ℝ, 0 < r →
    amp w (x,z,r • ξ) = (r ^ (1 - (n : ℝ)) : ℝ) • amp w (x,z,ξ)) ∧
  ∃ K : Set (E n), IsCompact K ∧ ∀ x z ξ, amp w (x,z,ξ) ≠ 0 → x ∈ K ∧ z ∈ K

/-- The high amplitude is exactly a cutoff times the homogeneous term.
All further homogeneous coefficients and positive-order remainders vanish. -/
def estimates : Prop := ∀ {n : ℕ} (w : RadonWeight n) {χ}, EvenCut χ →
  IsAmplitude Set.univ (1 - (n : ℝ)) (high w χ)

def delta : Prop := ∀ {n : ℕ} (w : RadonWeight n) {χ}, EvenCut χ →
  ∀ φ : KernelTest (whole n),
    Tendsto (fun ε => kernelPairing (offset w χ ε) φ) (𝓝[>] 0) (𝓝 (normalPair w φ))

def polar : Prop := ∀ {n : ℕ} (w : RadonWeight n) {χ}, EvenCut χ →
  ∀ ε : ℝ, 0 < ε → offset w χ ε = cutoffKernel (amp w) (radial χ) ε

def low : Prop := ∀ {n : ℕ} (w : RadonWeight n) {χ}, EvenCut χ →
  ContDiff ℝ ∞ (offset w χ 1)

def result : Prop := ∀ {n : ℕ} (w : RadonWeight n) {χ}, EvenCut χ →
  ∃ K : Kernel (whole n), IsAmplitudeKernel (high w χ) K ∧
    ∀ φ : KernelTest (whole n), normalPair w φ = kernelPairing (offset w χ 1) φ + K φ
end Expected
end JointExpansions.AN16.WeightedAmplitude
