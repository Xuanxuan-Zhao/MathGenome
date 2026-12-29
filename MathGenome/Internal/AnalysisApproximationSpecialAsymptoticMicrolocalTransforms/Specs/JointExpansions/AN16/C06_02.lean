import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.FilteredExtension

noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped ContDiff
namespace JointExpansions.AN16.C06_02

variable {n d : ℕ}

def plane (f : SchwartzTests n) (p : planeBundle d n) : ℂ :=
  let V := p.val.1
  ∫ y : planeOffset V, Complex.exp (-Complex.I * (dot y.val p.val.2 : ℂ)) * Td f V y
    ∂subspaceVolume (planeOffset V)

def line (f : SchwartzTests n) (p : lineBundle n) : ℂ :=
  let v := p.val.1
  ∫ y : perp v, Complex.exp (-Complex.I * (dot y.val p.val.2 : ℂ)) * X f v y
    ∂subspaceVolume (perp v)

def radon (f : SchwartzTests n) (p : Direction n × ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (-Complex.I * ((t * p.2 : ℝ) : ℂ)) * R f p.1 t ∂offsetVolume

def compactTest {K : Set (E n)} (hK : IsCompact K) (f : E n → ℂ)
    (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ K) : SchwartzTests n :=
  let hc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport _) hs
  hc.toSchwartzMap hf

def Estimate {B : Type} [MeasurableSpace B] (s : ℝ) (k : ℕ) (c : ℝ)
    (μ : Measure B) (S : SchwartzTests n → B → ℂ) : Prop :=
  (∀ f : SchwartzTests n, MemLp (S f) 2 μ ∧
    lpNorm (S f) 2 μ ^ 2 = c * ((2*Real.pi)^n)⁻¹ *
      ∫ x, (‖x‖^k)⁻¹ * ‖sobolevWeight (s+k/2) (fourier f) x‖^2) ∧
  (∀ f : SchwartzTests n, Real.sqrt c * sobolevFourierNorm s (fourier f) ≤ lpNorm (S f) 2 μ) ∧
  (∀ (K : Set (E n)) (hK : IsCompact K), ∃ C : ℝ, 0 < C ∧
    ∀ (f : E n → ℂ) (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ K),
      lpNorm (S (compactTest hK f hf hs)) 2 μ ≤ C * sobolevFourierNorm s (fourier f)) ∧
  ¬ ∃ C : ℝ, ∀ f : SchwartzTests n, lpNorm (S f) 2 μ ≤ C * sobolevFourierNorm s (fourier f)

def Expected.result : Prop :=
  (∀ {d n : ℕ}, 1 ≤ d → d < n → ∀ (W : Plane d n) (s : ℝ),
    Estimate (n := n) s d (C05_06.constant d n).re (planeSobolevMeasure W (s+d/2)) plane) ∧
  (∀ {n : ℕ}, 2 ≤ n → ∀ s : ℝ,
    Estimate (n := n) s 1 (2*Real.pi*(FiberPolar.area (n-1)).toReal)
      (lineSobolevMeasure n (s+1/2)) line) ∧
  ∀ {n : ℕ}, 2 ≤ n → ∀ s : ℝ,
    Estimate (n := n) s (n-1) (2*(2*Real.pi)^(n-1))
      (radonSobolevMeasure n (s+((n-1 : ℕ) : ℝ)/2)) radon

end JointExpansions.AN16.C06_02
