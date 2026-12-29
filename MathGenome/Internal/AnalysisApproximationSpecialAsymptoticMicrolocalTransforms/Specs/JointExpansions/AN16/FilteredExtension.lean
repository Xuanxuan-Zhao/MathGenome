import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.FiberHilbert
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C05_06
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C05_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D04_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevDensity

noncomputable section
open MeasureTheory JointExpansions.AN19 JointExpansions.AN19.SobolevCore
open scoped ENNReal
namespace JointExpansions.AN16.FilteredExtension
variable {n d : ℕ}

def planeSpectrum (f : SchwartzTests n) (p : planeBundle d n) : ℂ :=
  let V := p.val.1
  let η : planeOffset V := ⟨p.val.2,p.property⟩
  OffsetFilter.Expected.weighted ((d : ℝ)/2) (fun z : planeOffset V =>
    ∫ y : planeOffset V, Complex.exp (-Complex.I * (dot y.val z.val : ℂ)) * Td f V y
      ∂subspaceVolume (planeOffset V)) η

def lineSpectrum (f : SchwartzTests n) (p : lineBundle n) : ℂ :=
  let v := p.val.1
  let η : perp v := ⟨p.val.2,p.property⟩
  OffsetFilter.Expected.weighted (1/2) (fun z : perp v =>
    ∫ y : perp v, Complex.exp (-Complex.I * (dot y.val z.val : ℂ)) * X f v y
      ∂subspaceVolume (perp v)) η

def radonSpectrum (f : SchwartzTests n) (p : Direction n × ℝ) : ℂ :=
  OffsetFilter.Expected.weighted (((n-1 : ℕ) : ℝ)/2) (fun σ : ℝ =>
    ∫ t : ℝ, Complex.exp (-Complex.I * ((t * σ : ℝ) : ℂ)) * R f p.1 t
      ∂offsetVolume) p.2

/-- Normalized linear Fourier coordinates for the distribution subtype H^s. -/
def Coordinates (s : ℝ) (e : Hilbert n ≃ SobolevSpace n s) : Prop :=
  (∀ g h, (e (g+h)).val = (e g).val + (e h).val) ∧
  (∀ (a : ℂ) g, (e (a • g)).val = a • (e g).val) ∧
  (∀ u f, isSobolevRepresentative s u.val f →
    ⇑(e.symm u) =ᵐ[volume] fun x => factor n • sobolevWeight s f x) ∧
  ∀ u, sobolevNorm u = ‖e.symm u‖

def Extension {B : Type} [MeasurableSpace B] (s : ℝ) (μ : Measure B)
    (P : B → E n) (k : ℕ) (c : ℝ) (S : SchwartzTests n → B → ℂ) : Prop :=
  0 < c ∧ ∃ (e : Hilbert n ≃ SobolevSpace n s) (T : Hilbert n →L[ℂ] Lp ℂ 2 μ),
    Coordinates s e ∧
    (∀ φ : SchwartzTests n, ∃ u : SobolevSpace n s,
      (∀ ψ : SchwartzTests n, u.val ψ = testPairing φ ψ) ∧
      (⇑(T (e.symm u)) =ᵐ[μ] S φ) ∧ ‖T (e.symm u)‖ ^ 2 = c * sobolevNorm u ^ 2) ∧
    (∀ u : SobolevSpace n s, ∀ f, isSobolevRepresentative s u.val f →
      ⇑(T (e.symm u)) =ᵐ[μ] (OffsetFilter.Expected.weighted ((k : ℝ)/2) f) ∘ P) ∧
    (∀ g, ‖T g‖ ^ 2 = c * ‖g‖ ^ 2) ∧
    Function.Injective T ∧ IsClosed (Set.range T) ∧
    (∀ g, ‖g‖ = (Real.sqrt c)⁻¹ * ‖T g‖) ∧
    (∀ C : ℝ, (∀ g, ‖g‖ ≤ C * ‖T g‖) → (Real.sqrt c)⁻¹ ≤ C) ∧
    ∀ U : Hilbert n → Lp ℂ 2 μ, Continuous U →
      (∀ (φ : SchwartzTests n) (u : SobolevSpace n s),
        (∀ ψ : SchwartzTests n, u.val ψ = testPairing φ ψ) →
        ⇑(U (e.symm u)) =ᵐ[μ] S φ) → U = T

def Expected.planes : Prop := ∀ {d n : ℕ}, 1 ≤ d → d < n → ∀ (W : Plane d n) (s : ℝ),
  Extension s (planeSobolevMeasure W s) (fun p => p.val.2) d
    (C05_06.constant d n).re planeSpectrum

def Expected.lines : Prop := ∀ {n : ℕ}, 2 ≤ n → ∀ s : ℝ,
  Extension s (lineSobolevMeasure n s) (fun p => p.val.2) 1
    (2 * Real.pi * (FiberPolar.area (n-1)).toReal) lineSpectrum

def Expected.radon : Prop := ∀ {n : ℕ}, 2 ≤ n → ∀ s : ℝ,
  Extension s (radonSobolevMeasure n s) (fun p => p.2 • p.1.val) (n-1)
    (2 * (2 * Real.pi) ^ (n-1)) radonSpectrum

end JointExpansions.AN16.FilteredExtension
