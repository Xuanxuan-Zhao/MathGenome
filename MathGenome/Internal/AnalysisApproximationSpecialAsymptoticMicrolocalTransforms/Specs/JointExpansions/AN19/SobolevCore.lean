import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevData
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
open MeasureTheory Filter
namespace JointExpansions.AN19.SobolevCore
abbrev Hilbert (n : ℕ) := Lp (α := E n) ℂ 2 volume
def factor (n : ℕ) := (2 * Real.pi) ^ (-(n : ℝ) / 2)

-- e is synthesis. Its inverse gives normalized Fourier coordinates.
def Expected.core : Prop := ∀ n : ℕ, ∃ e : ∀ s : ℝ, Hilbert n ≃ SobolevSpace n s,
  ∀ s : ℝ,
  (∀ g h : Hilbert n, (e s (g + h)).val = (e s g).val + (e s h).val) ∧
  (∀ (a : ℂ) (g : Hilbert n), (e s (a • g)).val = a • (e s g).val) ∧
  (∀ (u : SobolevSpace n s) (f : E n → ℂ), isSobolevRepresentative s u.val f →
    ⇑((e s).symm u) =ᵐ[volume] fun x => factor n • sobolevWeight s f x) ∧
  (∀ u, sobolevNorm u = ‖(e s).symm u‖) ∧
  (∀ u : ℕ → SobolevSpace n s, CauchySeq (fun i => (e s).symm (u i)) →
    ∃ v, Tendsto (fun i => (e s).symm (u i)) atTop (nhds ((e s).symm v))) ∧
  -- Continuous linear functionals in the isometric linear coordinates.
  ∃ D : SobolevSpace n (-s) ≃ (Hilbert n →L[ℂ] ℂ),
    (∀ v, ‖D v‖ = sobolevNorm v) ∧
    ∀ u v, D v ((e s).symm u) =
      (factor n * factor n) • l2Pairing (sobolevRepresentative u) (sobolevRepresentative v)
end JointExpansions.AN19.SobolevCore
