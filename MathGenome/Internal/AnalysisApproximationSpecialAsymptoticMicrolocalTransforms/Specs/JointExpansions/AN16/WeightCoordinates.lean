import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C01_01

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace JointExpansions.AN16.Expected

def coordinateMeasures : Prop :=
  Measure.map Real.exp volume = logMeasure ∧
  Measure.map Real.log logMeasure = volume ∧
  ∀ P : ℝ → Prop, ((∀ᵐ x ∂logMeasure, P x) ↔ ∀ᵐ u : ℝ, P (Real.exp u)) ∧
    ((∀ᵐ t ∂halfLine, P t) ↔ ∀ᵐ t : ℝ, 0 < t → P t)

def laplaceCoordinates : Prop :=
  ∀ (c : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ∞ →
  ∃ S : Submodule ℂ (Lp ℂ p (volume : Measure ℝ)),
    IsClosed S.carrier ∧ (∀ g, g ∈ S ↔ ∀ᵐ t : ℝ, t ≤ 0 → g t = 0) ∧
    ∃ T : LaplaceSpace c p ≃ S,
      (∀ f, ⇑(T f).val =ᵐ[volume] (Ioi 0).indicator (laplaceWeight c f.val)) ∧
      (∀ g, ⇑(T.symm g).val =ᵐ[halfLine] fun t => Real.exp (c*t) • g.val t) ∧
      ∀ f h, edist (T f).val (T h).val = laplaceNorm c p (⇑f.val - ⇑h.val)

def mellinCoordinates : Prop :=
  ∀ (c : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)], p < ∞ →
  ∃ T : MellinSpace c p ≃ Lp ℂ p (volume : Measure ℝ),
    (∀ f, ⇑(T f) =ᵐ[volume] fun u => Real.exp (c*u) • f.val (Real.exp u)) ∧
    (∀ g, ⇑(T.symm g).val =ᵐ[logMeasure] fun x => Real.exp (-c * Real.log x) • g (Real.log x)) ∧
    ∀ f h, edist (T f) (T h) = mellinNorm c p (⇑f.val - ⇑h.val)

def laplaceFourierLine : Prop := ∀ (c τ : ℝ) (f : ℝ → ℂ), LaplaceMem c 1 f →
  laplace f (c + Complex.I*τ) = fourier ((Ioi 0).indicator (laplaceWeight c f)) τ

def mellinFourierLine : Prop := ∀ (c τ : ℝ) (f : ℝ → ℂ), MellinMem c 1 f →
  mellinTransform f (c + Complex.I*τ) =
    fourier (fun u => Real.exp (c*u) • f (Real.exp u)) (-τ)

end JointExpansions.AN16.Expected
