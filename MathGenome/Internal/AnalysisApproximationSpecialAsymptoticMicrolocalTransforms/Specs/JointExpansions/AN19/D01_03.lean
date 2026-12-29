import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.HalfResolvent

noncomputable section
open MeasureTheory Set
open scoped FourierTransform
namespace JointExpansions.AN19.Defect
open HalfResolvent Flat

/-- Full space in tangential Fourier coordinates (η,t). -/
abbrev Full (n : ℕ) := Lp (α := E n × ℝ) ℂ 2 volume

def conv {n : ℕ} (η : E n) (g : ℝ → ℂ) (t : ℝ) :=
  ∫ s, kernel η (t-s) * g s

def boundary {n : ℕ} (η : E n) (t s : ℝ) :=
  Complex.exp (-(kappa η : ℂ) * ↑(t+s)) / (8 * (kappa η : ℂ)^3)

def side (n : ℕ) := {x : E n × ℝ | 0 < x.2}

/-- Identify half-space L² with its zero-extended subspace. P is e⁺r⁺.
The normal frequency in Mathlib is τ/(2π). -/
def Expected.defect : Prop := ∀ n : ℕ,
  (∀ (η : E n) (τ : ℝ), 𝓕 (kernel η) (τ / (2 * Real.pi)) = symbol (point η τ) ∧
    ∀ g : ℝ → ℂ, Integrable g →
      𝓕 (conv η g) (τ / (2 * Real.pi)) =
        symbol (point η τ) * 𝓕 g (τ / (2 * Real.pi))) ∧
  (∀ (η : E n) (t s : ℝ), 0 < t → 0 < s →
    (∫ v in Iic (0:ℝ), kernel η (t-v) * kernel η (v-s)) = boundary η t s) ∧
  ∃ Q P : Full n →L[ℂ] Full n,
    (∀ f, ‖Q f‖ ≤ ‖f‖ ∧ ∀ᵐ x ∂volume, Q f x = conv x.1 (fun s => f (x.1,s)) x.2) ∧
    (∀ f, ⇑(P f) =ᵐ[volume] (side n).indicator ⇑f) ∧
    (∀ (η : E n) (g : ℝ → ℂ), MemLp g 2 volume → ∀ t : ℝ, 0 < t →
      IntegrableOn (fun s => boundary η t s * g s) (Ioi 0)) ∧
    ∀ f : Full n, P f = f →
      ∀ᵐ η ∂volume, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
        (Q (Q f) - Q (P (Q f))) (η,t) = ∫ s in Ioi (0:ℝ), boundary η t s * f (η,s)

end JointExpansions.AN19.Defect
