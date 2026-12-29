import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BoundaryJets
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.TemperedTransform

noncomputable section
open MeasureTheory Complex
open scoped ContDiff
namespace JointExpansions.AN19.BoundaryInversion
open Flat Transmission BoundaryJets
variable {n : ℕ}

/-- Normal models specified by their forward transforms. The polynomial
identity tests the transform of the j-th derivative of the point mass. -/
def Expected.polynomial : Prop :=
  ∀ j : ℕ, ∀ φ : SchwartzMap ℝ ℂ,
    (-1 : ℂ)^j * iteratedDeriv j
      (fun t : ℝ => ∫ τ : ℝ, exp (-I * τ * t) * φ τ) 0 =
      ∫ τ : ℝ, (I * τ)^j * φ τ

def profile (j : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ)^j * exp (-t) / j.factorial

def Expected.pole : Prop :=
  ∀ j : ℕ, IntegrableOn (profile j) (Set.Ioi 0) ∧ ∀ τ : ℝ,
    (∫ t in Set.Ioi (0 : ℝ), exp (-I * τ * t) * profile j t) =
      ((1 + I * τ) ^ (j+1))⁻¹

abbrev Coeff (n : ℕ) := ℕ → E n → E n → ℂ

def Rapid (c : Coeff n) : Prop :=
  (∀ j η, ContDiff ℝ ∞ (c j η)) ∧ ∀ j y, Measurable (fun η => c j η y) ∧
    ∀ K : Set (E n), IsCompact K → ∀ (α : MI n) (B : ℕ),
      ∃ C : ℝ, ∀ η, ∀ z ∈ K, ‖partials (coords α) (c j η) z‖ * rho η ^ B ≤ C

def residual (p : Sym (n+1)) (u : E (n+1) → ℂ) (k : ℕ)
    (b c : Coeff n) (P Q : ℕ) (w : E n × ℝ) (y : E n) : ℂ :=
  jet p k w.1 w.2 y * input u w.1 w.2 -
    (∑ j ∈ Finset.range P, b j w.1 y * (I * w.2)^j) -
    ∑ j ∈ Finset.range Q, c j w.1 y * ((1 + I * w.2)^(j+1))⁻¹

def invert (r : E n × ℝ → E n → ℂ) (y : E n) (t : ℝ) : ℂ :=
  ((2 * (Real.pi : ℂ)) ^ (n+1))⁻¹ *
    ∫ w : E n × ℝ, exp (I * (dot (point y t) (point w.1 w.2) : ℂ)) * r w y

def Expected.inversion : Prop :=
  ∀ {n : ℕ} (m : ℤ) (p : Sym (n+1)) (u : E (n+1) → ℂ),
    Transmitting m p → compactSmoothUpTo u → ∀ k : ℕ,
    ∃ v : E (n+1) → ℂ, smoothUpTo v ∧ ∀ a : ℕ,
    ∃ (b c : Coeff n) (Q : ℕ), Rapid b ∧ Rapid c ∧
      let r := residual p u k b c m.toNat Q
      (∀ K : Set (E n), IsCompact K → ∀ α : MI n, (∑ i, α i) ≤ a →
        ∃ g : E n × ℝ → ℝ, Integrable g ∧ ∀ y ∈ K,
          let f := fun w : E n × ℝ =>
            ‖partials (coords α) (r w) y‖ * rho (point w.1 w.2)^a
          (∀ w, f w ≤ g w) ∧ IntegrableOn f {w | |w.2| ≤ 2 * rho w.1} ∧
            IntegrableOn f {w | 2 * rho w.1 ≤ |w.2|}) ∧
      ∀ y t, 0 ≤ t → v (point y t) = invert r y t +
        ∑ j ∈ Finset.range Q, inverseFourier (fun η => c j η y) y * profile j t

end JointExpansions.AN19.BoundaryInversion
