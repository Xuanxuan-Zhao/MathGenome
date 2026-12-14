import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZPoisson

open MeasureTheory Set
open scoped ContDiff

namespace LocalUniformity.Eisenstein.RadialSpec

noncomputable section

/-- Restrict to the real diameter, using squared radius as the parameter. -/
def profile (f : ℂ → ℂ) (s : ℝ) : ℂ := f (Real.sqrt s : ℂ)

def profileType := (ℂ → ℂ) → ℝ → ℂ

/-- The radial transform is Schwartz on the plane and smooth in squared radius
on the closed half-line, including its endpoint. -/
def transformStatement : Prop :=
  ∀ (W : ℝ → ℂ) (f : SchwartzMap ℂ ℂ),
    (∀ z, f z = W (normSquared z)) →
    ∃ g : SchwartzMap ℂ ℂ,
      (∀ w, g w = fourier f w) ∧
      (∀ w, fourier f w = profile (fourier f) (normSquared w)) ∧
      ContDiffOn ℝ ∞ (profile (fourier f)) (Ici 0)

/-- The half-line integrals of both diameter restrictions converge absolutely
and agree in the normalization of the Eisenstein transform. -/
def integralStatement : Prop :=
  ∀ (W : ℝ → ℂ) (f : SchwartzMap ℂ ℂ),
    (∀ z, f z = W (normSquared z)) →
    IntegrableOn (fun t : ℝ => W (t ^ 2)) (Ioi 0) ∧
    IntegrableOn (fun t : ℝ => profile (fourier f) (t ^ 2)) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, W (t ^ 2)) =
      ∫ t : ℝ in Ioi 0, profile (fourier f) (t ^ 2)

/-- One radial majorant and one bandwidth serve for all later scales. -/
def majorantStatement : Prop :=
  ∃ (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ : ℝ),
    0 < CΦ ∧ ContDiffOn ℝ ∞ Φ (Ici 0) ∧
    (∀ s ∈ Ici 0, 0 ≤ Φ s) ∧ (∀ s ∈ Icc 0 1, 1 ≤ Φ s) ∧
    (∀ z, f z = (Φ (normSquared z) : ℂ)) ∧
    Ici 0 ∩ tsupport (profile (fourier f)) ⊆ Icc 0 CΦ

end

end LocalUniformity.Eisenstein.RadialSpec
