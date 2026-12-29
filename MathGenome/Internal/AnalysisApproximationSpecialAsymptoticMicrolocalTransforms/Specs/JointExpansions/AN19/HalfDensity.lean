import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.HalfSpace
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace JointExpansions.AN19.Flat

variable {n : ℕ}

def representsH1 (u : H1 n) (f : E (n+1) → ℂ) : Prop :=
  (⇑u.val.1 =ᵐ[volumeX n] f) ∧
  ∀ i, ⇑(u.val.2 i) =ᵐ[volumeX n] coordDeriv i f

def representsH2 (u : H2 n) (f : E (n+1) → ℂ) : Prop :=
  representsH1 u.val.1 f ∧
  ∀ i j, ⇑(u.val.2 i j) =ᵐ[volumeX n] coordDeriv i (coordDeriv j f)

def graphDistSq1 (u v : H1 n) : ℝ :=
  ‖u.val.1 - v.val.1‖ ^ 2 + ∑ i, ‖u.val.2 i - v.val.2 i‖ ^ 2

def graphDistSq2 (u v : H2 n) : ℝ :=
  graphDistSq1 u.val.1 v.val.1 + ∑ i, ∑ j, ‖u.val.2 i j - v.val.2 i j‖ ^ 2

def Expected.densityH1 : Prop :=
  ∀ {n : ℕ} (u : H1 n) (ε : ℝ), 0 < ε →
    ∃ (v : H1 n) (f : E (n+1) → ℂ), compactSmoothUpTo f ∧
      representsH1 v f ∧ graphDistSq1 u v < ε ^ 2

def Expected.densityH2 : Prop :=
  ∀ {n : ℕ} (u : H2 n) (ε : ℝ), 0 < ε →
    ∃ (v : H2 n) (f : E (n+1) → ℂ), compactSmoothUpTo f ∧
      representsH2 v f ∧ graphDistSq2 u v < ε ^ 2

abbrev ySpace (n : ℕ) := Lp ℂ 2 (volume : Measure (E n))
abbrev halfLine := (volume : Measure ℝ).restrict (Set.Ioi 0)

def isYTransform (T : ySpace n ≃L[ℂ] ySpace n) : Prop :=
  ∀ (f : E n → ℂ) (h : MemLp f 2 volume), Integrable f →
    ⇑(T h.toLp) =ᵐ[volume] fourier f

def hasYTransform (T : ySpace n ≃L[ℂ] ySpace n) (u : L2 n)
    (F : E n → ℝ → ℂ) : Prop :=
  MemLp (Function.uncurry F) 2 (volume.prod halfLine) ∧
  ∀ᵐ t ∂halfLine, ∃ h : MemLp (fun y : E n => u (point y t)) 2 volume,
    ⇑(T h.toLp) =ᵐ[volume] fun η => F η t

def weakTime (f g : ℝ → ℂ) : Prop :=
  MemLp f 2 halfLine ∧ MemLp g 2 halfLine ∧
  ∀ φ : ℝ → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioi 0 →
    (∫ t, g t * φ t ∂halfLine) = -(∫ t, f t * deriv φ t ∂halfLine)

def moment (k : ℕ) (F : E n → ℝ → ℂ) (η : E n) : ℝ :=
  kappa η ^ (2*k) * ∫ t, ‖F η t‖ ^ 2 ∂halfLine

def energy (k : ℕ) (F : E n → ℝ → ℂ) : ℝ :=
  ∫ η, moment k F η

def firstSlices (T : ySpace n ≃L[ℂ] ySpace n) (u : H1 n)
    (F G : E n → ℝ → ℂ) : Prop :=
  hasYTransform T u.val.1 F ∧ hasYTransform T (u.val.2 (Fin.last n)) G ∧
  ∀ᵐ η, weakTime (F η) (G η)

def firstEstimate (T : ySpace n ≃L[ℂ] ySpace n) : Prop :=
  ∀ u : H1 n, ∃ F G, firstSlices T u F G ∧
    Integrable (moment 1 F) ∧ Integrable (moment 0 G) ∧
    energy 1 F + energy 0 G = (2 * Real.pi)^n * h1Norm u ^ 2

def secondEstimate (T : ySpace n ≃L[ℂ] ySpace n) : Prop :=
  ∀ u : H2 n, ∃ F G H, firstSlices T u.val.1 F G ∧
    hasYTransform T (u.val.2 (Fin.last n) (Fin.last n)) H ∧
    (∀ᵐ η, weakTime (G η) (H η)) ∧
    Integrable (moment 2 F) ∧ Integrable (moment 1 G) ∧ Integrable (moment 0 H) ∧
    (2 * Real.pi)^n * h2Norm u ^ 2 ≤ 2 * (energy 2 F + energy 1 G + energy 0 H) ∧
    energy 2 F + energy 1 G + energy 0 H ≤ 2 * ((2 * Real.pi)^n * h2Norm u ^ 2)

def Expected.fourierEstimates : Prop :=
  ∀ n : ℕ, ∃ T : ySpace n ≃L[ℂ] ySpace n, isYTransform T ∧
    firstEstimate T ∧ secondEstimate T

end JointExpansions.AN19.Flat
