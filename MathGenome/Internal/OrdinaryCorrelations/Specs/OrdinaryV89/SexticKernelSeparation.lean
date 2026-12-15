import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticEnergy
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSeparate

namespace OrdinaryV89.SexticKernelSeparation.Spec

open LocalUniformity.Eisenstein SeparationSpec
open Set
open scoped ContDiff

noncomputable section

abbrev kernelType := SchwartzMap ℂ ℂ → ℝ → (ℝ → ℂ) → ℝ → ℝ → Joint ℝ ℝ → ℂ

/-- In the variables (y_i=q_{n_i}/X), the original variables are (x_i=a y_i).
The parameter (c) is (q_k q_r^2/D). -/
def kernelValue : kernelType := fun radial v W a c p =>
  let y₁ := p.fst
  let y₂ := p.snd
  let x₁ := a * y₁
  let x₂ := a * y₂
  (Real.sqrt (y₁ * y₂ / (x₁ * x₂)) : ℂ) * W x₁ * star (W x₂) *
    Complex.exp (((v * Real.log (y₁ / y₂) : ℝ) : ℂ) * Complex.I) *
    RadialSpec.profile (fourier radial) (c / (x₁ * x₂))

/-- The inner interval includes the support for every allowed dilation.
The outer interval has compact closure inside the positive half-line. -/
def columnWindow (A : CompactRatios) : Window ℝ where
  core := Icc (1 / (2 * A.upper)) (2 / A.lower)
  outer := Ioo (1 / (4 * A.upper)) (4 / A.lower)
  compact_core := isCompact_Icc
  open_outer := isOpen_Ioo
  core_subset := by
    intro x hx
    have hu := A.lower_pos.trans_le A.lower_le_upper
    exact ⟨lt_of_lt_of_le (by gcongr; linarith [mul_pos (by norm_num : (0:ℝ) < 2) hu]) hx.1,
      lt_of_le_of_lt hx.2 (by gcongr <;> first | exact A.lower_pos | norm_num)⟩

/-- Closed rectangle on which the uniform derivative estimate is used. -/
def columnRectangle (A : CompactRatios) : Set (Joint ℝ ℝ) :=
  WithLp.ofLp ⁻¹'
    (Icc (1 / (4 * A.upper)) (4 / A.lower) ×ˢ Icc (1 / (4 * A.upper)) (4 / A.lower))

def derivativeStatement : Prop :=
  ∀ (A : CompactRatios) (T v : ℝ) (B : ℕ → ℝ) (Φ : ℝ → ℝ)
    (radial : SchwartzMap ℂ ℂ) (CΦ : ℝ),
    SexticIdeals.Spec.majorantValue Φ radial CΦ →
    ∃ U : ℝ, 0 < U ∧
      ∀ (W : SexticEnergy.Spec.weightValue), SexticEnergy.Spec.weightBoundsValue B W →
        ∀ a ∈ Icc A.lower A.upper, ∀ c ∈ Icc 0 T,
          HasCjBound 90 (columnRectangle A)
            (kernelValue radial v W.val a c) U

/-- The row bounds use common tests and the full column lists. The test window
may contain columns beyond the support of the original weight. -/
def separationStatement : Prop :=
  ∀ (A : CompactRatios) (T v : ℝ) (B : ℕ → ℝ) (Φ : ℝ → ℝ)
    (radial : SchwartzMap ℂ ℂ) (CΦ : ℝ),
    SexticIdeals.Spec.majorantValue Φ radial CΦ →
    ∃ C : ℝ, 0 < C ∧
      ∀ (W : SexticEnergy.Spec.weightValue), SexticEnergy.Spec.weightBoundsValue B W →
        ∀ a ∈ Icc A.lower A.upper,
          ∀ {ι β γ : Type} (rows : Finset ι) (cols₁ : Finset β) (cols₂ : Finset γ)
            (b₁ : ι → β → ℂ) (b₂ : ι → γ → ℂ)
            (y₁ : β → ℝ) (y₂ : γ → ℝ) (c : ι → ℝ) (L₁ L₂ : ℝ),
            (∀ k ∈ rows, c k ∈ Icc 0 T) →
            SmoothRows (columnWindow A) 40 rows cols₁ b₁ y₁ L₁ →
            SmoothRows (columnWindow A) 40 rows cols₂ b₂ y₂ L₂ →
            (∑ k ∈ rows, ‖∑ n₁ ∈ cols₁, ∑ n₂ ∈ cols₂,
              b₁ k n₁ * b₂ k n₂ * kernelValue radial v W.val a (c k) (join (y₁ n₁) (y₂ n₂))‖)
              ≤ C * L₁ * L₂

/-- The truncated arithmetic parameters land in one fixed compact
parameter set. The bounds for the two ratios are the dyadic band bounds. -/
def parametersStatement : Prop :=
  ∀ (rBand fBand : CompactRatios) {C D R F qr qf qk : ℝ},
    0 < D → 0 < R → 0 < F →
    InCompactBand rBand R qr → InCompactBand fBand F qf →
    0 ≤ qk → qk ≤ SexticEnergy.Spec.rowCutoffValue C D R →
    qr * qf / (R * F) ∈ Icc (rBand.lower * fBand.lower) (rBand.upper * fBand.upper) ∧
      qk * qr ^ 2 / D ∈ Icc 0 (C * rBand.upper ^ 2)

end

end OrdinaryV89.SexticKernelSeparation.Spec
