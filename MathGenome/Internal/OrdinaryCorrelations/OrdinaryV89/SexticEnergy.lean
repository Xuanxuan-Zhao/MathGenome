import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticEnergy
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticInverseSeries
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SexticRows

namespace OrdinaryV89.SexticEnergy

open LocalUniformity.Eisenstein
open LocalUniformity.Eisenstein.CompletedSpec

noncomputable section

abbrev Weight : Spec.weightType := Spec.weightValue

def WeightBounds : Spec.weightBoundsType := Spec.weightBoundsValue

/-- The Möbius sum at a lattice point, including zero. -/
def idealSum : Spec.idealSumType := fun ψ v W D z =>
  ∑' n : SquarefreeGoodIdeal (SexticInverseSeries.excludedIdeals ψ),
    let qn := idealNorm n.val.val
    (idealMobius n.val.val : ℂ) * characterSequence ψ qn *
      LocalUniformity.archimedeanTwist v qn * star (sexticSymbol n.val.val z) *
        W.val ((qn : ℝ) / D.val)

/-- The radial weighted second moment of the Möbius sum. -/
def energy : Spec.energyType := fun ψ v W Φ D =>
  ∑' z : Integer, Φ (normSquared (embedding z) / D.val) * ‖idealSum ψ v W D z‖ ^ 2

def InRange : Spec.rangeType := Spec.rangeValue

def rowCutoff : Spec.rowCutoffType := Spec.rowCutoffValue

def IsCutoffConstant : Spec.cutoffConstantType := Spec.cutoffConstantValue

/-- The (P) row at a positive scale with the additional coprimality restriction. -/
def restrictedRow : Spec.restrictedRowType := fun {_ _} data ξ k r f {_} V X =>
  ∑' n : SquarefreeGoodIdeal _,
    if CoeffSpec.Coprime n.val.val r.val.val then
      SexticRows.pSummand data ξ k f.val V X n
    else 0

/-- The transformed radial weight vanishes above the row cutoff on the two
column supports. Here `qr` and `qk` are the squared norms of `r` and `k`. -/
theorem fourierProfile_eq_zero_above_rowCutoff
    {Φ : ℝ → ℝ} {radial : SchwartzMap ℂ ℂ} {CΦ C D R qr qk x₁ x₂ : ℝ}
    {rBand : CompactRatios}
    (hΦ : SexticIdeals.Spec.majorantValue Φ radial CΦ)
    (hC : IsCutoffConstant rBand CΦ C)
    (hD : 0 < D) (hR : 0 < R)
    (hr : rBand.lower * R ≤ qr) (hk : 0 ≤ qk)
    (hx₁ : x₁ ∈ Set.Icc (1 / 2 : ℝ) 2) (hx₂ : x₂ ∈ Set.Icc (1 / 2 : ℝ) 2)
    (hCut : rowCutoff C D R < qk) :
    RadialSpec.profile (fourier radial) (qk * qr ^ 2 / (D * (x₁ * x₂))) = 0 := by
  have hx₁pos : 0 < x₁ := lt_of_lt_of_le (by norm_num) hx₁.1
  have hx₂pos : 0 < x₂ := lt_of_lt_of_le (by norm_num) hx₂.1
  have hden : 0 < D * (x₁ * x₂) := mul_pos hD (mul_pos hx₁pos hx₂pos)
  by_contra hNonzero
  have hSupport : qk * qr ^ 2 / (D * (x₁ * x₂)) ∈
      Function.support (RadialSpec.profile (fourier radial)) := hNonzero
  have harg : qk * qr ^ 2 / (D * (x₁ * x₂)) ≤ CΦ :=
    (hΦ.2.2.2.2.2 ⟨div_nonneg (mul_nonneg hk (sq_nonneg _)) hden.le,
      subset_tsupport _ hSupport⟩).2
  have hproduct : x₁ * x₂ ≤ 4 := by
    calc
      x₁ * x₂ ≤ (2 : ℝ) * 2 := mul_le_mul hx₁.2 hx₂.2 hx₂pos.le (by norm_num)
      _ = 4 := by norm_num
  apply (not_le_of_gt hCut)
  change qk ≤ C * (D / R ^ 2)
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos hR _)).2
  apply le_of_mul_le_mul_right _ (pow_pos rBand.lower_pos 2)
  calc
    (qk * R ^ 2) * rBand.lower ^ 2 = qk * (rBand.lower * R) ^ 2 := by ring
    _ ≤ qk * qr ^ 2 :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg rBand.lower_pos.le hR.le) hr 2) hk
    _ ≤ CΦ * (D * (x₁ * x₂)) := (div_le_iff₀ hden).1 harg
    _ ≤ CΦ * (D * 4) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hproduct hD.le) hΦ.1.le
    _ = (4 * CΦ) * D := by ring
    _ ≤ (C * rBand.lower ^ 2) * D := mul_le_mul_of_nonneg_right hC hD.le
    _ = (C * D) * rBand.lower ^ 2 := by ring

end

end OrdinaryV89.SexticEnergy
