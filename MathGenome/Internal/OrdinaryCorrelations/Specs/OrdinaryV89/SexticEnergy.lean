import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticInverseSeries
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticRows

/-! The test, energy and restricted row of Appendix B, paper.tex 6128–6143
and 6551–6617. -/

namespace OrdinaryV89.SexticEnergy.Spec

open LocalUniformity.Eisenstein
open LocalUniformity.Eisenstein.CompletedSpec

noncomputable section

def testInterval : CompactRatios where
  lower := 1 / 2
  upper := 2
  lower_pos := by norm_num
  lower_le_upper := by norm_num

abbrev weightType := Type

/-- The smooth weight in the ideal sum is supported on `[1/2, 2]`. -/
abbrev weightValue : weightType := Test testInterval

abbrev weightBoundsType := (ℕ → ℝ) → weightValue → Prop

/-- The bounds are fixed across the moving scales and include the order-zero bound. -/
def weightBoundsValue : weightBoundsType :=
  fun B W => ∀ j : ℕ, HasCjBound j Set.univ W.val (B j)

abbrev idealSumType :=
  ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ → weightValue →
    PositiveScale → Integer → ℂ

/-- The value `V(z)` from the squarefree Möbius columns. -/
def idealSumValue : idealSumType := fun ψ v W D z =>
  ∑' n : SquarefreeGoodIdeal (SexticInverseSeriesSpec.excludedIdeals ψ),
    let qn := idealNorm n.val.val
    (idealMobius n.val.val : ℂ) * characterSequence ψ qn *
      LocalUniformity.archimedeanTwist v qn * star (sexticSymbol n.val.val z) *
        W.val ((qn : ℝ) / D.val)

abbrev energyType :=
  ∀ {q : ℕ} [NeZero q], DirichletCharacter ℂ q → ℝ → weightValue →
    (ℝ → ℝ) → PositiveScale → ℝ

/-- The squared sum weighted by the fixed radial majorant
(`SexticIdeals.Spec.majorantValue`). The indexing includes the zero lattice point. -/
def energyValue : energyType := fun ψ v W Φ D =>
  ∑' z : Integer, Φ (normSquared (embedding z) / D.val) * ‖idealSumValue ψ v W D z‖ ^ 2

abbrev rangeType := ∀ {S : Set (Ideal Integer)},
  CompactRatios → CompactRatios → SquarefreeGoodIdeal S → SquarefreeGoodIdeal S →
    ℝ → ℝ → ℝ → Prop

/-- The compact comparison ranges for `q_r/R` and `q_f/F` are fixed. -/
def rangeValue : rangeType := fun rBand fBand r f D R F =>
  2 ≤ D ∧ 1 ≤ R ∧ 1 ≤ F ∧ CoeffSpec.Coprime r.val.val f.val.val ∧
    InCompactBand rBand R (idealNorm r.val.val : ℝ) ∧
    InCompactBand fBand F (idealNorm f.val.val : ℝ)

abbrev rowCutoffType := ℝ → ℝ → ℝ → ℝ

/-- The row cutoff `H = C D / R²`. The other scales are the existing
`SexticRows.Spec.xValue` and `SexticRows.Spec.sigmaValue`. -/
def rowCutoffValue : rowCutoffType := fun C D R => C * (D / R ^ 2)

abbrev cutoffConstantType := CompactRatios → ℝ → ℝ → Prop

/-- A sufficient fixed choice of `C` from the Fourier support radius in squared
norm and the lower endpoint of the comparison range for `q_r/R`. -/
def cutoffConstantValue : cutoffConstantType :=
  fun rBand CΦ C => 4 * CΦ ≤ C * rBand.lower ^ 2

abbrev restrictedRowType :=
  ∀ {moduli S} (data : ResidueData moduli S), ResidueCharacter data →
    NonzeroElement → SquarefreeGoodIdeal S → SquarefreeGoodIdeal S →
    ∀ {I : CompactRatios}, Test I → PositiveScale → ℂ

/-- The row `P(X;k)` restricted to columns coprime to `r`. The arguments
after the row index are `r`, then `f`. -/
def restrictedRowValue : restrictedRowType := fun {_ _} data ξ k r f {_} V X =>
  ∑' n : SquarefreeGoodIdeal _,
    if CoeffSpec.Coprime n.val.val r.val.val then
      CoeffSpec.aValue n.val.val * SexticRows.Spec.psiValue data ξ k f.val n.val *
        V.val ((idealNorm n.val.val : ℝ) / X.val) / (Real.sqrt (idealNorm n.val.val : ℝ) : ℂ)
    else 0

end

end OrdinaryV89.SexticEnergy.Spec
