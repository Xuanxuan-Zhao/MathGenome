import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ColumnSupport
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ColumnDerivatives
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CommonColumns
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ReduceZ

namespace ComplexShiftLimits.Companion.SupportApplicationSpec

open Set LocalUniformity.Eisenstein SeparationSpec
open ColumnSupportSpec (windowColumns)
open FirstPoissonGroupedSpec (columnPoint columnFactorValue dualImage independentColumnSum)
open SecondPoissonSpec (q multiplier kernel)
open scoped ContDiff

noncomputable section

/-- Separate the first Poisson sums simultaneously across the outer blocks.
The unit-test bound is a bound on the associated weighted positive squares. -/
def firstEstimate (I : CompactRatios) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3) (g : SchwartzMap ℂ ℂ)
    (m : ℕ) (K : ℝ) : Prop :=
  ∀ (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ) (B H L : ℝ)
    {ι : Type} (rows : Finset ι) (C t d f : ι → NonzeroIdeal)
    (h : ι → Integer) (weight : ι → ℝ) (T : ℝ),
    0 ≤ H → 0 < L →
    ContDiff ℝ ∞ W → Function.support W ⊆ Icc I.lower I.upper →
    0 ≤ B → HasCjBound (4 * m + 12) univ W B →
    (∀ i ∈ rows, 0 ≤ weight i) →
    let point i := columnPoint L (C i,t i)
    let p i := columnFactorValue ξ (C i) (t i) (d i) (dualImage (f i,h i))
    ∀ (columns : ι → Finset NonzeroIdeal),
    (∀ i ∈ rows, (↑(columns i) : Set NonzeroIdeal) =
      windowColumns S (point i) (I.lower / 2) (2 * I.upper)) →
    0 ≤ T →
    (∀ V : ℝ → ℂ, ContDiff ℝ ∞ V → tsupport V ⊆ Ioo (I.lower / 2) (2 * I.upper) →
      HasCjBound (2 * m + 4) univ V 1 →
      (∑ i ∈ rows, weight i * ‖columnSum (columns i) p (point i) V i‖ ^ 2) ≤ T) →
    (∑ i ∈ rows, weight i * ‖independentColumnSum S I ξ W g H L (C i) (t i)
      (d i) (f i) (h i)‖) ≤ K * B ^ 2 * T

/-- A block at the common dyadic scale X. The original upper cutoff depends on
the row and appears in the input sum. The unit-test hypothesis uses the full
enlarged column set, with the original multiplier. -/
def secondEstimate (I : CompactRatios) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3) (g : SchwartzMap ℂ ℂ)
    (m : ℕ) (K : ℝ) : Prop :=
  ∀ (ξ : FixedSpec.Character M hm) (U : ℝ → ℂ) (B cI totalScale F H L X : ℝ)
    {ι : Type} (rows : Finset ι) (r f' : ι → NonzeroIdeal) (k : ι → Integer)
    (weight : ι → ℝ) (T : ℝ),
    0 ≤ cI → 0 ≤ totalScale → 0 ≤ F → 0 < H → 0 < L → 0 < X →
    ContDiff ℝ ∞ U → Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper) →
    0 ≤ B → HasCjBound (2 * m + 4) univ U B →
    (∀ i ∈ rows, 0 ≤ weight i) →
    let X₀ i := L / (q (r i) * q (f' i))
    (∀ i ∈ rows, X / X₀ i ∈ Ico (1 : ℝ) 4) →
    let point n := q n / X
    let cols := windowColumns S point (I.lower / 16) (4 * I.upper)
    let p i := multiplier ξ (r i) (f' i) (k i)
    ∀ (columns : Finset NonzeroIdeal), (↑columns : Set NonzeroIdeal) = cols →
    0 ≤ T →
    (∀ V : ℝ → ℂ, ContDiff ℝ ∞ V → tsupport V ⊆ Ioo (I.lower / 16) (4 * I.upper) →
      HasCjBound m univ V 1 →
      (∑ i ∈ rows, weight i * ‖columnSum columns p point V i‖ ^ 2) ≤ T) →
    (∑ i ∈ rows, weight i *
      ‖∑ᶠ n₁ : RowsSpec.columnIndices S (2 * I.upper * X₀ i) (fun _ => True),
        ∑ᶠ n₂ : RowsSpec.columnIndices S (2 * I.upper * X₀ i) (fun _ => True),
        p i n₁.val * star (p i n₂.val) *
          kernel g U cI totalScale F H L (r i) (k i) (q n₁.val / X₀ i) (q n₂.val / X₀ i)‖)
        ≤ K * B ^ 2 * T

/-- Both separations are uniform over the same finite family. The modulus is
chosen before the varying test functions, row data and scales. -/
def estimatesStatement : Prop :=
  ∀ (I : CompactRatios) (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
    ValidExclusions moduli S → FixedSpec.AdmissibleModulus moduli S M →
    Finite (FixedSpec.Character M hm) ∧
    ∀ (Φ : ℝ → ℝ) (g : SchwartzMap ℂ ℂ) (CΦ : ℝ),
      FirstPoissonSpec.BandlimitedMajorant Φ g CΦ →
      ∀ m : ℕ, ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
        firstEstimate I S M hm g m K₁ ∧ secondEstimate I S M hm g m K₂

/-- Both enlarged windows have finite column sets at every positive scale. -/
def finiteColumnsStatement : Prop :=
  ∀ (S : Set (Ideal Integer)) (l u X : ℝ), 0 < X →
    (windowColumns S (fun n => q n / X) l u).Finite

/-- The normalized energies of all admissible shorter rows, taken with the
same modulus as the separated sums, are bounded by the single NT-LU supremum. -/
def shorterEnergyStatement : Prop :=
  ∀ (I : CompactRatios) (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
    ValidExclusions moduli S → FixedSpec.AdmissibleModulus moduli S M →
    ∀ (m : ℕ) (H L F totalScale : ℝ), 0 ≤ H → 1 ≤ L → 1 ≤ F → 1 ≤ totalScale →
    ∀ (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ) (H' X' F' : ℝ),
      ReduceZSpec.ShorterParameters H L F totalScale H' X' F' →
      RowsSpec.smoothSupported (ReduceZSpec.shorterWindow I) W →
      HasCjBound m univ W 1 →
      RowsSpec.energyValue S ξ W (ReduceZSpec.shorterWindow I).upper H' X' F' / (X' * F') ≤
        ReduceZSpec.shorterSupremumValue (M := M) (hm := hm) I S m H L F totalScale

end
end ComplexShiftLimits.Companion.SupportApplicationSpec
