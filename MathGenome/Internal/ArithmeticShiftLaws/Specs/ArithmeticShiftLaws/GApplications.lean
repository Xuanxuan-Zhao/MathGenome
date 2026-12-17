import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ColumnSupport
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ReduceZ

namespace ArithmeticShiftLaws.GApplicationsSpec

open Set LocalUniformity.Eisenstein ComplexShiftLimits.Companion
open ColumnSupportSpec (windowColumns)
open FirstPoissonGroupedSpec (columnPoint columnFactorValue dualImage independentColumnSum)
open SecondPoissonSpec (q multiplier kernel)
open scoped BigOperators ContDiff

noncomputable section

/-- A single column sum on the full good squarefree window, evaluated at a common test. -/
def testSum (S : Set (Ideal Integer)) (point : NonzeroIdeal → ℝ) (a b : ℝ)
    (p : NonzeroIdeal → ℂ) (V : ℝ → ℂ) : ℂ :=
  ∑ᶠ n : windowColumns S point a b, p n.val * V (point n.val)

/-- The weighted first separation, with original double sums on the left. -/
def firstEstimate (I : CompactRatios) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3) (g : SchwartzMap ℂ ℂ)
    (m : ℕ) (K : ℝ) : Prop :=
  ∀ (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ) (B H L : ℝ)
    {ι : Type} (rows : Finset ι) (C t d f : ι → NonzeroIdeal) (h : ι → Integer)
    (weight : ι → ℝ) (T : ℝ),
    0 ≤ H → 0 < L →
    RowsSpec.smoothSupported I W → 0 ≤ B → HasCjBound (4 * m + 12) univ W B →
    (∀ i ∈ rows, 0 ≤ weight i) → 0 ≤ T →
    (∀ V : ℝ → ℂ, ContDiff ℝ ∞ V → tsupport V ⊆ Ioo (I.lower / 2) (2 * I.upper) →
      HasCjBound (2 * m + 4) univ V 1 →
      (∑ i ∈ rows, weight i * ‖testSum S (columnPoint L (C i, t i))
        (I.lower / 2) (2 * I.upper)
        (columnFactorValue ξ (C i) (t i) (d i) (dualImage (f i, h i))) V‖ ^ 2) ≤ T) →
    (∑ i ∈ rows, weight i * ‖independentColumnSum S I ξ W g H L
      (C i) (t i) (d i) (f i) (h i)‖) ≤ K * B ^ 2 * T

/-- The weighted second separation. The original double sum is at the row's scale
X₀. The common test is evaluated at X on the enlarged columns. -/
def secondEstimate (I : CompactRatios) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3) (g : SchwartzMap ℂ ℂ)
    (m : ℕ) (K : ℝ) : Prop :=
  ∀ (ξ : FixedSpec.Character M hm) (U : ℝ → ℂ) (B cI totalScale F H L X : ℝ)
    {ι : Type} (rows : Finset ι) (r f' : ι → NonzeroIdeal) (k : ι → Integer)
    (weight : ι → ℝ) (T : ℝ),
    0 ≤ cI → 0 ≤ totalScale → 0 ≤ F → 0 < H → 0 < L → 0 < X →
    ContDiff ℝ ∞ U → Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper) →
    0 ≤ B → HasCjBound (2 * m + 4) univ U B →
    (∀ i ∈ rows, 0 ≤ weight i) → 0 ≤ T →
    let X₀ i := L / (q (r i) * q (f' i))
    (∀ i ∈ rows, X / X₀ i ∈ Ico (1 : ℝ) 4) →
    let p i := multiplier ξ (r i) (f' i) (k i)
    (∀ V : ℝ → ℂ, ContDiff ℝ ∞ V → tsupport V ⊆ Ioo (I.lower / 16) (4 * I.upper) →
      HasCjBound m univ V 1 →
      (∑ i ∈ rows, weight i * ‖testSum S (fun n => q n / X)
        (I.lower / 16) (4 * I.upper) (p i) V‖ ^ 2) ≤ T) →
    (∑ i ∈ rows, weight i *
      ‖∑ᶠ n₁ : RowsSpec.columnIndices S (2 * I.upper * X₀ i) (fun _ => True),
        ∑ᶠ n₂ : RowsSpec.columnIndices S (2 * I.upper * X₀ i) (fun _ => True),
        p i n₁.val * star (p i n₂.val) *
          kernel g U cI totalScale F H L (r i) (k i) (q n₁.val / X₀ i) (q n₂.val / X₀ i)‖)
      ≤ K * B ^ 2 * T

/-- The same fixed character family enters the supremum for every admissible
shorter set of lengths. -/
def shorterEnergy (I : CompactRatios) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3) : Prop :=
  ∀ (m : ℕ) (H L F totalScale : ℝ), 0 ≤ H → 1 ≤ L → 1 ≤ F → 1 ≤ totalScale →
    ∀ (ξ : FixedSpec.Character M hm) (W : ℝ → ℂ) (H' X' F' : ℝ),
      ReduceZSpec.ShorterParameters H L F totalScale H' X' F' →
      RowsSpec.smoothSupported (ReduceZSpec.shorterWindow I) W →
      HasCjBound m univ W 1 →
      RowsSpec.energyValue S ξ W (ReduceZSpec.shorterWindow I).upper H' X' F' / (X' * F') ≤
        ReduceZSpec.shorterSupremumValue (M := M) (hm := hm) I S m H L F totalScale

def applications (I : CompactRatios) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3) : Prop :=
  Finite (FixedSpec.Character M hm) ∧
    (∀ (Φ : ℝ → ℝ) (g : SchwartzMap ℂ ℂ) (CΦ : ℝ),
      FirstPoissonSpec.BandlimitedMajorant Φ g CΦ →
      ∀ m : ℕ, ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
        firstEstimate I S M hm g m K₁ ∧ secondEstimate I S M hm g m K₂) ∧
    shorterEnergy I S M hm

def applicationsForModulusStatement : Prop :=
  ∀ (I : CompactRatios) (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
    ValidExclusions moduli S → FixedSpec.AdmissibleModulus moduli S M →
    applications I S M hm

/-- Choose the modulus before the windows, tests, characters, and row data. -/
def fixedModulusApplicationsStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)),
    ValidExclusions moduli S →
    ∃ (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
      FixedSpec.AdmissibleModulus moduli S M ∧ ∀ I : CompactRatios, applications I S M hm

end

end ArithmeticShiftLaws.GApplicationsSpec
