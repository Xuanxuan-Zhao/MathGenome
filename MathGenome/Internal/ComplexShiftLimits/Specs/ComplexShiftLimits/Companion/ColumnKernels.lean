import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSecondPoisson

namespace ComplexShiftLimits.Companion.ColumnKernelsSpec

open LocalUniformity.Eisenstein
open SeparationSpec (Joint Window join)
open Set

noncomputable section

def firstKernelType := SchwartzMap ℂ ℂ → (ℝ → ℂ) → ℝ → Joint ℝ ℝ → ℂ

/-- Appendix B's first kernel, with `(z₁z₂)⁻¹/²` written using the
positive square root. In the application `W` is smooth and supported in
`[u,v]`, and `f` is the Schwartz function of a `BandlimitedMajorant`. -/
def firstKernelValue : firstKernelType := fun f W A z =>
  if 0 < z.fst ∧ 0 < z.snd then
    W z.fst * star (W z.snd) * (((Real.sqrt (z.fst * z.snd))⁻¹ : ℝ) : ℂ) *
      RadialSpec.profile (fourier f) (A / (z.fst * z.snd))
  else 0

def secondKernelType := SchwartzMap ℂ ℂ → (ℝ → ℂ) → ℝ → ℝ → Joint ℝ ℝ → ℂ

/-- Appendix B's second kernel, in coordinates normalized by `X'`.
Here `normalizedTest` is the upstream `U₀`. In the application `U` is
smooth and supported in `[u/2,2v]`, with `1 ≤ λ < 4`. -/
def secondKernelValue : secondKernelType := fun f U A scale w =>
  if 0 < w.fst ∧ 0 < w.snd then
    SecondPoissonSpec.normalizedTest U (scale * w.fst) *
      star (SecondPoissonSpec.normalizedTest U (scale * w.snd)) *
      RadialSpec.profile (fourier f) (A / (scale ^ 2 * w.fst * w.snd))
  else 0

def windowType := CompactRatios → Window ℝ

/-- Common tests use `SeparationSpec.SmoothRows` with this window. Its open
range is the interior of the first periodic expansion interval. -/
def firstWindowValue : windowType := fun R =>
  { core := Icc R.lower R.upper
    outer := Ioo (R.lower / 2) (2 * R.upper)
    compact_core := isCompact_Icc
    open_outer := isOpen_Ioo
    core_subset := Icc_subset_Ioo (by linarith [R.lower_pos])
      (by linarith [R.lower_pos, R.lower_le_upper]) }

/-- The second common-test window contains all rescaled supports for
`1 ≤ X'/X'₀ < 4`. -/
def secondWindowValue : windowType := fun R =>
  { core := Icc (R.lower / 8) (2 * R.upper)
    outer := Ioo (R.lower / 16) (4 * R.upper)
    compact_core := isCompact_Icc
    open_outer := isOpen_Ioo
    core_subset := Icc_subset_Ioo (by linarith [R.lower_pos])
      (by linarith [R.lower_pos, R.lower_le_upper]) }

/-- The test and profile factor at the original ideal-norm coordinates in
`FirstPoissonGroupedSpec.independentColumnSum`. -/
def firstKernelAtColumnsStatement : Prop :=
  ∀ (f : SchwartzMap ℂ ℂ) (W : ℝ → ℂ) (H L : ℝ)
    (C t d x₁ x₂ : NonzeroIdeal) (h : Integer), 0 < L →
    let z₁ := FirstPoissonGroupedSpec.columnPoint L (C, t) x₁
    let z₂ := FirstPoissonGroupedSpec.columnPoint L (C, t) x₂
    let A := FirstPoissonGroupedSpec.rowParameter H L C d h
    firstKernelValue f W A (join z₁ z₂) =
      W z₁ * star (W z₂) * FirstPoissonGroupedSpec.poissonKernel f A (join z₁ z₂)

/-- Rescaling the ideal-norm coordinates in the inner sum of
`SecondPoissonRegroupSpec.transformedSum` preserves the test and profile factor.
There `X₀ = L / (q r * q f')`. -/
def secondKernelAtColumnsStatement : Prop :=
  ∀ (f : SchwartzMap ℂ ℂ) (U : ℝ → ℂ) (cI totalScale F H L X X₀ : ℝ)
    (r n₁ n₂ : NonzeroIdeal) (k : Integer), 0 < X → 0 < X₀ →
    let q := SecondPoissonSpec.q
    let A := cI * totalScale * F * SecondPoissonSpec.qElement k * q r ^ 2 / (H * L)
    secondKernelValue f U A (X / X₀) (join (q n₁ / X) (q n₂ / X)) =
      SecondPoissonSpec.kernel f U cI totalScale F H L r k (q n₁ / X₀) (q n₂ / X₀)

end

end ComplexShiftLimits.Companion.ColumnKernelsSpec
