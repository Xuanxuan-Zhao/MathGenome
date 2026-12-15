import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KModels

set_option autoImplicit false

noncomputable section

namespace Specs.Geo05.KChord

def chordType : Type := ℝ → ℝ → ℝ → ℝ

/-- The cone chord for nonnegative radii and an angle in `[0, π]`.
The square-root formula gives a total real-valued extension. -/
def chordValue : chordType :=
  Specs.Geo05.KModels.oppositeLengthValue 0

def chordFormulaType : Prop :=
  ∀ r s θ : ℝ, chordValue r s θ = Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ)

def chordSqType : Prop :=
  ∀ r s θ : ℝ, 0 ≤ r → 0 ≤ s →
    chordValue r s θ ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ

def chordZeroLeftType : Prop :=
  ∀ s θ : ℝ, 0 ≤ s → chordValue 0 s θ = s

def chordZeroRightType : Prop :=
  ∀ r θ : ℝ, 0 ≤ r → chordValue r 0 θ = r

end Specs.Geo05.KChord
