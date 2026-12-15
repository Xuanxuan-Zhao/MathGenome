import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FormsDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrbitDefs
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.Pseudo.Pi

open Filter
open scoped BigOperators NNReal Topology

namespace OrdinaryV89

noncomputable section

/-- Condition (J) uses piecewise orthogonality for each fixed affine product,
including families of arity one. -/
def J.{u} (b : ArithmeticSequence) : Prop :=
  ∀ (k : ℕ) (F : MixedAffineFamily b k),
    M.{u} (fun n => affineProduct F.forms F.factors (n : ℤ))

/-- The sets of test words, indexed by word length. -/
abbrev WordFamily := (m : ℕ) → Set (BlockIndex m → ℂ)

/-- At each positive radius the log of the covering number is (o(m)).
The finite product metric on the words is the sup metric. -/
def LowCoveringGrowth (W : WordFamily) : Prop :=
  ∀ δ : ℝ≥0, 0 < δ →
    (∀ m : ℕ, Metric.coveringNumber δ (W m) ≠ ⊤) ∧
    Tendsto (fun m : ℕ =>
      Real.log ((Metric.coveringNumber δ (W m)).toNat : ℝ) / (m : ℝ))
      atTop (𝓝 0)

/-- Correlation with a word of length (m) starting at (n). -/
def wordCorrelation (B : ArithmeticSequence) {m : ℕ} (n : ℕ)
    (w : BlockIndex m → ℂ) : ℂ :=
  (∑ t : BlockIndex m, B (n + t.val) * w t) / (m : ℂ)

/-- The ordinary prefix mean of the largest correlation magnitudes. -/
def wordPrefixAverage (B : ArithmeticSequence) {m : ℕ}
    (W : Set (BlockIndex m → ℂ)) (P : ℕ) : ℝ :=
  (∑ n ∈ LocalUniformity.initialSegment P,
    ⨆ w : W, ‖wordCorrelation B n w.val‖) / (P : ℝ)

/-- The word test for a single sequence (B). The prefix limsup is taken
at fixed word length before the limit in word length. -/
def WordCancellation (B : ArithmeticSequence) : Prop :=
  ∀ W : WordFamily,
    (∀ m, (W m).Nonempty) →
    (∀ m (w : BlockIndex m → ℂ), w ∈ W m → ∀ t, w t ∈ K) →
    LowCoveringGrowth W →
    Tendsto (fun m : ℕ => Filter.limsup (wordPrefixAverage B (W m)) atTop)
      atTop (𝓝 0)

/-- Condition (N) tests each fixed affine product, including a single factor. -/
def N (b : ArithmeticSequence) : Prop :=
  ∀ (k : ℕ) (F : MixedAffineFamily b k),
    WordCancellation (fun n => affineProduct F.forms F.factors (n : ℤ))

namespace ProductDefsSpec

def jType := ArithmeticSequence → Prop
def wordFamilyType := Type
def lowCoveringGrowthType := WordFamily → Prop
def wordCorrelationType :=
  ArithmeticSequence → ∀ {m : ℕ}, ℕ → (BlockIndex m → ℂ) → ℂ
def wordPrefixAverageType :=
  ArithmeticSequence → ∀ {m : ℕ}, Set (BlockIndex m → ℂ) → ℕ → ℝ
def wordCancellationType := ArithmeticSequence → Prop
def nType := ArithmeticSequence → Prop

def affineProductOneBoundedStatement : Prop :=
  ∀ {k : ℕ} {b : ArithmeticSequence} (F : MixedAffineFamily b k) (n : ℤ),
    ‖affineProduct F.forms F.factors n‖ ≤ 1

def wordPrefixAverageMemIccStatement : Prop :=
  ∀ (B : ArithmeticSequence), OneBounded B →
    ∀ {m : ℕ} (W : Set (BlockIndex m → ℂ)),
      (∀ w ∈ W, ∀ t, w t ∈ K) →
      ∀ P : ℕ, wordPrefixAverage B W P ∈ Set.Icc (0 : ℝ) 1

end ProductDefsSpec

end
end OrdinaryV89
