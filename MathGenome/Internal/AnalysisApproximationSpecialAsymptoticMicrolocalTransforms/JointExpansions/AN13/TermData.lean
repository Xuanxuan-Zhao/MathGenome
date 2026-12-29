import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.TermData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Best

noncomputable section

namespace JointExpansions.AN13

universe u v w

variable {ι : Type u} {𝕂 : Type v} {H : Type w} [RCLike 𝕂]
  [NormedAddCommGroup H] [InnerProductSpace 𝕂 H]

/-- The set Vₙ of approximants on at most n basis vectors with free coefficients. -/
def termSet (b : HilbertBasis ι 𝕂 H) (n : ℕ) : Set H :=
  Specs.JointExpansions.AN13.termSet b n

/-- Best n-term error Tₙ. -/
def termError (b : HilbertBasis ι 𝕂 H) (n : ℕ) (f : H) : ℝ :=
  Metric.infDist f (termSet b n)

/-- Absolute value of the Hilbert coordinate, including any constant basis vector. -/
def coeffModulus (b : HilbertBasis ι 𝕂 H) (f : H) (i : ι) : ℝ :=
  Specs.JointExpansions.AN13.coeffModulus b f i

/-- The one-based decreasing rearrangement with multiplicity and zero padding. -/
def IsCoeffRearrangement (b : HilbertBasis ι 𝕂 H) (f : H) (c : ℕ → ℝ) : Prop :=
  Specs.JointExpansions.AN13.IsCoeffRearrangement b f c

theorem zero_mem_termSet (b : HilbertBasis ι 𝕂 H) (n : ℕ) :
    (0 : H) ∈ termSet b n :=
  ⟨∅, Nat.zero_le _, Submodule.zero_mem _⟩

theorem IsCoeffRearrangement.zero_of_le {b : HilbertBasis ι 𝕂 H} {f : H}
    {c : ℕ → ℝ} (hc : IsCoeffRearrangement b f c) {m k : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ k) (hz : c m = 0) : c k = 0 :=
  le_antisymm ((hc.2.2.1 hm (hm.trans hmk) hmk).trans_eq hz) (hc.2.1 k)

end JointExpansions.AN13
