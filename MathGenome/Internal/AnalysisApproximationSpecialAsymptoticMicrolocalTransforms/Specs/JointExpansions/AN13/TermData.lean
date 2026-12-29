import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Best
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section

namespace Specs.JointExpansions.AN13

universe u v w

variable {ι : Type u} {𝕂 : Type v} {H : Type w} [RCLike 𝕂]
  [NormedAddCommGroup H] [InnerProductSpace 𝕂 H]

/-- The definitions work without a choice of enumeration of the basis. -/
def termSet (b : HilbertBasis ι 𝕂 H) (n : ℕ) : Set H :=
  {g | ∃ s : Finset ι, s.card ≤ n ∧ g ∈ Submodule.span 𝕂 (b '' (s : Set ι))}

def termError (b : HilbertBasis ι 𝕂 H) (n : ℕ) (f : H) : ℝ :=
  Metric.infDist f (termSet b n)

def coeffModulus (b : HilbertBasis ι 𝕂 H) (f : H) (i : ι) : ℝ :=
  ‖b.repr f i‖

/-- Rank one is the largest. The unused slot zero is set to zero.
Matching indices individually counts ties and also works for empty support. -/
def IsCoeffRearrangement (b : HilbertBasis ι 𝕂 H) (f : H) (c : ℕ → ℝ) : Prop :=
  c 0 = 0 ∧ (∀ m, 0 ≤ c m) ∧ AntitoneOn c (Set.Ici 1) ∧
    ∃ e : {m // 0 < c m} ≃ {i // 0 < coeffModulus b f i},
      ∀ m, c m.val = coeffModulus b f (e m).val

def termSetType :=
  ∀ {ι : Type u} {𝕂 : Type v} {H : Type w} [RCLike 𝕂]
    [NormedAddCommGroup H] [InnerProductSpace 𝕂 H], HilbertBasis ι 𝕂 H → ℕ → Set H

def termErrorType :=
  ∀ {ι : Type u} {𝕂 : Type v} {H : Type w} [RCLike 𝕂]
    [NormedAddCommGroup H] [InnerProductSpace 𝕂 H], HilbertBasis ι 𝕂 H → ℕ → H → ℝ

def coeffModulusType :=
  ∀ {ι : Type u} {𝕂 : Type v} {H : Type w} [RCLike 𝕂]
    [NormedAddCommGroup H] [InnerProductSpace 𝕂 H], HilbertBasis ι 𝕂 H → H → ι → ℝ

def IsCoeffRearrangementType :=
  ∀ {ι : Type u} {𝕂 : Type v} {H : Type w} [RCLike 𝕂]
    [NormedAddCommGroup H] [InnerProductSpace 𝕂 H], HilbertBasis ι 𝕂 H → H → (ℕ → ℝ) → Prop

end Specs.JointExpansions.AN13
