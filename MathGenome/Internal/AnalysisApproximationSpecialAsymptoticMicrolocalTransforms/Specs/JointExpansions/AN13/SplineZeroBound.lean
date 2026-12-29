import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.SplineBlocks
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C05_KNOT_INSERTION

noncomputable section
namespace JointExpansions.AN13.KnotData
open Set
variable (d : KnotData)

def blockCoeff (c : Fin d.n → ℝ) (l r : Fin d.n) (i : ℕ) : ℝ :=
  if h : i < d.n then if l.val ≤ i ∧ i ≤ r.val then c ⟨i,h⟩ else 0 else 0

def blockDerivative (c : Fin d.n → ℝ) (l r : Fin d.n) (i : ℕ) : ℝ :=
  d.p * (d.blockCoeff c l r i - (if i = 0 then 0 else d.blockCoeff c l r (i-1))) /
    (knot d.knots (i+d.p) - knot d.knots i)

def splineZeroBoundSpec : Prop :=
  ∀ (d : KnotData), 1 ≤ d.p → ∀ (c : Fin d.n → ℝ) (l r : Fin d.n), l ≤ r →
    let u := d.supportLeft l
    let v := d.supportRight r
    Ioo u v ⊆ d.activeUnion c →
    (∀ i, c i ≠ 0 → ((d.openSupport i ∩ Ioo u v).Nonempty ↔ l ≤ i ∧ i ≤ r)) →
    ∀ f : ℝ → ℝ, ContinuousOn f (Icc u v) → EqOn f (d.splineSum c) (Ioo u v) →
    let b₀ : ℕ := (if f u = 0 then 1 else 0) + (if f v = 0 then 1 else 0)
    ((Finset.range (d.n+1)).filter (fun i => d.blockDerivative c l r i ≠ 0)).card ≤
      r.val - l.val + b₀ ∧
    ∀ Z : Finset ℝ, (∀ x ∈ Z, x ∈ Ioo u v ∧ d.splineSum c x = 0) →
      Z.card ≤ r.val - l.val

end JointExpansions.AN13.KnotData
