import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GreenData
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic

noncomputable section
open MeasureTheory
namespace JointExpansions.AN19

/-- The Hilbert–Schmidt bound is expressed on arbitrary finite orthonormal
systems. The linear realization thus also transfers kernel analyticity
to analyticity in Hilbert–Schmidt norm. -/
def Expected.restrictedKernel : Prop :=
  ∀ (B : Set (E 3)), MeasurableSet B → Bornology.IsBounded B →
    let μ := (volume : Measure (E 3)).restrict B
    let H := Lp ℂ 2 (μ.prod μ)
    ∃ (g : ℂ → H) (T : H →L[ℂ] (restrictedL2 B →L[ℂ] restrictedL2 B)),
      AnalyticOnNhd ℂ g Set.univ ∧
      (∀ k, ⇑(g k) =ᵐ[μ.prod μ] fun p => greenKernel k (p.1 - p.2)) ∧
      (∀ u : H, ∀ n : ℕ, ∀ e : Fin n → restrictedL2 B, Orthonormal ℂ e →
        ∑ i, ‖T u (e i)‖ ^ 2 ≤ ‖u‖ ^ 2) ∧
      (∀ k, isRestrictedGreen B k (T (g k))) ∧
      (∀ k, IsCompactOperator (T (g k))) ∧
      AnalyticOnNhd ℂ (fun k => T (g k)) Set.univ

end JointExpansions.AN19
