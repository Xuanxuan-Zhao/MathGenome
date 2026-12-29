import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.WeightedRadonData
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped ComplexConjugate
namespace JointExpansions.AN16.WeightedAdjoint
variable {n : ℕ}

abbrev Obj (n : ℕ) := Lp ℂ 2 (weightedObjectMeasure n)
abbrev Data (n : ℕ) := Lp ℂ 2 (weightedDataMeasure n)

def back (w : RadonWeight n) (g : Direction n × ℝ → ℂ) (x : E n) :=
  ∫ v : Direction n, conj (w.val v (dot x v.val) x) * g (v, dot x v.val) ∂surfaceMeasure n

/-- The delta in z uses induced volume at offset x · v, since v is unit. -/
def slice (w : RadonWeight n) (φ : E n × E n → ℂ) (x : E n) :=
  back w (Function.uncurry (weightedRadon w (fun z => φ (x,z)))) x

def realizes (w : RadonWeight n) (T : Obj n →L[ℂ] Data n) : Prop :=
  (∀ (f : E n → ℂ) (hf : MemLp f 2 (weightedObjectMeasure n)),
    ⇑(T (hf.toLp f)) =ᵐ[weightedDataMeasure n] Function.uncurry (weightedRadon w f)) ∧
  (∀ (g : Direction n × ℝ → ℂ) (hg : MemLp g 2 (weightedDataMeasure n)),
    ⇑(T.adjoint (hg.toLp g)) =ᵐ[weightedObjectMeasure n] back w g)

/-- Compactly supported order-zero kernel, acting even on continuous tests.
The estimate on K × K implies proper support for both projections. -/
def normal (w : RadonWeight n) (T : Obj n →L[ℂ] Data n) : Prop :=
  ∃ (K : Set (E n)) (M : ℝ) (L : C(E n × E n, ℂ) →ₗ[ℂ] ℂ),
    IsCompact K ∧ 0 ≤ M ∧
    (∀ φ : C(E n × E n, ℂ), Integrable (slice w φ) (weightedObjectMeasure n) ∧
      L φ = ∫ x, slice w φ x ∂weightedObjectMeasure n) ∧
    (∀ (φ : C(E n × E n, ℂ)) (B : ℝ), 0 ≤ B → (∀ x ∈ K, ∀ z ∈ K, ‖φ (x,z)‖ ≤ B) → ‖L φ‖ ≤ M * B) ∧
    ∀ (f h : C(E n, ℂ)) (hf : MemLp f 2 (weightedObjectMeasure n)),
      L ⟨fun p => h p.1 * f p.2, by fun_prop⟩ =
        ∫ x, h x * T.adjoint (T (hf.toLp f)) x ∂weightedObjectMeasure n

def Expected.result : Prop :=
  ∀ {n : ℕ} (w : RadonWeight n), ∃ T : Obj n →L[ℂ] Data n, realizes w T ∧ normal w T

end JointExpansions.AN16.WeightedAdjoint
