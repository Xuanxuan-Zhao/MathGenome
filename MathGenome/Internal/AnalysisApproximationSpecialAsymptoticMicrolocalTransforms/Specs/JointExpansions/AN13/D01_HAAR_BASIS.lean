import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.HaarCube
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space

open MeasureTheory
open scoped InnerProductSpace
namespace JointExpansions.AN13.Grid

abbrev HaarIndex (d : ℕ) := Option (Cube d × {e : Bits d // e ≠ 0})

def haarBefore {d : ℕ} (J : ℕ) : HaarIndex d → Prop
  | none => True
  | some (q, _) => q.level < J

noncomputable def haarValue (𝕜 : Type) [RCLike 𝕜] {d : ℕ} :
    HaarIndex d → Point d → 𝕜
  | none => fun _ => 1
  | some (q, e) => fun x => (haar q e.val x : 𝕜)

def Expected.haarBasis : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜],
  ∃ B : HilbertBasis (HaarIndex d) 𝕜 (Lp 𝕜 2 (domainMeasure d)),
    (∀ i, ⇑(B i) =ᵐ[domainMeasure d] haarValue 𝕜 i) ∧
    ∀ J : ℕ, ∃ s : Finset (HaarIndex d),
      (∀ i, i ∈ s ↔ haarBefore J i) ∧
      ∀ f : Lp 𝕜 2 (domainMeasure d),
        let p := ∑ i ∈ s, ⟪B i, f⟫_𝕜 • B i
        (⇑p =ᵐ[domainMeasure d] gridAverage J f) ∧
        ‖f - p‖ = Real.sqrt (∑' i : {i : HaarIndex d // ¬ haarBefore J i},
          ‖⟪B i.val, f⟫_𝕜‖ ^ 2)

end JointExpansions.AN13.Grid
