import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.D01_02
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

open MeasureTheory
universe u v w
namespace JointAnalysis.AN03.ClosedDensity

theorem exists_density :
  ∀ {𝕜 : Type w} [RCLike 𝕜] {X : Type u} {E : Type v}
    [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (μ : Measure X) (Y : Submodule 𝕜 E) (f : X → E),
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    IsClosed (Y : Set E) → D01_01.BochnerIntegrable μ f →
    (∀ A, MeasurableSet A → (∫ x in A, f x ∂μ) ∈ Y) →
    (∀ᵐ x ∂μ, f x ∈ Y) ∧
      ∃ g : X → Y, D01_01.BochnerIntegrable μ g ∧ (fun x => (g x : E)) =ᵐ[μ] f := by
  classical
  intro 𝕜 _ X E _ _ _ _ μ Y f
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  intro hY hf hA
  let : IsClosed (Y : Set E) := hY
  let : NormedSpace ℝ (E ⧸ Y) := NormedSpace.restrictScalars ℝ 𝕜 (E ⧸ Y)
  have hi := (D01_02.identification μ f).mp hf
  have hq : (fun x => Y.mkQL (f x)) =ᵐ[μ] 0 := by
    apply (Y.mkQL.integrable_comp hi).ae_eq_zero_of_forall_setIntegral_eq_zero
    intro A hmeas _
    rw [Y.mkQL.integral_comp_comm hi.integrableOn, Submodule.mkQL_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hA A hmeas
  have hm : ∀ᵐ x ∂μ, f x ∈ Y := by
    filter_upwards [hq] with x hx
    exact (Submodule.Quotient.mk_eq_zero Y).mp hx
  let g : X → Y := fun x => if h : f x ∈ Y then ⟨f x, h⟩ else 0
  have he : (fun x => (g x : E)) =ᵐ[μ] f := by
    filter_upwards [hm] with x hx
    simp [g, hx]
  refine ⟨hm, g, (D01_02.identification μ g).mpr ?_, he⟩
  have hiso : Isometry (fun y : Y => (y : E)) := isometry_subtype_coe
  exact (hiso.lipschitzWith.integrable_comp_iff_of_antilipschitz
    hiso.antilipschitzWith rfl).mp (hi.congr he.symm)

end JointAnalysis.AN03.ClosedDensity
