import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.InverseTensorTests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestComparison
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.OpenVectorKernel

noncomputable section
open TopologicalSpace
open JointAnalysis.AN07 (splitCoords productOpen productSpan pullTest)
namespace JointExpansions.AN19.InverseTensorTests

variable {n : ℕ} {U : Opens (E n)}

/-- Transfer from concatenated coordinates to the Cartesian product. -/
private def transfer (U : Opens (E n)) :
    TestSpace (productOpen U U) →L[ℂ] KernelTest U :=
  pullTest ℂ (splitCoords n n).symm (U := productOpen U U) (V := kernelDomain U) <| by
    intro z hz
    change splitCoords n n ((splitCoords n n).symm z) ∈ kernelDomain U at hz
    rwa [ContinuousLinearEquiv.apply_symm_apply] at hz

private theorem onto (U : Opens (E n)) : Function.Surjective (transfer U) := by
  intro φ
  refine ⟨pullTest ℂ (splitCoords n n) (U := kernelDomain U) (V := productOpen U U)
    (fun _ h => h) φ, ?_⟩
  apply TestFunction.ext
  intro z
  change φ (splitCoords n n ((splitCoords n n).symm z)) = φ z
  rw [ContinuousLinearEquiv.apply_symm_apply]

theorem ext {K L : Kernel U}
    (h : ∀ u v : TestSpace U, kernelAction K u v = kernelAction L u v) : K = L := by
  let A := K.comp (transfer U)
  let B := L.comp (transfer U)
  have sub : (productSpan U U : Set _) ⊆ {x | A x = B x} := by
    intro x hx
    change A x = B x
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, u, hvu⟩ := hy
      have eq : transfer U y = kernelTensor v u := by
        apply TestFunction.ext
        intro z
        change y ((splitCoords n n).symm z) = v z.1 * u z.2
        rw [hvu, ContinuousLinearEquiv.apply_symm_apply]
      change K (transfer U y) = L (transfer U y)
      rw [eq]
      exact h u v
    | zero => simp
    | add x y _ _ ih jh => simp only [map_add, ih, jh]
    | smul r x _ ih => simp only [map_smul, ih]
  apply ContinuousLinearMap.ext
  intro φ
  obtain ⟨x, rfl⟩ := onto U φ
  exact closure_minimal sub (isClosed_eq A.continuous B.continuous)
    (JointAnalysis.AN11.OpenKernel.density U U x)

end JointExpansions.AN19.InverseTensorTests
