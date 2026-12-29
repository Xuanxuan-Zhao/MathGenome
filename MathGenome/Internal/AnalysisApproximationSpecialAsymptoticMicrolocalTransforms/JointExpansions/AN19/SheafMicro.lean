import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SheafMicro
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.SheafInjectives

noncomputable section
open CategoryTheory
universe u v
namespace JointExpansions.AN19
open SheafSpec
open CategoryTheory.Limits
local instance vecFilteredMicro : PreservesFilteredColimits (forget (ModuleCat.{u} ℂ)) :=
  inferInstanceAs (PreservesFilteredColimits (forget₂ (ModuleCat.{u} ℂ) AddCommGrpCat.{u} ⋙ forget _))

scoped instance (priority := low) vectorSheafEnoughInjectives (X : TopCat.{u}) :
    EnoughInjectives (VectorSheaf X) := enoughInjectivesVectors X

abbrev supportedStalk := @MicroSpec.supportedStalk.{u}
abbrev resolution := @MicroSpec.resolution.{u}
abbrev localCohomology := @MicroSpec.localCohomology.{u}
abbrev sheafLocalCohomology := @MicroSpec.sheafLocalCohomology.{u}
open scoped Manifold in
abbrev Cotangent (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : TopCat.{u}) [ChartedSpace E X] :=
  Bundle.TotalSpace (E →L[ℝ] ℝ)
    (fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] Bundle.Trivial X ℝ x)
abbrev microsupport := @MicroSpec.microsupport.{u, v}
abbrev sheafMicrosupport := @MicroSpec.sheafMicrosupport.{u, v}

/-- Expose the comparison map and the injectivity and bound of the chosen resolution. -/
theorem resolution_spec {X : TopCat.{u}} [EnoughInjectives (VectorSheaf X)]
    (K : VectorCochains X) (b : ℤ) [K.IsStrictlyGE b] :
    ∃ (i : K ⟶ resolution K b) (_ : QuasiIso i)
      (_ : ∀ n, Injective ((resolution K b).X n)), (resolution K b).IsStrictlyGE b :=
  (CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K b).choose_spec

end JointExpansions.AN19
