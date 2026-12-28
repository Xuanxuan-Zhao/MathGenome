import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_1
import Mathlib.Algebra.Module.LocalizedModule.Basic

noncomputable section
universe u
namespace JointTopology.Homotopy.C5_1
open HLocalData.Spec

abbrev precompose : Spec.precomposeType.{u} := @Spec.precompose
abbrev rLocal : Spec.rLocalType.{u} := @Spec.rLocal
abbrev modPLocal : Spec.modPLocalType.{u} := @Spec.modPLocal
abbrev pCompletion : Spec.pCompletionType.{u} := @Spec.pCompletion

/-- When all denominators act bijectively, the identity already localizes A.
The localization isomorphism transports the action back by sending a fraction
with denominator s to its numerator acted on by the inverse of s. -/
theorem moduleCriterion : Spec.moduleCriterionType.{u} := by
  intro P A inst
  constructor
  · rintro ⟨act⟩ s
    have h := (IsLocalization.map_units (localRing P) s).smul_bijective (β := A)
    have he : algebraMap ℤ (localRing P) s.val = (s.val : localRing P) := by
      simp
    rw [he] at h
    simpa only [Int.cast_smul_eq_zsmul] using h
  · intro h
    let loc : IsLocalizedModule (denominators P) (LinearMap.id : A →ₗ[ℤ] A) := {
      map_units := fun s => by
        apply (Module.End.isUnit_iff _).mpr
        change Function.Bijective (fun a : A => algebraMap ℤ (Module.End ℤ A) s.val a)
        simp only [Module.algebraMap_end_apply]
        exact h s
      surj := fun y => ⟨(y, 1), one_smul _ y⟩
      exists_of_eq := fun {a b} e => ⟨1, congrArg (fun x : A => (1 : denominators P) • x)
        (show a = b from e)⟩ }
    exact ⟨IsLocalizedModule.module (denominators P) (LinearMap.id : A →ₗ[ℤ] A)⟩

theorem rLocalIff : Spec.rLocalIffType.{u} := by
  intro P X top cw x
  exact and_congr_right fun _ => forall_congr' fun _ => moduleCriterion P _

end JointTopology.Homotopy.C5_1
