import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Adjoint
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.HomUniqueness
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.AdKernel

open scoped ContDiff Manifold

set_option linter.overlappingInstances false

namespace GeoEleven.AdKernel

open Specs.GeoEleven.AdKernel

theorem ker_eq_center : ker_eq_centerType := by
  intro E G _ _ _ _ _ _ _ _ _ _ _ A hA
  let I := 𝓘(ℝ, E)
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_center_iff]
  let c : G →* G := (MulAut.conj g).toMonoidHom
  have hc_smooth : ContMDiff I I ∞ c :=
    (contMDiff_const.mul contMDiff_id).mul contMDiff_const
  let T := TangentSpace I (1 : G)
  have hc_diff : groupHomDifferential (E := E) (F := E) c =
      (show T →L[ℝ] T from (A g : E →L[ℝ] E)) := by
    apply ContinuousLinearMap.ext
    intro v
    have hv :
        (show E from groupHomDifferential (E := E) (F := E) c v) =
          Specs.GeoEleven.Adjoint.adjointLinearValue (E := E) g (show E from v) :=
      groupHomDifferential_apply (E := E) (F := E) c v
    exact hv.trans (congrArg (fun B : E →L[ℝ] E => B (show E from v)) (hA g).symm)
  have hid_diff : groupHomDifferential (E := E) (F := E) (MonoidHom.id G) =
      ContinuousLinearMap.id ℝ T :=
    groupHomDifferential_id (E := E) (G := G)
  constructor
  · intro hg
    have hc_id : c = MonoidHom.id G := by
      apply hom_eq_of_differential_eq c (MonoidHom.id G) hc_smooth contMDiff_id
      change groupHomDifferential (E := E) (F := E) c =
        groupHomDifferential (E := E) (F := E) (MonoidHom.id G)
      exact hc_diff.trans ((congrArg Units.val hg).trans hid_diff.symm)
    intro x
    have hx : g * x * g⁻¹ = x := DFunLike.congr_fun hc_id x
    calc
      x * g = (g * x * g⁻¹) * g := congrArg (· * g) hx.symm
      _ = g * x := inv_mul_cancel_right _ _
  · intro hg
    have hc_id : c = MonoidHom.id G := by
      ext x
      change g * x * g⁻¹ = x
      rw [← hg x, mul_inv_cancel_right]
    exact Units.ext (hc_diff.symm.trans
      ((congrArg (groupHomDifferential (E := E) (F := E)) hc_id).trans hid_diff))

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [ConnectedSpace G]

/-- In a connected Lie group, the kernel of the adjoint representation is the center. -/
theorem adjoint_ker : (adjoint (E := E) (G := G)).ker = Subgroup.center G :=
  ker_eq_center (adjoint (E := E)) adjoint_val

end GeoEleven.AdKernel
