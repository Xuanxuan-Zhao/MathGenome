import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.HorizontalLift
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.VerticalBundle
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothOrthogonalSplitting
import Batteries.Tactic.OpenPrivate

/-! The restriction of the differential to the metric complement lifts vector fields. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

namespace Geo06.HorizontalLift

open SmoothManifolds (manifoldContDiffAt_comp manifoldContDiff_id)
open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.TangentData
  SmoothManifolds.SectionExtensionData
open Specs.Geo06.VerticalBundle (verticalSpace)
open Specs.Geo06.TangentDifferential (differentialValue)

open private exists_restrictionIso from MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothOrthogonalSplitting

universe u

theorem horizontal_lift : Specs.Geo06.HorizontalLift.horizontal_liftType.{u} := by
  intro m n a b M N _ _ S T p _ hT hp hsub
  refine ⟨Geo06.VerticalBundle.exists_verticalBundle S T p hT hp hsub, ?_⟩
  intro V
  letI := V.source.realization.space.topology
  letI := V.target.realization.space.topology
  letI := V.pullback.space.topology
  intro g
  obtain ⟨W, _⟩ := Geo06.SmoothOrthogonalSplitting.orthogonal_splitting.{u,u,u,u,u}
    V.source.realization.space.bundle g (verticalSpace S T p hp) (m - n) V.kernel_smooth
  letI := W.right.topology
  have hker (x : M) :
      LinearMap.ker (V.differential.linearMap x) = verticalSpace S T p hp x := by
    rw [V.differential_eq x]
    rfl
  obtain ⟨e, he⟩ := exists_restrictionIso W V.differential (fun x => (V.exact x).2.2) hker
  have he_dp : ∀ x v, e.equiv x v = differentialValue S T p hp x v.val := by
    intro x v
    rw [he, V.differential_eq x]
  refine ⟨W, e, he_dp, ?_⟩
  intro X hX
  have hXcomp : IsSmoothMap S V.target.realization.space.bundle.totalManifold
      (fun x => ⟨p x, X (p x)⟩) :=
    fun x => manifoldContDiffAt_comp T.smoothStructure.property.1.1 (hp x) (hX (p x))
  have hPull : SmoothSection V.pullback.space.bundle (fun x => X (p x)) :=
    SmoothManifolds.BundleOperations.pullback_smooth_lift
      V.target.realization.space.bundle V.pullback S id (fun x => X (p x))
      (manifoldContDiff_id _ _ S.smoothStructure.property.1) hXcomp
  let Y := fun x => (e.equiv x).symm (X (p x))
  have hY : SmoothSection W.right.bundle Y :=
    fun x => manifoldContDiffAt_comp
      V.pullback.space.bundle.totalManifold.smoothStructure.property.1.1
      (hPull x) (e.inverse_smooth ⟨x, X (p x)⟩)
  refine ⟨hPull, hY, ?_, ?_, ?_⟩
  · intro x
    exact manifoldContDiffAt_comp W.right.bundle.totalManifold.smoothStructure.property.1.1
      (hY x) (W.right_inclusion ⟨x, Y x⟩)
  · intro x
    exact (he_dp x (Y x)).symm.trans ((e.equiv x).apply_symm_apply (X (p x)))
  · intro Z _ hZ
    funext x
    apply (e.equiv x).injective
    exact (he_dp x (Z x)).trans ((hZ x).trans ((e.equiv x).apply_symm_apply (X (p x))).symm)

end Geo06.HorizontalLift
