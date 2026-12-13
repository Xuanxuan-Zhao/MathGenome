import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ClosedPushQc
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.AffineModuleOperations
universe u

namespace GeoVolumeTwo.ClosedPushQc

theorem affineComparison : Specs.GeoVolumeTwo.ClosedPushQc.affineComparison.{u} := by
  intro A B φ
  obtain ⟨_, p, _, hp⟩ := affine_adjoint_formulas.{u}
  refine ⟨p φ, hp A B φ, ?_⟩
  intro N U V j
  exact ((p φ).hom.app N).mapPresheaf.naturality j.op

/-- On each affine open the direct image is computed by the spectrum map
of the homomorphism on sections. Its source chart is affine as well. -/
theorem affinePushforward {Z X : Scheme.{u}} (i : Z ⟶ X) [IsAffineHom i]
    (M : Z.Modules) (hM : M.IsQuasicoherent) :
    ((Scheme.Modules.pushforward i).obj M).IsQuasicoherent := by
  apply (QCoh.coordinates.2.2 X _).2.mpr
  intro U hU
  obtain ⟨_, _, p, _⟩ := affine_chart_comparison i hU
  have h := (QCoh.coordinates.2.2 Z M).2.mp hM _ (hU.preimage i)
  apply (QCoh.reconstruction _ _).mp
  refine (SheafOfModules.isQuasicoherent (Spec Γ(X, U)).ringCatSheaf).prop_of_iso
    (p.app M).symm ?_
  apply (QCoh.reconstruction _ _).mpr
  exact isIso_fromTildeΓ_pushforward (i.app U) (M.restrict (hU.preimage i).fromSpec)

theorem pushforward : Specs.GeoVolumeTwo.ClosedPushQc.pushforward.{u} := by
  intro Z X i _ M hM
  exact affinePushforward i M hM

end GeoVolumeTwo.ClosedPushQc
