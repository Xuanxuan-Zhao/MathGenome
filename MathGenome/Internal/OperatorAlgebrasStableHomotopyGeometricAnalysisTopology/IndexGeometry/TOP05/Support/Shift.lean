import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Shift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs JointGeometry.StableModels
universe u
namespace IndexGeometry.TOP05
open SpaceBridge
open private smashQ from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
open private continuous_kprod_swap from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

private def flipSmash (X Y : BasedSpace.{u}) : smash X Y → smash Y X :=
  Quot.lift (fun p : X × Y => smashPoint Y X p.2 p.1)
    (fun _ _ h => Quot.sound ⟨Or.symm h.1, Or.symm h.2⟩)

private theorem continuous_flipSmash (X Y : BasedSpace.{u}) : Continuous (flipSmash X Y) := by
  apply (smashQ X Y).continuous_iff.mpr
  have hs : Continuous (X := Spaces.product X Y) (Y := Spaces.product Y X)
      (fun p => (p.2,p.1)) := continuous_kprod_swap
  exact (smashQ Y X).continuous.comp hs

private def smashSymmetry (X Y : BasedSpace.{u}) : smash X Y ≃ₜ smash Y X where
  toFun := flipSmash X Y
  invFun := flipSmash Y X
  left_inv z := Quot.inductionOn z fun _ => rfl
  right_inv z := Quot.inductionOn z fun _ => rfl
  continuous_toFun := continuous_flipSmash X Y
  continuous_invFun := continuous_flipSmash Y X

theorem suspensionCircleTensors : Shift.circleTensors.{u} := by
  obtain ⟨q,hq,hb,hf,h⟩ := suspensionComparison.{u}
  refine ⟨q,hq,hb,hf,?_⟩
  intro X hX
  obtain ⟨l,hl,hm⟩ := h X hX
  let w := smashSymmetry circle X
  exact ⟨l,l.trans w,hl,congrArg w hl,fun t x => ⟨hm t x,congrArg w (hm t x)⟩⟩

theorem suspensionTensorCoordinates : Shift.tensorCoordinates.{u} :=
  ⟨fun _ _ _ _ _ => ⟨rfl,rfl⟩, SuspensionGeometry.suspensionShiftCoherence,
    SuspensionGeometry.tensorTransitionHomotopy⟩

/-- Use the concrete forward and backward lifts from the proof of
suspensionShiftEquivalence so the natural isomorphisms use the same shift. -/
theorem forwardShiftSuspension : Shift.comparison.{u} := by
  obtain ⟨i⟩ := SuspensionStableComparison.suspensionLocalizationIso.{u}
  obtain ⟨j⟩ := stableShiftEquivalence_forward.{u}
  exact ⟨fun _ => rfl, ⟨i⟩, backwardShiftFunctor, stableShiftEquivalence,
    fun _ => rfl, fun {_ _} _ _ => HEq.rfl, ⟨j⟩, ⟨i ≪≫ j⟩,
    stableShiftEquivalence_backward⟩

end IndexGeometry.TOP05
