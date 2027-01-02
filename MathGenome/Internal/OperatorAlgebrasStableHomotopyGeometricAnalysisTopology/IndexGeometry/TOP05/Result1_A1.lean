import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_A1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.LevelModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Shift

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
universe u
namespace IndexGeometry.TOP05
open IndexGeometry.TOP05.Sequential LevelSpec ShiftResult

theorem existsProjectiveReplacement : ∃ Q q, replacement.{u} Q q := by
  obtain ⟨_, hc, _, ⟨G, _, hg, _⟩, _⟩ := LevelModel.both.{u}.1
  let := hc
  let Z := ⊥_ SequentialSpectrum.{u}
  let h : IsInitial Z := initialIsInitial
  let j : (Functor.const SequentialSpectrum.{u}).obj Z ⟶ 𝟭 _ :=
    { app := fun X => h.to X
      naturality := fun _ _ _ => h.hom_ext _ _ }
  let d := hg.2.1.nonempty_functorialFactorizationData.some
  let F := (d.functorCategory SequentialSpectrum.{u}).factorizationData j
  refine ⟨F.Z, F.p, Z, h, fun X => ⟨?_, F.hp X⟩⟩
  rw [h.hom_ext (h.to (F.Z.obj X)) (F.i.app X)]
  exact LevelModel.cellsLift hg _ (F.hi X)

theorem shiftRepresentsSuspension : ShiftResult.comparison.{u} := by
  obtain ⟨_, _, B, e, hB, hm, hf, ⟨hs⟩, hb⟩ := forwardShiftSuspension.{u}
  refine ⟨existsProjectiveReplacement, e, B, hf, ?_, hB, hm, hb⟩
  intro Q q hq
  obtain ⟨Z, h, H⟩ := hq
  let t := Functor.whiskerRight q (localizeSpectrum ⋙ e.functor)
  have ti (X : SequentialSpectrum.{u}) : IsIso (t.app X) := by
    have w : convenientStableEquivalence (q.app X) :=
      JointGeometry.CWReplacement.Cellular.stableEquivalence_of_level_weakEquivalence
        (q.app X).hom (H X).2.2
    have : IsIso (localizeSpectrum.map (q.app X)) :=
      convenientStableEquivalence.Q_inverts _ w
    exact Functor.map_isIso e.functor (localizeSpectrum.map (q.app X))
  have : IsIso t := NatIso.isIso_of_isIso_app t
  exact ⟨Functor.isoWhiskerLeft Q hs ≪≫ asIso t ≪≫ Functor.leftUnitor _⟩

end IndexGeometry.TOP05
