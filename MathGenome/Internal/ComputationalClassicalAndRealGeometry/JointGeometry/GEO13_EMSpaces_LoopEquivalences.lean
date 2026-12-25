import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EMSpaces_LoopEquivalences
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_SuspensionCW
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.LoopSpaceCW

/-! Delooping the mod-two representing stages by testing on based CW spaces. -/

noncomputable section

open CategoryTheory
open JointGeometry.Spectra.Specs
open JointGeometry.Homology.Specs
open JointGeometry.SpaceCofibers.Specs
open JointGeometry.EMSpaces.Specs
open scoped Simplicial

universe u

namespace JointGeometry.EMSpaces

open private suspensionBasedCW from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_SuspensionCW
open private precomposeBased postcomposeBased cellPartialEquiv cellPartialEquiv_open pullback_comp_apply
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability

private def postcomposeClasses {Y Z : BasedSpace.{u}} (g : BasedMap Y Z)
    (X : BasedSpace.{u}) : basedHomotopyClasses X Y → basedHomotopyClasses X Z :=
  Quotient.map (fun f => g.comp f) (fun _ _ h => postcomposeBased h g)

private theorem loopAdjoint_comp_suspMap {X Y Z : BasedSpace.{u}}
    (σ : BasedMap (suspension Y) Z) (f : BasedMap X Y) :
    loopAdjoint (σ.comp (suspMap f)) = (loopAdjoint σ).comp f := by
  apply BasedMap.ext
  intro x
  apply Path.ext
  funext t
  rfl

private theorem classifyingStructureMap (n : ℕ) :
    ∃ σ : BasedMap (suspension (stageModel.{u} n).toBasedSpace) (stageModel (n + 1)).toBasedSpace,
      pullback F₂ (n + 1 : ℤ) σ (stageClass (n + 1)) =
        (cohomologySuspension (stageModel n) n).hom (stageClass n) := by
  let C := suspensionBasedCW (stageModel.{u} n)
  obtain ⟨e, he⟩ := stageRepresents (n + 1) C
  obtain ⟨z, hz⟩ := e.surjective ((cohomologySuspension (stageModel n) n).hom (stageClass n))
  obtain ⟨σ, rfl⟩ := Quotient.exists_rep z
  exact ⟨σ, (he σ).symm.trans hz⟩

private theorem structureMap_bijective (n : ℕ)
    (σ : BasedMap (suspension (stageModel.{u} n).toBasedSpace) (stageModel (n + 1)).toBasedSpace)
    (hσ : pullback F₂ (n + 1 : ℤ) σ (stageClass (n + 1)) =
        (cohomologySuspension (stageModel n) n).hom (stageClass n))
    (X : BasedCW.{u}) :
    Function.Bijective (postcomposeClasses (loopAdjoint σ) X.toBasedSpace) := by
  obtain ⟨eX, heX⟩ := stageRepresents n X
  have represented := stageRepresents (n + 1) (suspensionBasedCW X)
  change ∃ eS : basedHomotopyClasses (suspension X.toBasedSpace) (stageModel (n + 1)).toBasedSpace ≃
      reducedHC F₂ (suspension X.toBasedSpace).space (n + 1 : ℤ),
    ∀ f : BasedMap (suspension X.toBasedSpace) (stageModel (n + 1)).toBasedSpace,
      eS (Quotient.mk _ f) = pullback F₂ (n + 1 : ℤ) f (stageClass (n + 1)) at represented
  obtain ⟨eS, heS⟩ := represented
  let adj := suspensionLoopHomotopyEquiv X.toBasedSpace (stageModel (n + 1)).toBasedSpace
  let s := (cohomologySuspension X n).toLinearEquiv.toEquiv
  let e := eX.trans (s.trans (eS.symm.trans adj))
  have he : postcomposeClasses (loopAdjoint σ) X.toBasedSpace = e := by
    funext z
    refine Quotient.inductionOn z (fun f => ?_)
    change Quotient.mk _ ((loopAdjoint σ).comp f) = adj (eS.symm (s (eX (Quotient.mk _ f))))
    rw [← loopAdjoint_comp_suspMap, ← suspensionLoopHomotopyEquiv_mk]
    change adj (Quotient.mk _ (σ.comp (suspMap f))) = _
    apply congrArg (fun z => adj z)
    apply eS.injective
    rw [Equiv.apply_symm_apply, heS, heX, pullback_comp_apply, hσ]
    exact (congrArg (fun m => m (stageClass n)) (cohomologySuspension_natural f n)).symm
  rw [he]
  exact e.bijective

private theorem stageLoop_hasBasedCWModel (n : ℕ) :
    ∃ (C : BasedCW.{u})
      (e : BasedMap C.toBasedSpace (loops (stageModel.{u} (n + 1)).toBasedSpace)),
      HasBasedInverse e := by
  let a := SimplicialCocycle.zero Δ[0] (n + 1)
  obtain ⟨T, t, c, p, hp, ⟨equiv⟩⟩ :=
    KTheoryFoundations.Topology.loopSpaceCW (cocycleSpace.{u} (n + 1)) a
  let _ : TopologicalSpace T := t
  let _ : P202.Cellular.CWStructure T := c
  let cells := cwComplexOfCellStructure p
  let C : BasedCW.{u} := ⟨based T p, c.hausdorff, cells, by
    obtain ⟨b, hb⟩ := hp
    refine ⟨b, ?_⟩
    change p ∈ cellPartialEquiv p 0 b '' Metric.ball 0 1
    rwa [cellPartialEquiv_open]⟩
  exact ⟨C, ⟨equiv.backward.map, equiv.backward.point⟩,
    ⟨equiv.forward.map, equiv.forward.point⟩, ⟨equiv.right⟩, ⟨equiv.left⟩⟩

private theorem hasBasedInverse_of_bijective_on_classes {Y C : BasedCW.{u}} {L : BasedSpace.{u}}
    (g : BasedMap Y.toBasedSpace L) (e : BasedMap C.toBasedSpace L) (he : HasBasedInverse e)
    (hC : Function.Surjective (postcomposeClasses g C.toBasedSpace))
    (hY : Function.Injective (postcomposeClasses g Y.toBasedSpace)) :
    HasBasedInverse g := by
  obtain ⟨b, _, heRight⟩ := he
  obtain ⟨z, hz⟩ := hC (Quotient.mk _ e)
  obtain ⟨a, rfl⟩ := Quotient.exists_rep z
  have ha : (g.comp a).hom.HomotopicRel e.hom {C.point} := Quotient.exact hz
  let f := a.comp b
  have hRight : (g.comp f).hom.HomotopicRel (BasedMap.id L).hom {L.point} :=
    (precomposeBased ha b).trans heRight
  refine ⟨f, Quotient.exact (hY ?_), hRight⟩
  exact Quotient.sound (precomposeBased hRight g)

theorem stageStructureMaps : Specs.Expected.stageStructureMaps.{u} := by
  classical
  choose σ hσ using classifyingStructureMap.{u}
  refine ⟨σ, fun n => ⟨?_, hσ n⟩⟩
  obtain ⟨C, e, he⟩ := stageLoop_hasBasedCWModel.{u} n
  exact hasBasedInverse_of_bijective_on_classes (loopAdjoint (σ n)) e he
    (structureMap_bijective n (σ n) (hσ n) C).surjective
    (structureMap_bijective n (σ n) (hσ n) (stageModel n)).injective

end JointGeometry.EMSpaces
