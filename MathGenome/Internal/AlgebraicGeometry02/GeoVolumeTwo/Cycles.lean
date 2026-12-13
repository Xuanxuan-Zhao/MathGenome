import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Cycles
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperFlatChowBaseChange

open AlgebraicGeometry CategoryTheory SchemeFoundations
open scoped TensorProduct

universe u
noncomputable section

namespace GeoVolumeTwo.Cycles

abbrev Cycles := ChowCycleSpecs.Cycles.{u}
abbrev RationalEquivalence := @ChowCycleSpecs.RationalEquivalence.{u}
abbrev Chow := @ChowCycleSpecs.Chow.{u}
abbrev properPush := @ChowCycleSpecs.properPush.{u}
abbrev flatPull := @ChowCycleSpecs.flatPull.{u}
abbrev ChowQ := @GeoVolumeTwo.ChowQ.{u}
abbrev rationalMap := @GeoVolumeTwo.rationalMap.{u}

theorem principalImageFull : ChowCycleSpecs.principalImageFullType.{u} :=
  ChowCycleGroups.principalImageFull

theorem pushSingle : Specs.GeoVolumeTwo.Cycles.pushSingleType.{u} := by
  intro X Y f hf r x
  simp only [ChowCycleSpecs.properPush, Finsupp.liftAddHom_apply_single,
    zmultiplesHom_apply, one_smul]

theorem flatPullSingle : ChowCycleSpecs.flatPullSingleType.{u} :=
  ChowCycleGroups.flatPullSingle

theorem flatInverseImagePure : ChowCycleSpecs.flatInverseImagePureType.{u} :=
  ChowCycleGroups.flatInverseImagePure

theorem inverseImageMultiplicity :
    Specs.SchemeFoundations.FlatPullbackOnChow.inverseImageMultiplicityType.{u} :=
  FlatPullbackOnChow.inverseImageMultiplicity

theorem chowPushExists : SchemeFoundations.Specs.ProperPushforwardOnChow.chowPushExistsType.{u} :=
  ProperPushforwardOnChow.chowPushExists

theorem chowPullback : Specs.SchemeFoundations.FlatPullbackOnChow.chowPullbackType.{u} :=
  FlatPullbackOnChow.chowPullback

theorem cycleBaseChange : Specs.SchemeFoundations.ProperFlatChowBaseChange.cycleBaseChangeType.{u} :=
  ProperFlatChowBaseChange.cycleBaseChange

theorem chowBaseChange : Specs.SchemeFoundations.ProperFlatChowBaseChange.chowBaseChangeType.{u} :=
  ProperFlatChowBaseChange.chowBaseChange

theorem rationalMap_comp {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (g : B →+ C) (f : A →+ B) :
    GeoVolumeTwo.rationalMap (g.comp f) =
      (GeoVolumeTwo.rationalMap g).comp (GeoVolumeTwo.rationalMap f) :=
  LinearMap.baseChange_comp (A := ℚ) f.toIntLinearMap g.toIntLinearMap

set_option backward.isDefEq.respectTransparency false in
theorem rationalBaseChange : Specs.GeoVolumeTwo.Cycles.rationalBaseChangeType.{u} := by
  intro k hk X Y X' Y' p hp hq f g hf hg hgt hgq g' f' sq
  intro e he
  obtain ⟨he', h⟩ := chowBaseChange p f g g' f' sq e he
  refine ⟨he', fun r => ?_⟩
  obtain ⟨P, P', a, b, hP, hP', comm⟩ := h r
  refine ⟨P, P', a, b, hP, hP', comm, ?_⟩
  rw [← rationalMap_comp, ← rationalMap_comp, comm]

end GeoVolumeTwo.Cycles
