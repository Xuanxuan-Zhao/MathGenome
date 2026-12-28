import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.BirkhoffObjects
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.LowerSetArrows
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.D03_01

universe u v w
namespace JointFoundations.FND07

theorem birkhoffRepresentations :
    Specs.JointFoundations.FND07.birkhoffRepresentationsType.{u,v} :=
  ⟨birkhoffLattice, birkhoffPoset, downPullFinite, downPullBijective,
    downEmptySource, downEmptyTarget⟩

theorem downPullLaws : Specs.JointFoundations.FND07.downPullLawsType.{u,v,w} := by
  constructor
  · intro P _
    rfl
  · intro P Q R _ _ _ f g
    rfl

attribute [local instance] Specs.JointFoundations.FND07.finiteDown

section
variable {D : Type u} {E : Type v} [DistribLattice D] [DistribLattice E]
  [BoundedOrder D] [BoundedOrder E] [Finite D] [Finite E]

private noncomputable def representation (D : Type u) [DistribLattice D]
    [BoundedOrder D] [Finite D] : D ≃o Down (J D) := by
  classical
  letI := Fintype.ofFinite D
  exact OrderIso.lowerSetSupIrred

private theorem dualExists (h : BoundedLatticeMap D E) :
    ∃ f : J E →o J D, ∀ j a, (f j).val ≤ a ↔ j.val ≤ h a := by
  let e := representation D
  let d := representation E
  let H : BoundedLatticeMap (Down (J D)) (Down (J E)) :=
    { toFun := fun U => d (h (e.symm U))
      map_bot' := by simp
      map_top' := by simp
      map_sup' := by intros; simp
      map_inf' := by intros; simp }
  obtain ⟨f, hf⟩ := (downPullFinite (J E) (J D)).surjective H
  refine ⟨f, fun j a => ?_⟩
  have he : downPull f (e a) = d (h a) := by
    exact (DFunLike.congr_fun hf (e a)).trans
      (congrArg (fun x => d (h x)) (e.symm_apply_apply a))
  change j ∈ downPull f (e a) ↔ j ∈ d (h a)
  rw [he]

noncomputable def birkhoffDual (h : BoundedLatticeMap D E) : J E →o J D :=
  (dualExists h).choose

theorem birkhoffDual_le (h : BoundedLatticeMap D E) (j : J E) (a : D) :
    (birkhoffDual h j).val ≤ a ↔ j.val ≤ h a :=
  (dualExists h).choose_spec j a

end

private theorem equalByUpperBounds {D : Type u} [DistribLattice D] {j k : J D}
    (h : ∀ a : D, j.val ≤ a ↔ k.val ≤ a) : j = k :=
  Subtype.ext (le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl))

theorem finiteBirkhoffDuality :
    Specs.JointFoundations.FND07.finiteBirkhoffDualityType.{u} := by
  refine ⟨@birkhoffDual, @birkhoffDual_le, ?_, ?_, ?_⟩
  · intro D _ _ _
    apply DFunLike.ext
    intro j
    exact equalByUpperBounds (fun a => birkhoffDual_le _ j a)
  · intro D E F _ _ _ _ _ _ _ _ _ h k
    apply DFunLike.ext
    intro j
    apply equalByUpperBounds
    intro a
    exact (birkhoffDual_le (k.comp h) j a).trans
      ((birkhoffDual_le h (birkhoffDual k j) a).trans (birkhoffDual_le k j (h a))).symm
  · intro P Q _ _ _ _ f p
    apply equalByUpperBounds
    intro U
    refine (birkhoffDual_le _ _ U).trans ?_
    change LowerSet.Iic p ≤ downPull f U ↔ LowerSet.Iic (f p) ≤ U
    rw [LowerSet.Iic_le, LowerSet.Iic_le, mem_downPull]

end JointFoundations.FND07
