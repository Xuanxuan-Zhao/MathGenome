import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C7_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAtlasCompatibility

namespace JointTopology.Marking
open SmoothManifolds Filter Topology
noncomputable section

private abbrev Coord := ℝ ≃ₜ ModelSpace 1 .euclidean

private def ordinary : Coord where
  toFun x := ⟨fun _ => x, Set.mem_univ _⟩
  invFun y := y.val 0
  left_inv _ := rfl
  right_inv y := by
    apply Subtype.ext
    funext i
    exact congrArg y.val (Subsingleton.elim 0 i)
  continuous_toFun := (continuous_pi fun _ => continuous_id).subtype_mk _
  continuous_invFun := (continuous_apply 0).comp continuous_subtype_val

private def cube : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fun x : ℝ => x ^ 3)
    (show Odd (3 : ℕ) by decide).strictMono_pow
    cubic_smooth_bijection.2.1.2).toHomeomorph

private theorem singleAtlas (c : Coord) :
    IsContDiffAtlas (⊤ : ℕ∞) {c.toOpenPartialHomeomorph} := by
  refine ⟨fun x => ⟨_, Set.mem_singleton _, Set.mem_univ x⟩, ?_⟩
  rintro e (rfl : e = c.toOpenPartialHomeomorph) d (rfl : d = c.toOpenPartialHomeomorph)
  apply contDiffCompatible_of_germs <;> intro x _ _ <;>
    exact LocalCoordinateExtension.self _ (fun y => (c y).val) x

private def line (c : Coord) : Manifold 1 .euclidean ℝ :=
  ⟨⟨inferInstance, inferInstance, _, (singleAtlas c).1⟩,
    ⟨_, maximalExtension_isMaximal (singleAtlas c)⟩⟩

private theorem member (c : Coord) :
    c.toOpenPartialHomeomorph ∈ (line c).smoothStructure.val :=
  subset_maximalExtension (singleAtlas c) (Set.mem_singleton _)

private theorem smoothInCoordinates (c d : Coord) (h : ℝ ≃ₜ ℝ)
    (he : ∀ y, d (h y) = c y) : IsSmooth (line c) (line d) h := by
  intro x
  apply (manifoldContDiffAt_iff_oneChart _ _ _
    (line c).smoothStructure.property.1 (line d).smoothStructure.property.1 h x).mpr
  refine ⟨h.continuous.continuousAt, _, member c, _, member d,
    Set.mem_univ _, Set.mem_univ _, Set.univ, isOpen_univ, Set.mem_univ _,
    id, contDiffOn_id, Eventually.of_forall fun y => ?_⟩
  exact congrArg Subtype.val (he y).symm

private theorem incompatible :
    ¬ MarkedIsomorphic (line ordinary) (line (cube.trans ordinary)) := by
  intro h
  have hs : IsSmooth (line (cube.trans ordinary)) (line ordinary) id := h.2
  obtain ⟨U, ho, hu, F, hf, he⟩ := (hs 0).2 _ (member (cube.trans ordinary))
    _ (member ordinary) (Set.mem_univ _) (Set.mem_univ _)
  let i : ℝ → Euclidean 1 := fun t _ => t
  change i (cube 0) ∈ U at hu
  change (fun x => F (i (cube x))) =ᶠ[𝓝 (0 : ℝ)] i at he
  have hz : cube 0 = 0 := by change (0 : ℝ) ^ 3 = 0; norm_num
  rw [hz] at hu
  have hd : DifferentiableAt ℝ F (i 0) :=
    (hf.contDiffAt (ho.mem_nhds hu)).differentiableAt (by simp)
  have hi : DifferentiableAt ℝ i 0 := differentiableAt_pi.mpr fun _ => differentiableAt_id
  apply cubic_smooth_bijection.2.2 cube.symm (fun x => cube.symm_apply_apply x)
  apply (differentiableAt_pi.mp (hd.comp 0 hi) 0).congr_of_eventuallyEq
  have ht : Tendsto cube.symm (𝓝 0) (𝓝 0) := by
    have ht := cube.symm.continuous.tendsto 0
    rwa [show cube.symm 0 = 0 from cube.symm_apply_eq.mpr hz.symm] at ht
  filter_upwards [he.comp_tendsto ht] with t ht'
  change F (i (cube (cube.symm t))) = i (cube.symm t) at ht'
  rw [cube.apply_symm_apply] at ht'
  exact congrFun ht'.symm 0

theorem changingMarking : Contracts.changingMarkingType := by
  refine ⟨ordinary, cube.trans ordinary, line ordinary, line (cube.trans ordinary),
    fun _ => rfl, fun _ => rfl, rfl, rfl, mt (markedIsomorphic_iff _ _).mpr incompatible,
    incompatible, cube.symm, smoothInCoordinates _ _ _ ?_, smoothInCoordinates _ _ _ ?_⟩
  · exact fun y => congrArg ordinary (cube.apply_symm_apply y)
  · exact fun _ => rfl

end
end JointTopology.Marking
