import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D03_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TensorMaps
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D03_02
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.SeminormModel

open scoped TensorProduct
namespace JointAnalysis.AN07.D03_06
open TensorTopologySpec TensorTopology TensorEstimates D03_01 ExpandedFA.P1

theorem functoriality : D03_06Spec.functoriality := TensorMaps.continuous_map

private theorem extendTest {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E]
    (M : Submodule 𝕜 E) (p : Seminorm 𝕜 E) (hp : Continuous p)
    {f : M →L[𝕜] 𝕜} (hf : f ∈ dualDisk (p.comp M.subtype)) :
    ∃ g ∈ dualDisk p, ∀ m : M, g m = f m := by
  obtain ⟨g, he, hb⟩ := C04_01.seminormExtension 𝕜 E p M f.toLinearMap hf
  have hc : Continuous g := by
    refine continuous_of_continuousAt_zero g ?_
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    have h := Seminorm.continuous_of_le (p := (normSeminorm 𝕜 𝕜).comp g) hp hb
    simpa using! h.continuousAt (x := 0) |>.tendsto
  exact ⟨⟨g,hc⟩, hb, he⟩

theorem restriction : D03_06Spec.restriction := by
  intro 𝕜 E F _ _ _ _ _ _ _ _ _ M N p q hp hq u
  apply le_antisymm
  · exact TensorMaps.map_le false (𝕜 := 𝕜) (E := M) (F := N)
      ⟨M.subtype, continuous_subtype_val⟩ ⟨N.subtype, continuous_subtype_val⟩ p q u
  refine csSup_le ⟨0, (testBounds (p.comp M.subtype) (q.comp N.subtype) u).1⟩ ?_
  rintro _ ⟨f,hf,g,hg,rfl⟩
  obtain ⟨φ,hφ,he⟩ := extendTest M p hp hf
  obtain ⟨ψ,hψ,hd⟩ := extendTest N q hq hg
  have eq : productEval f g u =
      productEval φ ψ (TensorProduct.map M.subtype N.subtype u) := by
    induction u with
    | tmul x y =>
      change f x * g y = φ x * ψ y
      rw [he, hd]
    | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  change ‖productEval f g u‖ ≤ _
  rw [eq]
  exact eval_le_injective p q hφ hψ _

theorem embedding : D03_06Spec.embedding := by
  intro 𝕜 E F _ _ _ _ _ _ _ _ _ _ _ _ _ hE hF M N
  classical
  let := hE.1.1
  let := hF.1.1
  let := (with_continuous_seminorms hE).toPolynormableSpace
  let := (with_continuous_seminorms hF).toPolynormableSpace
  have hM := PolynormableSpace.withSeminorms 𝕜 M
  have hN := PolynormableSpace.withSeminorms 𝕜 N
  let := D03_02.hausdorff false 𝕜 M N
    ⟨⟨hM.isTopologicalAddGroup, hM.continuousSMul⟩, hM.toLocallyConvexSpace⟩
    ⟨⟨hN.isTopologicalAddGroup, hN.continuousSMul⟩, hN.toLocallyConvexSpace⟩
  let L : Space false 𝕜 M N →ₗ[𝕜] Space false 𝕜 E F :=
    TensorProduct.map M.subtype N.subtype
  apply Topology.IsInducing.isEmbedding
  have h := L.withSeminorms_induced (withFamily false 𝕜 E F)
  obtain ⟨hind⟩ := h
  suffices H : WithSeminorms (SeminormFamily.comp (family false 𝕜 E F) L) from
    ⟨H.1.trans hind.symm⟩
  apply (withFamily false 𝕜 M N).congr
  · intro i
    let j : Pair 𝕜 M N :=
      (⟨i.1.val.comp M.subtype, i.1.property.comp continuous_subtype_val⟩,
       ⟨i.2.val.comp N.subtype, i.2.property.comp continuous_subtype_val⟩)
    refine ⟨{j}, 1, ?_⟩
    rw [Finset.sup_singleton, one_smul]
    intro u
    change family false 𝕜 E F i (L u) ≤ family false 𝕜 M N j u
    rw [family_apply, family_apply]
    exact (restriction M N _ _ i.1.property i.2.property u).le
  · intro i
    obtain ⟨p,hp,ep⟩ := Seminorm.exists_le_comp_of_isInducing
      (f := M.subtype) i.1.property ⟨rfl⟩
    obtain ⟨q,hq,eq⟩ := Seminorm.exists_le_comp_of_isInducing
      (f := N.subtype) i.2.property ⟨rfl⟩
    let j : Pair 𝕜 E F := (⟨p,hp⟩,⟨q,hq⟩)
    refine ⟨{j}, 1, ?_⟩
    rw [Finset.sup_singleton, one_smul]
    intro u
    change family false 𝕜 M N i u ≤ family false 𝕜 E F j (L u)
    rw [family_apply, family_apply]
    exact (injectiveMono _ _ _ _ ep eq u).trans (restriction M N p q hp hq u).ge

end JointAnalysis.AN07.D03_06
