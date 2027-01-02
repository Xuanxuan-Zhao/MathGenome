import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Transfer
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G4_4
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G4_5

open Topology Set
universe u v
namespace PC2D1.TOP01

theorem closure_transfer
    {X : Type u} [TopologicalSpace X] {Y : Type v} [UniformSpace Y] [T2Space Y]
    (F : Set C(X, Y)) (hX : IsKSpace X) (hF : EqOnCompacts (J '' F)) :
    (∀ g ∈ productClosure F, Continuous g) ∧
    J '' compactOpenClosure F = productClosure F ∧
    (∃ e : compactOpenClosure F ≃ₜ productClosure F, ∀ f, (e f).val = J f.val) ∧
    J '' pointwiseClosure F = productClosure F := by
  letI : T2Space X := hX.1
  obtain ⟨heq, hc⟩ := pointwiseClosure_on_compacts hF
  have cont : ∀ g ∈ productClosure F, Continuous g := hc hX
  let A : Set C(X,Y) := J ⁻¹' productClosure F
  have him : J '' A = productClosure F :=
    image_preimage_eq_of_subset fun g hg => ⟨⟨g, cont g hg⟩, rfl⟩
  have hp : pointwiseClosure F = A := by
    letI : TopologicalSpace C(X,Y) := pointwiseTopology X Y
    exact (show IsInducing (J : C(X,Y) → X → Y) from ⟨rfl⟩).closure_eq_preimage_closure_image F
  have hA : EqOnCompacts (J '' A) := him.symm ▸ heq
  have hi : IsInducing (J ∘ (Subtype.val : A → C(X,Y))) := by
    constructor
    rw [← induced_compose]
    exact (pointwise_eq_compactOpen_on A hA).symm
  have hcl : compactOpenClosure F = A := by
    apply Subset.antisymm
    · have hJ : Continuous (J : C(X,Y) → X → Y) := continuous_coeFun
      exact closure_minimal (fun f hf => subset_closure (mem_image_of_mem J hf))
        (isClosed_closure.preimage hJ)
    · let S := (Subtype.val : A → C(X,Y)) ⁻¹' F
      have hs : Subtype.val '' S = F :=
        image_preimage_eq_of_subset fun f hf =>
          ⟨⟨f, subset_closure (mem_image_of_mem J hf)⟩, rfl⟩
      intro f hf
      have hd : (⟨f,hf⟩ : A) ∈ closure S := by
        rw [hi.closure_eq_preimage_closure_image, image_comp, hs]
        exact hf
      rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, hs] at hd
      exact hd
  refine ⟨cont, hcl ▸ ?_, ?_, ?_⟩
  · exact him
  · let j : A → productClosure F := fun f => ⟨J f.val, f.property⟩
    have hj : IsEmbedding j := by
      apply IsEmbedding.subtypeVal.of_comp_iff.mp
      exact ⟨hi, fun _ _ h => Subtype.ext (DFunLike.coe_injective h)⟩
    have sur : Function.Surjective j := by
      intro g
      exact ⟨⟨⟨g.val, cont _ g.property⟩, g.property⟩, rfl⟩
    exact ⟨(Homeomorph.setCongr hcl).trans (hj.toHomeomorphOfSurjective sur), fun _ => rfl⟩
  · rw [hp, him]

end PC2D1.TOP01
