import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.UniformSpace.UniformEmbedding

open Filter Topology

namespace FourVolumes.AN01

theorem scalarExtensionToClosure :
  ∀ {X K : Type*} [MetricSpace X] [RCLike K] (E : Set X) (f : E → K),
    UniformContinuous f →
    ∃ F : closure E → K, Continuous F ∧ UniformContinuous F ∧
      (∀ y : E, F (Set.inclusion subset_closure y) = f y) ∧
      (∀ x : closure E, ∀ u : ℕ → E,
        Tendsto (fun n => (u n : X)) atTop (𝓝 (x : X)) →
        Tendsto (fun n => f (u n)) atTop (𝓝 (F x))) ∧
      ∀ G : closure E → K, Continuous G →
        (∀ y : E, G (Set.inclusion subset_closure y) = f y) → G = F := by

  intro X K _ _ E f hf
  let i : E → closure E := Set.inclusion subset_closure
  have hi : IsUniformInducing i :=
    (isUniformEmbedding_set_inclusion subset_closure).isUniformInducing
  have hd : DenseRange i := (denseRange_inclusion_iff subset_closure).2 subset_rfl
  let F := (hi.isDenseInducing hd).extend f
  have hF : UniformContinuous F := uniformContinuous_uniformly_extend hi hd hf
  refine ⟨F, hF.continuous, hF, uniformly_extend_of_ind hi hd hf, ?_, ?_⟩
  · intro x u hu
    have hux : Tendsto (i ∘ u) atTop (𝓝 x) :=
      tendsto_subtype_rng.mpr hu
    exact (uniformly_extend_spec hi hd hf x).comp (tendsto_comap_iff.mpr hux)
  · intro G hG hAgree
    exact (uniformly_extend_unique hi hd hAgree hG).symm

end FourVolumes.AN01
