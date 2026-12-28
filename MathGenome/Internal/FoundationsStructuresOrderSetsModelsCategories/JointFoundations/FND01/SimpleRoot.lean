import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.SimpleRoot

open Polynomial IntermediateField
namespace JointFoundations.FND01
universe u v w

theorem simpleRoot : Specs.JointFoundations.FND01.simpleRoot.{u} := by
  intro F _ p hm hi _
  exact ⟨AdjoinRoot.isField_iff_irreducible.mpr hi,
    (AdjoinRoot.aeval_eq p).trans AdjoinRoot.mk_self,
    AdjoinRoot.adjoinRoot_eq_top, AdjoinRoot.powerBasis hm.ne_zero, rfl, rfl⟩

theorem simpleEvaluation : Specs.JointFoundations.FND01.simpleEvaluation.{u,v} := by
  intro F _ K _ _ p a ha hp
  subst p
  let e := adjoinRootEquivAdjoin F ha.isIntegral
  have he : e (AdjoinRoot.root _) = AdjoinSimple.gen F a :=
    adjoinRootEquivAdjoin_apply_root F ha.isIntegral
  refine ⟨e, he, fun q => ?_⟩
  rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply e, he]
  exact (aeval_algebraMap_apply K (AdjoinSimple.gen F a) q).symm

theorem simpleEmbedding : Specs.JointFoundations.FND01.simpleEmbedding.{u,v,w} := by
  intro F _ K _ _ E _ p a ha hp σ b hb
  obtain ⟨e, he, _⟩ := simpleEvaluation p a ha hp
  rw [IsRoot, eval_map] at hb
  let L := AdjoinRoot.lift σ b hb
  refine ⟨L.comp e.symm.toRingEquiv.toRingHom, ⟨?_, ?_⟩, ?_⟩
  · apply RingHom.ext
    intro x
    change L (e.symm (algebraMap F F⟮a⟯ x)) = σ x
    rw [e.symm.commutes, AdjoinRoot.algebraMap_eq]
    exact AdjoinRoot.lift_of hb
  · change L (e.symm (AdjoinSimple.gen F a)) = b
    rw [← he, e.symm_apply_apply]
    exact AdjoinRoot.lift_root hb
  · rintro τ ⟨hσ, ht⟩
    have h : τ.comp e.toRingEquiv.toRingHom = L := by
      apply AdjoinRoot.ringHom_ext
      · rw [show L.comp (AdjoinRoot.of p) = σ from AdjoinRoot.lift_comp_of hb]
        apply RingHom.ext
        intro x
        change τ (e (AdjoinRoot.of p x)) = σ x
        rw [← AdjoinRoot.algebraMap_eq, e.commutes]
        exact DFunLike.congr_fun hσ x
      · change τ (e (AdjoinRoot.root p)) = L _
        rw [he, ht]
        exact (AdjoinRoot.lift_root hb).symm
    apply RingHom.ext
    intro x
    change τ x = L (e.symm x)
    rw [← h]
    change τ x = τ (e (e.symm x))
    rw [e.apply_symm_apply]

end JointFoundations.FND01
