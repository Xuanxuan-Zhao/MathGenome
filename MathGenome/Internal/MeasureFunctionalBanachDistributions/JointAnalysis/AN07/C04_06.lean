import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C04_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C04_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.WeakProjection

namespace JointAnalysis.AN07.C04_06

theorem restriction : Spec.restriction := by
  intro 𝕜 E _ _ _ _ _ _ _ h M
  let i := WeakSpace.map M.subtypeL
  refine ⟨le_antisymm (continuous_iff_le_induced.mp i.continuous) ?_⟩
  apply continuous_id_iff_le.mp
  suffices htest : ∀ {X : Type _} [TopologicalSpace X] (g : X → WeakSpace 𝕜 M),
      Continuous (i ∘ g) → Continuous g from
    @htest (WeakSpace 𝕜 M) (TopologicalSpace.induced i inferInstance) id continuous_induced_dom
  intro X _ g hg
  apply WeakBilin.continuous_of_continuous_eval (topDualPairing 𝕜 M).flip
  intro f
  obtain ⟨F, he⟩ := C04_01.continuousExtension 𝕜 E h M f
  exact ((WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip F).comp hg).congr
    (fun x => he ((toWeakSpace 𝕜 M).symm (g x)))

theorem dual : Spec.dual := by
  intro 𝕜 E _ _ _ _ M
  let P : ((E ⧸ M) →L[𝕜] 𝕜) →ₗ[𝕜] (E →L[𝕜] 𝕜) :=
    { toFun := fun g => g.comp M.mkQL
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨P, fun _ _ => rfl, ?_, ?_⟩
  · intro f g he
    ext z
    obtain ⟨x, rfl⟩ := M.mkQ_surjective z
    exact DFunLike.congr_fun he x
  · intro f
    constructor
    · rintro ⟨g, rfl⟩ x hx
      change g (M.mkQ x) = 0
      rw [show M.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero M).mpr hx, map_zero]
    · intro hf
      exact ⟨M.liftQL f (fun {x} hx => hf x hx), rfl⟩

theorem quotient : Spec.quotient := by
  intro 𝕜 E _ _ _ _ M
  apply (WeakProjection.openness 𝕜 E M).isQuotientMap (WeakSpace.map M.mkQL).continuous
  intro z
  obtain ⟨x, hx⟩ := M.mkQ_surjective ((toWeakSpace 𝕜 (E ⧸ M)).symm z)
  exact ⟨toWeakSpace 𝕜 E x, hx⟩

end JointAnalysis.AN07.C04_06
