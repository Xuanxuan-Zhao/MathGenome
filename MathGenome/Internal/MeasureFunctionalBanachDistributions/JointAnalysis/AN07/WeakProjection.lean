import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.WeakProjection
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.WeakModels
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace JointAnalysis.AN07.WeakProjection

open ExpandedFA.P1.C12DualPairSpec
open scoped Topology

variable {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- Each coordinate composed with W is a test for the original topology. -/
private theorem weakContinuous [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [T2Space F]
    [FiniteDimensional 𝕜 F] (W : E →L[𝕜] F) :
    Continuous (W ∘ (toWeakSpace 𝕜 E).symm) := by
  let e := (Module.finBasis 𝕜 F).equivFun.toContinuousLinearEquiv
  have h : Continuous (e ∘ W ∘ (toWeakSpace 𝕜 E).symm) := by
    apply continuous_pi
    intro i
    exact WeakBilin.eval_continuous (topDualPairing 𝕜 E).flip
      ((ContinuousLinearMap.proj i).comp (e.toContinuousLinearMap.comp W))
  simpa only [Function.comp_assoc, Function.comp_def, ContinuousLinearEquiv.symm_apply_apply]
    using e.symm.continuous.comp h

theorem finiteProjection : Spec.finiteProjection := by
  intro 𝕜 E _ _ _ _ M ι _ V R L
  have hL : IsClosed (L : Set V.range) := L.closed_of_finiteDimensional
  have hker : M ≤ (L.mkQL.comp R).ker := by
    intro x hx
    change L.mkQ (R x) = 0
    exact (Submodule.Quotient.mk_eq_zero L).mpr ⟨x, hx, rfl⟩
  -- Descending the composite makes every coordinate pullback vanish on M.
  let W := M.liftQL (L.mkQL.comp R) hker
  refine ⟨W, fun _ => rfl, weakContinuous W, ?_⟩
  intro B hB
  refine ⟨L.isOpenQuotientMap_mkQ.isOpenMap _ (hB.preimage continuous_subtype_val), ?_⟩
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨R x, hx, rfl⟩
  · obtain ⟨x, rfl⟩ := M.mkQ_surjective z
    rintro ⟨b, hb, he⟩
    obtain ⟨m, hm, h⟩ := (Submodule.Quotient.eq L).mp
      (show L.mkQ (R x) = L.mkQ b from he.symm)
    refine ⟨x - m, ?_, (Submodule.Quotient.eq M).mpr ?_⟩
    · have hr : R (x - m) = b := by
        rw [map_sub, show R m = R x - b from h, sub_sub_cancel]
      change (R (x - m) : (ι → 𝕜)) ∈ B
      rw [hr]
      exact hb
    · rw [sub_right_comm, sub_self, zero_sub]
      exact M.neg_mem hm

theorem openness : Spec.openness := by
  intro 𝕜 E _ _ _ _ M U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  let a := (toWeakSpace 𝕜 E).symm x
  have hu : @IsOpen E (DualPairTopologyValue 𝕜 E _ (topDualPairing 𝕜 E))
      (toWeakSpace 𝕜 E ⁻¹' U) :=
    ⟨U, hU, rfl⟩
  obtain ⟨⟨s, ε⟩, hε, hs⟩ :=
    (WeakModels.finiteBasis 𝕜 E _ (topDualPairing 𝕜 E) a).mem_iff.mp
      (@IsOpen.mem_nhds E (DualPairTopologyValue 𝕜 E _ (topDualPairing 𝕜 E)) _ _ hu (show a ∈ toWeakSpace 𝕜 E ⁻¹' U from hx))
  change 0 < ε at hε
  let V : E →L[𝕜] (s → 𝕜) := ContinuousLinearMap.pi fun i : s => i.val
  let B := Metric.ball (V a) ε
  obtain ⟨W, _, hc, h⟩ := finiteProjection 𝕜 E M s V
  obtain ⟨ho, he⟩ := h B Metric.isOpen_ball
  have hopen : IsOpen ((toWeakSpace 𝕜 (E ⧸ M)).symm ⁻¹' (M.mkQ '' (V ⁻¹' B))) := by
    rw [he]
    exact ho.preimage hc
  refine Filter.mem_of_superset (hopen.mem_nhds ?_) ?_
  · exact ⟨a, Metric.mem_ball_self hε, rfl⟩
  · rintro z ⟨y, hy, hz⟩
    refine ⟨toWeakSpace 𝕜 E y, hs ?_, hz⟩
    intro f hf
    have ht := (dist_pi_lt_iff hε).mp (Metric.mem_ball.mp
      (show V y ∈ Metric.ball (V a) ε from hy)) ⟨f, hf⟩
    change ‖f (y - a)‖ < ε
    rw [map_sub, ← dist_eq_norm]
    exact ht

end JointAnalysis.AN07.WeakProjection
