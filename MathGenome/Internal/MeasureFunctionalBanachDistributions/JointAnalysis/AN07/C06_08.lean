import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C06_08
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C06_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.Schur
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.BasicSelection

namespace JointAnalysis.AN07.C06_08
open ExpandedFA.P1 C12DualPairSpec Filter Topology
universe u v
variable {𝕜 : Type u} {E : Type v} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private theorem matchTests (hi : ¬ FiniteDimensional 𝕜 E) (x : E) (hx : ‖x‖ ≤ 1)
    (F : Finset (E →L[𝕜] 𝕜)) :
    ∃ y : E, ‖y‖ = 1 ∧ ∀ f ∈ F, f y = f x := by
  obtain ⟨v, hv, hF⟩ := BasicSelection.unit_vector_in_kernels hi F
  let g : ℝ → ℝ := fun t => ‖x + (t : 𝕜) • v‖
  have hc : Continuous g :=
    (continuous_const.add (RCLike.continuous_ofReal.smul continuous_const)).norm
  have h0 : g 0 ≤ 1 := by simpa [g] using hx
  have h2 : 1 ≤ g 2 := by
    have h := norm_sub_le (x + ((2 : ℝ) : 𝕜) • v) x
    rw [add_sub_cancel_left, norm_smul, RCLike.norm_ofReal, hv, mul_one,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    unfold g
    linarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 2)
    hc.continuousOn (show 1 ∈ Set.Icc (g 0) (g 2) from ⟨h0, h2⟩)
  refine ⟨x + (t : 𝕜) • v, ht, fun f hf => ?_⟩
  simp [map_add, map_smul, hF f hf]

private theorem sphereNet (hi : ¬ FiniteDimensional 𝕜 E) (x : E) (hx : ‖x‖ ≤ 1) :
    ∃ s : Finset (E →L[𝕜] 𝕜) → E, (∀ F, ‖s F‖ = 1) ∧
      Tendsto (fun F => toWeakSpace 𝕜 E (s F)) atTop (𝓝 (toWeakSpace 𝕜 E x)) := by
  classical
  choose s hs he using matchTests hi x hx
  refine ⟨s, hs, ?_⟩
  let ev : WeakSpace 𝕜 E → (E →L[𝕜] 𝕜) → 𝕜 := fun y f => f ((toWeakSpace 𝕜 E).symm y)
  change Tendsto _ _ (@nhds _ (TopologicalSpace.induced ev inferInstance) _)
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  intro f
  change Tendsto (fun F => f (s F)) atTop (𝓝 (f x))
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop ({f} : Finset (E →L[𝕜] 𝕜))).mono
    fun F hF => (he F f (hF (Finset.mem_singleton_self f))).symm)

theorem nullNet : Spec.nullNet.{u} := by
  intro K _
  let X := lp (fun _ : ℕ => K) 1
  have hi : ¬ FiniteDimensional K X := by
    intro h
    let e : ℕ → X := fun i => lp.single 1 i (1 : K)
    let L : X →ₗ[K] (ℕ → K) := LinearMap.pi (lp.evalₗ (fun _ : ℕ => K) 1)
    have he : LinearIndependent K e := by
      apply LinearIndependent.of_comp L
      exact Pi.linearIndependent_single_one ℕ K
    exact Infinite.not_finite he.finite
  exact sphereNet hi 0 (by simp)

theorem noNullSequence : Spec.noNullSequence.{u} := by
  intro K _ X
  rintro ⟨s, hs, ht⟩
  have h := (Schur.schur K s 0 ht).norm
  simp only [hs, norm_zero] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

theorem sphereClosure : Spec.sphereClosure.{u,v} := by
  intro K X _ _ _ hi
  let W := DualPairTopologyValue K X (X →L[K] K) (topDualPairing K X)
  -- Keep the original topology for forming the continuous dual.
  let : TopologicalSpace X := PseudoMetricSpace.toUniformSpace.toTopologicalSpace
  apply Set.Subset.antisymm
  · apply @closure_minimal X W
    · exact fun _ h => le_of_eq h
    · exact (@lowerSemicontinuous_iff_isClosed_preimage X W ℝ _ (fun x => ‖x‖)).mp
        (C06_04.normLsc K X) 1
  · intro x hx
    obtain ⟨s, hs, ht⟩ := sphereNet hi x hx
    have hw : Tendsto s atTop (@nhds X W x) := by
      have eq : W = TopologicalSpace.induced (toWeakSpace K X)
          (instTopologicalSpaceWeakSpace K X) := by rfl
      rw [eq, nhds_induced, tendsto_comap_iff]
      exact ht
    exact @mem_closure_of_tendsto X W _ x _ s atTop inferInstance hw (Eventually.of_forall hs)

end JointAnalysis.AN07.C06_08
