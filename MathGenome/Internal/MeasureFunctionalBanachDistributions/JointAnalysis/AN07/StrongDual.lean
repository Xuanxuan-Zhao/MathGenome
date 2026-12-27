import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.StrongDual
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BoundedSets

noncomputable section
open Bornology Filter Topology
namespace JointAnalysis.AN07.StrongDual
open StrongDualSpec

abbrev q : qSignature := @qValue
abbrev Bidual : bidualSignature := @bidualValue
abbrev J : jSignature := @jValue
abbrev Semireflexive : propertySignature := @semiValue
abbrev Reflexive : propertySignature := @reflexiveValue

theorem formula : FormulaStatement := by
  intro 𝕜 E _ _ _ _ B hB f
  have bound (g : StrongDual 𝕜 E) : BddAbove (Set.range fun x : B => ‖g x‖) := by
    obtain ⟨r, hr⟩ := (NormedSpace.image_isVonNBounded_iff 𝕜).mp (hB.image g)
    exact ⟨r, by rintro _ ⟨x, rfl⟩; exact hr _ x.property⟩
  refine ⟨bound f, ?_⟩
  unfold qValue
  exact Seminorm.iSup_apply (Seminorm.bddAbove_range_iff.mpr bound)

theorem empty : EmptyStatement := by
  intro 𝕜 E _ _ _ _
  ext f
  rw [(formula 𝕜 E ∅ (isVonNBounded_empty 𝕜 E) f).2, Real.iSup_of_isEmpty]
  rfl

theorem separatedLCS : SeparatedLCSStatement := by
  intro 𝕜 E _ _ _ _ _
  exact ⟨inferInstance, ⟨inferInstance, inferInstance⟩, inferInstance⟩

theorem evaluation : EvaluationStatement := by
  intro 𝕜 E _ _ _ _ _ x
  exact continuous_eval_const x

/-- Shrinking the ball first makes the upper bound strict even when
the supremum is not attained. -/
theorem generates : GeneratesStatement := by
  intro 𝕜 E _ _ _ _
  let p : SeminormFamily 𝕜 (StrongDual 𝕜 E) (Tests 𝕜 E) :=
    fun B => qValue 𝕜 E B.val
  apply (SeminormFamily.withSeminorms_iff_nhds_eq_iInf p).2
  apply le_antisymm
  · refine le_iInf fun B => tendsto_iff_comap.mp (Metric.tendsto_nhds.mpr ?_)
    intro ε hε
    have : Nonempty B.val := B.property.2.to_subtype
    filter_upwards [ContinuousLinearMap.eventually_nhds_zero_mapsTo
      (σ := RingHom.id 𝕜) B.property.1
      (Metric.ball_mem_nhds (0 : 𝕜) (half_pos hε))] with f hf
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (apply_nonneg (p B) f)]
    change qValue 𝕜 E B.val f < ε
    rw [(formula 𝕜 E _ B.property.1 f).2]
    refine lt_of_le_of_lt (ciSup_le fun x => ?_) (half_lt_self hε)
    simpa only [Metric.mem_ball, dist_zero_right] using
      (show dist (f x) 0 ≤ ε / 2 from (Metric.mem_ball.mp (hf x.property)).le)
  · apply (ContinuousLinearMap.hasBasis_nhds_zero_of_basis
      (σ := RingHom.id 𝕜) (E := E) (Metric.nhds_basis_ball (x := (0 : 𝕜)))).ge_iff.mpr
    rintro ⟨B, ε⟩ ⟨hB, hε⟩
    by_cases h : B.Nonempty
    · let i : Tests 𝕜 E := ⟨B, hB, h⟩
      apply mem_iInf_of_mem i
      filter_upwards [Metric.tendsto_nhds.mp
        (tendsto_comap (f := ⇑(p i)) (x := 𝓝 0)) ε hε] with f hf
      intro x hx
      rw [Metric.mem_ball, dist_zero_right]
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (apply_nonneg (p i) f)] at hf
      obtain ⟨hb, he⟩ := formula 𝕜 E B hB f
      refine lt_of_le_of_lt ?_ hf
      change ‖f x‖ ≤ qValue 𝕜 E B f
      rw [he]
      exact le_ciSup hb (⟨x, hx⟩ : B)
    · exact Filter.univ_mem' fun f x hx => (h ⟨x, hx⟩).elim

end JointAnalysis.AN07.StrongDual
