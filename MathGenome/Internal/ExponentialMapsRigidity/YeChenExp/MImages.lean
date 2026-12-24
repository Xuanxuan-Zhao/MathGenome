import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MImages
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.SchwarzPick

noncomputable section

open Filter Function Set
open scoped Topology

namespace YeChenExp

abbrev SourceDiskData := Specs.YeChenExp.MImages.SourceDiskData
abbrev IsSourceDiskHistory := Specs.YeChenExp.MImages.IsSourceDiskHistory
abbrev sourceImage := Specs.YeChenExp.MImages.sourceImage
abbrev sourceTransition := Specs.YeChenExp.MImages.sourceTransition
abbrev sourceHyperbolicDeriv := Specs.YeChenExp.MImages.sourceHyperbolicDeriv
abbrev sourceHyperbolicDerivLimit := Specs.YeChenExp.MImages.sourceHyperbolicDerivLimit
abbrev IsSourceImageLimit := Specs.YeChenExp.MImages.IsSourceImageLimit
abbrev SourceCapHypotheses := Specs.YeChenExp.MImages.SourceCapHypotheses

theorem sourceImage_factor : Specs.YeChenExp.MImages.sourceImage_factor_type := by
  intro c r H n i hr hi
  have hr' : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  funext z
  change (f c)^[H.q n - 0] (H.chart n (H.q n) z) / (r n : ℂ) =
    (f c)^[i] ((r n : ℂ) * ((f c)^[H.q n - i] (H.chart n (H.q n) z) / (r n : ℂ))) /
      (r n : ℂ)
  rw [mul_div_cancel₀ _ hr', ← Function.iterate_add_apply, Nat.sub_zero,
    Nat.add_sub_of_le hi]

theorem sourceTransition_on_disk : Specs.YeChenExp.MImages.sourceTransition_on_disk_type := by
  intro c Γ m H n i hi hadm hq hpair
  let q := H.q n
  let F := (f c)^[q - i]
  have hF : Differentiable ℂ F :=
    (Complex.differentiable_exp.const_mul c : Differentiable ℂ (f c)).iterate _
  have htarget : MapsTo F (lagPiece c Γ (H.x n) q m q) (lagPiece c Γ (H.x n) q m i) := by
    have hboundary : F '' (puzzleBoundaryAt c Γ (m + q))ᶜ ⊆
        (puzzleBoundaryAt c Γ (m + i))ᶜ := by
      rintro _ ⟨z, hz, rfl⟩
      change (f c)^[m + q] z ∉ Γ at hz
      change (f c)^[m + i] ((f c)^[q - i] z) ∉ Γ
      rwa [← Function.iterate_add_apply, show m + i + (q - i) = m + q by omega]
    have hmark : F (lagPoint c (H.x n) q q) = lagPoint c (H.x n) q i := by
      change (f c)^[q - i] ((f c)^[q - q] (H.x n)) = (f c)^[q - i] (H.x n)
      simp
    intro z hz
    have himage := hF.continuous.continuousOn.mapsTo_connectedComponentIn (hadm q le_rfl) hz
    rw [hmark] at himage
    exact connectedComponentIn_mono _ hboundary himage
  have hmaps := htarget.comp hq.1.2.2.1
  refine ⟨⟨Metric.isOpen_ball, ?_⟩, hpair.1.2.2.2.1.comp hmaps, ?_⟩
  · intro z hz
    exact (hpair.1.2.1.2 _ (hmaps hz)).comp z
      ((hF _).comp z (hq.1.1.2 z hz))
  · exact lagTransition_zero c Γ (H.x n) q m q i _ _ _ _ hi le_rfl hq hpair

theorem tendsto_sourceHyperbolicDeriv :
    Specs.YeChenExp.MImages.tendsto_sourceHyperbolicDeriv_type := by
  intro c μ Γ U r m H hH i hi z hz
  have hz' : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hpos : 0 < 1 - ‖z‖ ^ 2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz' (by omega))
  have hmem : ∀ᶠ n in Specs.YeChenExp.Limits.freeFilter U,
      sourceHyperbolicDeriv c H n (i n) z ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hH.2.2.2.1, hi] with n hn hni
    obtain ⟨hhol, hmaps, _⟩ :=
      sourceTransition_on_disk c Γ m H n (i n) hni.2 hn.2.1
        (hn.2.2 _ le_rfl) (hn.2.2 _ hni.2)
    have hp : 0 < 1 - ‖sourceTransition c H n (i n) z‖ ^ 2 := by
      exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg _)
        (mem_ball_zero_iff.mp (hmaps hz)) (by omega))
    have hbound := D12Complex.SchwarzPick.derivative_le
      (sourceTransition c H n (i n)) hhol hmaps z hz
    change 0 ≤ (1 - ‖z‖ ^ 2) * ‖deriv (sourceTransition c H n (i n)) z‖ /
      (1 - ‖sourceTransition c H n (i n) z‖ ^ 2) ∧
      (1 - ‖z‖ ^ 2) * ‖deriv (sourceTransition c H n (i n)) z‖ /
      (1 - ‖sourceTransition c H n (i n) z‖ ^ 2) ≤ 1
    rw [mul_div_assoc]
    exact ⟨mul_nonneg hpos.le (div_nonneg (norm_nonneg _) hp.le),
      by simpa only [mul_comm] using (le_div_iff₀ hpos).mp hbound⟩
  let F := U.1.map (fun n => sourceHyperbolicDeriv c H n (i n) z)
  have hF : Icc (0 : ℝ) 1 ∈ F := hmem
  obtain ⟨L, _, hL⟩ := isCompact_Icc.ultrafilter_le_nhds' F hF
  have hlim : Tendsto (fun n => sourceHyperbolicDeriv c H n (i n) z)
      (Specs.YeChenExp.Limits.freeFilter U) (𝓝 L) := hL
  let : NeBot (Specs.YeChenExp.Limits.freeFilter U) := U.1.neBot
  exact tendsto_nhds_limUnder ⟨L, hlim⟩

end YeChenExp
