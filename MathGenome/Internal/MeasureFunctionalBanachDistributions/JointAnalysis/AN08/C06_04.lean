import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C06_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.PiSeries
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.AP.TraceObstruction

open scoped TensorProduct
open Filter Topology
namespace JointAnalysis.AN08.C06_04
open AN07 C06_01

variable (𝕜 X Y : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y]

theorem cost_glb (u : Projective 𝕜 X Y) :
    IsGLB {r : ℝ | ∃ (x : ℕ → X) (y : ℕ → Y),
      HasSum (fun i => inclusion true 𝕜 X Y (x i ⊗ₜ[𝕜] y i)) u ∧
      Summable (fun i => ‖x i‖ * ‖y i‖) ∧
      (∑' i, ‖x i‖ * ‖y i‖) = r} ‖u‖ := by
  constructor
  · rintro _ ⟨x,y,hs,hc,rfl⟩
    apply hs.norm_le_of_bounded hc.hasSum
    intro i
    refine ((inclusion true 𝕜 X Y).norm_map (x i ⊗ₜ[𝕜] y i)).le.trans ?_
    exact TensorEstimates.projective_le_cost (normSeminorm 𝕜 X) (normSeminorm 𝕜 Y)
      (TensorEstimates.single_cost _ _ (x i) (y i))
  · intro b hb
    by_contra! h
    obtain ⟨x,y,hs,hc,ht⟩ := PiSeries.exists_series 𝕜 X Y u (b - ‖u‖) (sub_pos.mpr h)
    rw [add_sub_cancel] at ht
    exact ht.not_ge (hb ⟨x,y,hs,hc,rfl⟩)

theorem exists_null_series (u : Projective 𝕜 X Y) :
    ∃ (x : ℕ → X) (y : ℕ → Y),
      HasSum (fun i => inclusion true 𝕜 X Y (x i ⊗ₜ[𝕜] y i)) u ∧
      Summable (fun i => ‖x i‖ * ‖y i‖) ∧
      Summable (fun i => ‖x i‖) ∧ Tendsto y atTop (𝓝 0) := by
  obtain ⟨x,y,hs,hc,_⟩ := PiSeries.exists_series 𝕜 X Y u 1 one_pos
  obtain ⟨w,hw,ht,hd⟩ := ExpandedFA.AP.summable_div_null_weights
    (fun i => mul_nonneg (norm_nonneg (x i)) (norm_nonneg (y i))) hc
  let a := fun i => ((‖y i‖ / w i : ℝ) : 𝕜)
  let z := fun i => ((w i / ‖y i‖ : ℝ) : 𝕜) • y i
  have hz (i) : a i • z i = y i := by
    by_cases h : y i = 0
    · simp [z,h]
    unfold a z
    rw [smul_smul, ← RCLike.ofReal_mul, div_mul_div_cancel₀ (hw i).ne',
      div_self (norm_ne_zero_iff.mpr h), RCLike.ofReal_one, one_smul]
  refine ⟨fun i => a i • x i,z,?_,?_,?_,?_⟩
  · simp only [TensorProduct.smul_tmul, hz]
    exact hs
  · apply hc.congr
    intro i
    change ‖x i‖ * ‖y i‖ = ‖a i • x i‖ * ‖z i‖
    rw [norm_smul, mul_comm ‖a i‖, mul_assoc, ← norm_smul (a i) (z i), hz]
  · apply hd.congr
    intro i
    simp only [norm_smul, a, RCLike.norm_ofReal,
      abs_of_nonneg (div_nonneg (norm_nonneg _) (hw i).le)]
    rw [mul_comm (_ / _), mul_div_assoc]
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ ht
    intro i
    change ‖z i‖ ≤ w i
    unfold z
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (div_nonneg (hw i).le (norm_nonneg _))]
    by_cases h : ‖y i‖ = 0
    · simp [h, (hw i).le]
    exact (div_mul_cancel₀ _ h).le

theorem representations : C06_04Spec.representations := by
  intro K E F _ _ _ _ _ _ _ c h j u
  exact ⟨cost_glb K E F u, exists_null_series K E F u⟩

end JointAnalysis.AN08.C06_04
