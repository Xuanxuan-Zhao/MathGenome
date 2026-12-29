import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_LEBESGUE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Cardinals
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.ProjectionBound

noncomputable section
namespace JointExpansions.AN13

universe u v

theorem lebesgueProjection {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (V : Submodule 𝕜 X) (P : X →L[𝕜] X) (hP : LinearMap.IsProj V P)
    (f : X) : ‖f - P f‖ ≤ (1 + ‖P‖) * Metric.infDist f (V : Set X) :=
  projectionBound V P hP f

variable (𝕂 : Type*) [RCLike 𝕂] {a b : ℝ} {n : ℕ} (x : Fin (n+1) → Set.Icc a b)

theorem interpolationCLM_apply (f : C(Set.Icc a b, 𝕂)) :
    interpolationCLM 𝕂 x f = intervalInterpolant 𝕂 x f := by
  simp [interpolationCLM, intervalInterpolant]

theorem interpolationCLM_eval (f : C(Set.Icc a b, 𝕂)) (t : Set.Icc a b) :
    interpolationCLM 𝕂 x f t = ∑ j, f (x j) * cardinalFun 𝕂 x j t := by
  rw [interpolationCLM_apply, intervalInterpolant, ContinuousMap.sum_apply]
  rfl

theorem cardinalFun_ofReal (j : Fin (n+1)) (t : Set.Icc a b) :
    (cardinalFun ℝ x j t : 𝕂) = cardinalFun 𝕂 x j t := by
  simp only [cardinalFun_product, RCLike.ofReal_real_eq_id, id_eq,
    RCLike.ofReal_prod, RCLike.ofReal_div, RCLike.ofReal_sub]

/-- Clip the polynomial through the real signs before embedding it in the scalar field. -/
private theorem signTest (hx : Function.Injective x) (t : Set.Icc a b) :
    ∃ f : C(Set.Icc a b, 𝕂), ‖f‖ ≤ 1 ∧
      interpolationCLM 𝕂 x f t = ((∑ j, ‖cardinalFun 𝕂 x j t‖ : ℝ) : 𝕂) := by
  let s := fun j => if 0 ≤ cardinalFun ℝ x j t then (1 : ℝ) else -1
  let p := intervalRestrict ℝ a b (nodalInterpolant ℝ x s)
  have hp (j) : p (x j) = s j :=
    ((nodalInterpolant_iff ℝ x hx s _).mpr rfl).2 j
  let f : C(Set.Icc a b, 𝕂) :=
    ⟨fun u => ((max (-1) (min 1 (p u)) : ℝ) : 𝕂),
      RCLike.continuous_ofReal.comp (continuous_const.max
        (continuous_const.min p.continuous))⟩
  refine ⟨f, (ContinuousMap.norm_le f zero_le_one).mpr ?_, ?_⟩
  · intro u
    change ‖((max (-1) (min 1 (p u)) : ℝ) : 𝕂)‖ ≤ 1
    rw [RCLike.norm_ofReal, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  rw [interpolationCLM_eval, RCLike.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hf : f (x j) = (s j : 𝕂) := by
    change ((max (-1) (min 1 (p (x j))) : ℝ) : 𝕂) = _
    rw [hp]
    unfold s
    split <;> norm_num
  rw [hf, ← cardinalFun_ofReal, RCLike.norm_ofReal, ← RCLike.ofReal_mul]
  unfold s
  split
  · rename_i h
    rw [one_mul, abs_of_nonneg h]
  · rename_i h
    rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

theorem interpolationCLM_norm (hx : Function.Injective x) :
    IsGreatest (Set.range fun t => ∑ j, ‖cardinalFun 𝕂 x j t‖) ‖interpolationCLM 𝕂 x‖ := by
  let L := fun t => ∑ j, ‖cardinalFun 𝕂 x j t‖
  have hL : Continuous L :=
    continuous_finsetSum _ fun j _ => (cardinalFun 𝕂 x j).continuous.norm
  obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMaxOn
    ⟨x 0, Set.mem_univ _⟩ hL.continuousOn
  have hmax (u) : L u ≤ L t := ht (Set.mem_univ u)
  have hpos : 0 ≤ L t := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have upper : ‖interpolationCLM 𝕂 x‖ ≤ L t := by
    apply ContinuousLinearMap.opNorm_le_bound _ hpos
    intro f
    apply (ContinuousMap.norm_le _ (mul_nonneg hpos (norm_nonneg f))).mpr
    intro u
    rw [interpolationCLM_eval]
    refine (norm_sum_le _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (hmax u) (norm_nonneg f)))
    unfold L
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)
  have lower : L t ≤ ‖interpolationCLM 𝕂 x‖ := by
    obtain ⟨f, hf, he⟩ := signTest 𝕂 x hx t
    calc
      L t = ‖interpolationCLM 𝕂 x f t‖ := by
        rw [he, RCLike.norm_ofReal, abs_of_nonneg hpos]
      _ ≤ ‖interpolationCLM 𝕂 x f‖ := ContinuousMap.norm_coe_le_norm _ _
      _ ≤ ‖interpolationCLM 𝕂 x‖ * ‖f‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖interpolationCLM 𝕂 x‖ := mul_le_of_le_one_right (norm_nonneg (interpolationCLM 𝕂 x)) hf
  refine ⟨⟨t, le_antisymm lower upper⟩, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact (hmax u).trans lower

theorem lebesgueInterpolation (hx : Function.Injective x) :
    (∀ f, interpolationCLM 𝕂 x f = intervalInterpolant 𝕂 x f) ∧
    LinearMap.IsProj (intervalPoly 𝕂 a b n) (interpolationCLM 𝕂 x) ∧
    IsGreatest (Set.range fun t => ∑ j, ‖cardinalFun 𝕂 x j t‖) ‖interpolationCLM 𝕂 x‖ ∧
    ∀ f, ‖f - intervalInterpolant 𝕂 x f‖ ≤
      (1 + ‖interpolationCLM 𝕂 x‖) * Metric.infDist f (intervalPoly 𝕂 a b n : Set _) := by
  have hP : LinearMap.IsProj (intervalPoly 𝕂 a b n) (interpolationCLM 𝕂 x) := by
    constructor
    · intro f
      exact ((intervalInterpolant_iff 𝕂 x hx f _).mpr (interpolationCLM_apply 𝕂 x f)).1
    · intro f hf
      rw [interpolationCLM_apply, intervalInterpolant_reproduce 𝕂 x hx f hf]
  refine ⟨interpolationCLM_apply 𝕂 x, hP, interpolationCLM_norm 𝕂 x hx, fun f => ?_⟩
  rw [← interpolationCLM_apply]
  exact lebesgueProjection _ _ hP f

end JointExpansions.AN13
