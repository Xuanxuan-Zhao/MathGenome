import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C01_SCALE

open Filter
open scoped Topology ENNReal
namespace JointExpansions.AN15
universe u v
variable {P : Type u} {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ → P → E} {a b : ℕ → P → E} {ρ : ℕ → ℝ → ℝ}

theorem HasExpansion.recovery (ha : HasExpansion F a ρ) (N : ℕ) :
    Tendsto (fun h => uniformNorm (fun p =>
      (ρ N h)⁻¹ • (F h p - ∑ j ∈ Finset.range N, ρ j h • a j p) - a N p))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨hp, ht⟩ := ha.2.2 N
  apply ht.congr'
  filter_upwards [hp] with h hh
  dsimp [uniformNorm]
  rw [ENNReal.iSup_div]
  apply iSup_congr
  intro p
  rw [Finset.sum_range_succ, ← sub_sub, ← ENNReal.ofReal_div_of_pos hh]
  have eq (x y : E) : (ρ N h)⁻¹ • x - y = (ρ N h)⁻¹ • (x - ρ N h • y) := by
    rw [smul_sub, inv_smul_smul₀ hh.ne']
  rw [eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), div_eq_inv_mul]

omit [NormedSpace ℝ E] in
private theorem pointwise_limit {G : ℝ → P → E} {g : P → E}
    (ht : Tendsto (fun h => uniformNorm (fun p => G h p - g p))
      (𝓝[>] (0 : ℝ)) (𝓝 0)) (p : P) :
    Tendsto (fun h => G h p) (𝓝[>] (0 : ℝ)) (𝓝 (g p)) := by
  have hs : Tendsto (fun h => ENNReal.ofReal ‖G h p - g p‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun h => le_iSup (fun q => ENNReal.ofReal ‖G h q - g q‖) p)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hs

theorem HasExpansion.unique (ha : HasExpansion F a ρ) (hb : HasExpansion F b ρ) :
    a = b := by
  funext N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    funext p
    apply tendsto_nhds_unique_of_eventuallyEq
      (pointwise_limit (G := fun h p =>
        (ρ N h)⁻¹ • (F h p - ∑ j ∈ Finset.range N, ρ j h • a j p))
        (g := a N) (ha.recovery N) p)
      (pointwise_limit (G := fun h p =>
        (ρ N h)⁻¹ • (F h p - ∑ j ∈ Finset.range N, ρ j h • b j p))
        (g := b N) (hb.recovery N) p)
    apply Eventually.of_forall
    intro h
    have e : (∑ j ∈ Finset.range N, ρ j h • a j p) =
        ∑ j ∈ Finset.range N, ρ j h • b j p := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih j (Finset.mem_range.mp hj)]
    dsimp
    rw [e]

theorem hasExpansion_iff_uniformBigO (hs : IsScale ρ) (ha : ∀ j, uniformNorm (a j) < ⊤) :
    HasExpansion F a ρ ↔ ∀ N : ℕ, UniformBigO
      (fun h p => F h p - ∑ j ∈ Finset.range N, ρ j h • a j p) (ρ N) := by
  constructor
  · intro he N
    obtain ⟨hp, ht⟩ := he.2.2 N
    let M := (uniformNorm (a N)).toReal
    have hm : 0 ≤ M := ENNReal.toReal_nonneg
    refine ⟨hp, 1 + M, add_pos_of_pos_of_nonneg zero_lt_one hm, ?_⟩
    filter_upwards [hp, ht.eventually (gt_mem_nhds zero_lt_one)] with h hh hr
    have hr' := (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hh).ne'
      ENNReal.ofReal_ne_top).mp (le_of_lt hr)
    rw [one_mul] at hr'
    apply iSup_le
    intro p
    apply ENNReal.ofReal_le_ofReal
    have hb : ‖a N p‖ ≤ M := by
      apply (ENNReal.ofReal_le_ofReal_iff hm).mp
      unfold M
      rw [ENNReal.ofReal_toReal (ha N).ne]
      exact le_iSup (fun q => ENNReal.ofReal ‖a N q‖) p
    have hd := (ENNReal.ofReal_le_ofReal_iff hh.le).mp
      ((le_iSup (fun q => ENNReal.ofReal ‖F h q -
        ∑ j ∈ Finset.range (N + 1), ρ j h • a j q‖) p).trans hr')
    rw [Finset.sum_range_succ, ← sub_sub] at hd
    dsimp
    rw [add_mul, one_mul, mul_comm M]
    refine (norm_le_norm_sub_add _ (ρ N h • a N p)).trans (add_le_add hd ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left hb hh.le
  · intro hO
    refine ⟨hs, ha, fun N => ⟨(hs N).1, ?_⟩⟩
    obtain ⟨hp, C, hc, hb⟩ := hO (N + 1)
    have ht := ENNReal.Tendsto.const_mul (hs N).2
      (a := ENNReal.ofReal C) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hp, hb] with h hh hbound
    rw [ENNReal.ofReal_mul hc.le] at hbound
    simp only [uniformNorm, iSup_const, Real.norm_eq_abs, abs_of_pos hh,
      div_eq_mul_inv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbound bot_le

end JointExpansions.AN15
