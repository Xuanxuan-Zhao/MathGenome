import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C06_06
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Analysis.Normed.Module.HahnBanach

noncomputable section
namespace JointAnalysis.AN08
open MeasureTheory Set Filter
open scoped ENNReal
universe u v
variable {𝕜 : Type u} [RCLike 𝕜] {Ω : Type v} [MeasurableSpace Ω]
  {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private def cut {s : Set Ω} (hs : MeasurableSet s) :
    Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 p μ where
  toFun x := ((Lp.memLp x).indicator hs.nullMeasurableSet).toLp _
  map_add' x y := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (x+y)).indicator hs.nullMeasurableSet),
      Lp.coeFn_add x y, Lp.coeFn_add (((Lp.memLp x).indicator hs.nullMeasurableSet).toLp _)
        (((Lp.memLp y).indicator hs.nullMeasurableSet).toLp _),
      MemLp.coeFn_toLp ((Lp.memLp x).indicator hs.nullMeasurableSet),
      MemLp.coeFn_toLp ((Lp.memLp y).indicator hs.nullMeasurableSet)] with a ha hb hc hd he
    by_cases h : a ∈ s <;>
      simp only [ha, hc, Pi.add_apply, hd, he, hb, Set.indicator, h, ite_true, ite_false]
    exact (zero_add _).symm
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • x)).indicator hs.nullMeasurableSet),
      Lp.coeFn_smul c x, Lp.coeFn_smul c (((Lp.memLp x).indicator hs.nullMeasurableSet).toLp _),
      MemLp.coeFn_toLp ((Lp.memLp x).indicator hs.nullMeasurableSet)] with a ha hb hc hd
    by_cases h : a ∈ s <;>
      simp only [RingHom.id_apply, ha, hc, Pi.smul_apply, hd, hb, Set.indicator, h, ite_true, ite_false]
    exact (smul_zero _).symm

omit [Fact (1 ≤ p)] in
private theorem cut_ae {s : Set Ω} (hs : MeasurableSet s) (x : Lp 𝕜 p μ) :
    ⇑(cut hs x) =ᵐ[μ] s.indicator x :=
  MemLp.coeFn_toLp ((Lp.memLp x).indicator hs.nullMeasurableSet)

private theorem cut_bound {I : Type*} [Fintype I] {s : I → Set Ω}
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Function.onFun Disjoint s))
    (hu : ⋃ i, s i = univ) (hp : p ≠ ∞) (x y : Lp 𝕜 p μ)
    (h : ∀ i, ‖cut (hs i) x‖ ≤ ‖cut (hs i) y‖) : ‖x‖ ≤ ‖y‖ := by
  have h0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have ht := ENNReal.toReal_pos h0 hp
  have eq (z : Lp 𝕜 p μ) (i : I) :
      ‖cut (hs i) z‖ₑ = (∫⁻ a in s i, ‖z a‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
    rw [Lp.enorm_def, eLpNorm_congr_ae (cut_ae _ _),
      eLpNorm_indicator_eq_eLpNorm_restrict (hs i).nullMeasurableSet,
      eLpNorm_eq_lintegral_rpow_enorm_toReal h0 hp (Lp.aestronglyMeasurable z).restrict]
  rw [Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top y)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 hp (Lp.aestronglyMeasurable x),
      eLpNorm_eq_lintegral_rpow_enorm_toReal h0 hp (Lp.aestronglyMeasurable y)]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  have split (f : Ω → ℝ≥0∞) := lintegral_iUnion (μ := μ) hs hd f
  simp only [hu, Measure.restrict_univ] at split
  rw [split, split (fun a => ‖y a‖ₑ ^ p.toReal)]
  apply ENNReal.tsum_le_tsum
  intro i
  rw [← ENNReal.rpow_le_rpow_iff (one_div_pos.mpr ht), ← eq, ← eq]
  exact enorm_le_iff_norm_le.mpr (h i)

private theorem functional (v : Lp 𝕜 p μ) :
    ∃ l : Lp 𝕜 p μ →ₗ[𝕜] 𝕜, (∀ x, ‖l x • v‖ ≤ ‖x‖) ∧ l v • v = v := by
  by_cases hv : v = 0
  · exact ⟨0, by simp [hv], by simp [hv]⟩
  have hn := norm_ne_zero_iff.mpr hv
  obtain ⟨g, hg, he⟩ := exists_dual_vector 𝕜 v hn
  have h : (‖v‖ : 𝕜) ≠ 0 := by exact_mod_cast hn
  refine ⟨(‖v‖ : 𝕜)⁻¹ • g.toLinearMap, fun x => ?_, ?_⟩
  · change ‖((‖v‖ : 𝕜)⁻¹ * g x) • v‖ ≤ ‖x‖
    rw [norm_smul, norm_mul, norm_inv, RCLike.norm_ofReal, abs_norm, mul_comm _ ‖g x‖,
      mul_assoc, inv_mul_cancel₀ hn, mul_one]
    simpa [hg] using g.le_opNorm x
  · change ((‖v‖ : 𝕜)⁻¹ * g v) • v = v
    rw [he, inv_mul_cancel₀ h, one_smul]

omit [Fact (1 ≤ p)] in
private theorem cell_vector {J : Type*} (g : J → Lp 𝕜 p μ)
    {s : Set Ω} (hs : MeasurableSet s) (c : J → 𝕜)
    (hc : ∀ j, ∀ᵐ a ∂μ, a ∈ s → g j a = c j) :
    ∃ v : Lp 𝕜 p μ, cut hs v = v ∧ ∀ j, ∃ b : 𝕜, cut hs (g j) = b • v := by
  by_cases h : ∃ j, c j ≠ 0
  · obtain ⟨k, hk⟩ := h
    refine ⟨cut hs (g k), ?_, fun j => ⟨c j / c k, ?_⟩⟩
    · apply Lp.ext
      filter_upwards [cut_ae hs (cut hs (g k)), cut_ae hs (g k)] with a ha hb
      by_cases hx : a ∈ s <;> simp [ha, hb, hx]
    · apply Lp.ext
      filter_upwards [cut_ae hs (g j), cut_ae hs (g k), hc j, hc k,
        Lp.coeFn_smul (c j / c k) (cut hs (g k))] with a ha hb hj hka hm
      by_cases hx : a ∈ s
      · simp [ha, hm, hb, hx, hj hx, hka hx, div_mul_cancel₀ _ hk]
      · simp [ha, hm, hb, hx]
  · push Not at h
    refine ⟨0, map_zero _, fun j => ⟨0, ?_⟩⟩
    rw [zero_smul]
    apply Lp.ext
    filter_upwards [cut_ae hs (g j), hc j, Lp.coeFn_zero 𝕜 p μ] with a ha hj hz
    refine Eq.trans ?_ hz.symm
    by_cases hx : a ∈ s
    · simp [ha, hx, hj hx, h]
    · simp [ha, hx]

private theorem partition_projection {J I : Type*} [Fintype I]
    (g : J → Lp 𝕜 p μ) (hp : p ≠ ∞) {s : I → Set Ω}
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Function.onFun Disjoint s))
    (hu : ⋃ i, s i = univ) (c : I → J → 𝕜)
    (hc : ∀ i j, ∀ᵐ a ∂μ, a ∈ s i → g j a = c i j) :
    ∃ F ∈ finiteRank 𝕜 (Lp 𝕜 p μ) (Lp 𝕜 p μ), ‖F‖ ≤ 1 ∧ ∀ j, F (g j) = g j := by
  classical
  choose v hv hgen using fun i => cell_vector g (hs i) (c i) (hc i)
  choose l hl hfix using fun i => functional (v i)
  let T : Lp 𝕜 p μ →ₗ[𝕜] Lp 𝕜 p μ :=
    ∑ i, ((l i).comp (cut (hs i))).smulRight (v i)
  have formula (x : Lp 𝕜 p μ) :
      T x = ∑ i, l i (cut (hs i) x) • v i := by
    simp [T, LinearMap.sum_apply]
  have local_eq (i : I) (x : Lp 𝕜 p μ) :
      cut (hs i) (T x) = l i (cut (hs i) x) • v i := by
    rw [formula, map_sum, Finset.sum_eq_single i]
    · rw [map_smul, hv]
    · intro j _ hji
      have hz : cut (hs i) (v j) = 0 := by
        apply Lp.ext
        filter_upwards [cut_ae (hs i) (v j), cut_ae (hs j) (v j),
          Lp.coeFn_zero 𝕜 p μ] with a ha hb hz
        refine ha.trans (Eq.trans ?_ hz.symm)
        by_cases hi : a ∈ s i
        · have hj := Set.disjoint_left.mp (hd (Ne.symm hji)) hi
          rw [hv j, indicator_of_notMem hj] at hb
          simp [hi, hb]
        · simp [hi]
      rw [map_smul, hz, smul_zero]
    · simp
  have bound (x : Lp 𝕜 p μ) : ‖T x‖ ≤ 1 * ‖x‖ := by
    rw [one_mul]
    apply cut_bound hs hd hu hp
    intro i
    rw [local_eq]
    exact hl i _
  refine ⟨T.mkContinuous 1 bound, ?_, T.mkContinuous_norm_le zero_le_one bound, ?_⟩
  · rw [mem_finiteRank_iff]
    change FiniteDimensional 𝕜 (LinearMap.range T)
    have sub : LinearMap.range T ≤ Submodule.span 𝕜 (range v) := by
      rintro _ ⟨x, rfl⟩
      rw [formula]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
    let := FiniteDimensional.span_of_finite 𝕜 (finite_range v)
    exact FiniteDimensional.of_injective (Submodule.inclusion sub)
      (Submodule.inclusion_injective sub)
  · intro j
    change T (g j) = g j
    apply sub_eq_zero.mp
    apply norm_le_zero_iff.mp
    rw [← norm_zero (E := Lp 𝕜 p μ)]
    apply cut_bound hs hd hu hp
    intro i
    obtain ⟨b, hb⟩ := hgen i j
    rw [map_sub, local_eq, hb, map_smul, smul_assoc, hfix, sub_self, map_zero]

/-- Joint level sets give a finite partition even if the common zero set has
infinite measure. Its local projection can simply be zero. -/
private theorem simple_projection {J : Type*} [Fintype J]
    (g : J → Lp.simpleFunc 𝕜 p μ) (hp : p ≠ ∞) :
    ∃ F ∈ finiteRank 𝕜 (Lp 𝕜 p μ) (Lp 𝕜 p μ), ‖F‖ ≤ 1 ∧
      ∀ j, F (g j) = g j := by
  classical
  let f := fun j => Lp.simpleFunc.toSimpleFunc (g j)
  let I := ∀ j, ↥(f j).range
  let s : I → Set Ω := fun i => ⋂ j, (f j) ⁻¹' {(i j).val}
  have hs (i : I) : MeasurableSet (s i) :=
    MeasurableSet.iInter fun j => (f j).measurableSet_fiber _
  have hd : Pairwise (Function.onFun Disjoint s) := by
    intro i k hik
    apply Set.disjoint_left.mpr
    intro a hi hk
    apply hik
    funext j
    apply Subtype.ext
    exact (show f j a = (i j).val from mem_iInter.mp hi j).symm.trans (mem_iInter.mp hk j)
  have hu : ⋃ i, s i = univ := by
    apply eq_univ_of_forall
    intro a
    exact mem_iUnion.mpr ⟨fun j => ⟨f j a, (f j).mem_range_self a⟩, mem_iInter.mpr fun j => rfl⟩
  apply partition_projection (fun j => (g j : Lp 𝕜 p μ)) hp hs hd hu (fun i j => (i j).val)
  intro i j
  filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun (g j)] with a ha
  intro hi
  exact ha.symm.trans (mem_iInter.mp hi j)

/-- AN08-C06-07, the metric approximation property of scalar Lᵖ spaces. -/
theorem lpMAP (𝕜 : Type u) [RCLike 𝕜] (Ω : Type v) [MeasurableSpace Ω]
    (μ : Measure Ω) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    HasMetricApproximationProperty 𝕜 (Lp 𝕜 p μ) := by
  classical
  apply (hasLambdaBAP_iff_finite 𝕜 _ 1 le_rfl).mpr
  intro S hS η hη
  let := hS.fintype
  have approx (x : S) : ∃ y : Lp.simpleFunc 𝕜 p μ, ‖x.val - (y : Lp 𝕜 p μ)‖ < η / 2 := by
    obtain ⟨y, hy, hd⟩ := (Lp.simpleFunc.dense hp).exists_dist_lt x.val (half_pos hη)
    exact ⟨⟨y, hy⟩, by simpa only [dist_eq_norm] using hd⟩
  choose g hg using approx
  obtain ⟨F, hf, hn, he⟩ := simple_projection g hp
  refine ⟨F, hf, hn, fun x hx => ?_⟩
  let j : S := ⟨x, hx⟩
  let y := (g j : Lp 𝕜 p μ)
  have hy : ‖x - y‖ < η / 2 := hg j
  have hfy : F y = y := he j
  calc
    ‖F x - x‖ = ‖F (x - y) - (x - y)‖ := by rw [map_sub, hfy, sub_sub_sub_cancel_right]
    _ ≤ ‖F (x - y)‖ + ‖x - y‖ := norm_sub_le _ _
    _ ≤ 1 * ‖x - y‖ + ‖x - y‖ :=
      add_le_add_left ((F.le_opNorm _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))) _
    _ < η := by linarith

end JointAnalysis.AN08
