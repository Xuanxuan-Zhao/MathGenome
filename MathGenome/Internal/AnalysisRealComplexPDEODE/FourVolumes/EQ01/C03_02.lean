import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Hadamard
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C03_02
import Mathlib.Tactic.Linarith

open Filter Set Topology Specs.FourVolumes.EQ01.C03_02
namespace FourVolumes.EQ01.C03_02
universe u v

theorem differenceEstimate {D : Type u} {X : Type v} [MetricSpace D] [MetricSpace X]
    (R : D → X → Prop) (K : ℝ) (exist : ∀ d, ∃ x, R d x)
    (bound : ∀ d e x y, R d x → R e y → dist x y ≤ K * dist d e) :
    WellPosed R := by
  choose S hS using exist
  have lip : LipschitzWith K.toNNReal S := by
    apply LipschitzWith.of_dist_le_mul
    intro d e
    exact (bound d e _ _ (hS d) (hS e)).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) dist_nonneg)
  refine ⟨S, lip.continuous, fun d x => ⟨fun hx => ?_, fun h => h.symm ▸ hS d⟩⟩
  exact dist_le_zero.mp (by simpa using bound d d _ _ hx (hS d))

theorem cubeRoot : CubeRoot := by
  have mono : StrictMono (fun x : ℝ => x ^ 3) :=
    Odd.strictMono_pow (by decide : Odd 3)
  constructor
  · have bot : Tendsto (fun x : ℝ => x ^ 3) atBot atBot := by
      simpa only [Function.comp_def, show ∀ x : ℝ, -((-x) ^ 3) = x ^ 3 by intro x; ring] using
        (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp
          (tendsto_neg_atBot_atTop (G := ℝ))))
    let e := mono.orderIsoOfSurjective _ ((continuous_id.pow 3).surjective
      (tendsto_pow_atTop (by decide)) bot)
    exact ⟨e.symm, e.symm.continuous, fun d x => e.eq_symm_apply.symm⟩
  intro S hS M δ hδ
  have hx : ∀ᶠ x : ℝ in 𝓝[>] 0, M * x ^ 2 < 1 :=
    (show Continuous (fun x : ℝ => M * x ^ 2) by fun_prop).continuousWithinAt
      (gt_mem_nhds (by norm_num))
  have hy : ∀ᶠ x : ℝ in 𝓝[>] 0, x ^ 3 < δ :=
    (show Continuous (fun x : ℝ => x ^ 3) by fun_prop).continuousWithinAt
      (gt_mem_nhds (by simpa))
  obtain ⟨x, h, h', hp⟩ := (hx.and (hy.and (eventually_mem_nhdsWithin))).exists
  change 0 < x at hp
  have he : S (x ^ 3) = x := mono.injective (hS _)
  have hz : S 0 = 0 := mono.injective (by simpa using hS 0)
  refine ⟨x ^ 3, by positivity, h', ?_⟩
  rw [he, hz, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
    abs_of_pos (pow_pos hp 3), abs_of_pos hp]
  nlinarith [mul_lt_mul_of_pos_right h hp]

private theorem solve (T d : ℝ) (u : C(Icc (0 : ℝ) T, ℝ)) :
    IVP T d u ↔ u = flow T d := by
  constructor
  · rintro ⟨f, hf, hu, hd⟩
    have hc : ContinuousOn f (Icc 0 T) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact u.continuous.congr (fun x => (hu x).symm)
    ext t
    rw [← hu]
    change f t = Real.exp t * d
    rcases t.property.1.eq_or_lt with h|h
    · rw [← h, hf, Real.exp_zero, one_mul]
    have hz : ∀ x ∈ Ioo 0 (t : ℝ),
        HasDerivAt (fun y => Real.exp (-y) * f y) 0 x := by
      intro x hx
      have H := ((hasDerivAt_id' x).neg.exp).mul (hd x ⟨hx.1, hx.2.trans_le t.property.2⟩)
      convert H using 1
      ring
    obtain ⟨c, _, he⟩ := exists_hasDerivAt_eq_slope _ (fun _ => 0) h
      ((show Continuous (fun y : ℝ => Real.exp (-y)) by fun_prop).continuousOn.mul
        (hc.mono (Icc_subset_Icc_right t.property.2))) hz
    change 0 = (Real.exp (-↑t) * f t - Real.exp (-0) * f 0) / (↑t - 0) at he
    simp only [neg_zero, Real.exp_zero, one_mul, hf, sub_zero, Real.exp_neg (t : ℝ)] at he
    exact (inv_mul_eq_iff_eq_mul₀ (Real.exp_ne_zero _)).mp
      (sub_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right h.ne'))
  · rintro rfl
    exact ⟨fun t => Real.exp t * d, by simp, fun _ => rfl,
      fun t _ => (Real.hasDerivAt_exp t).mul_const d⟩

private theorem flowDist (T : ℝ) (hT : 0 ≤ T) (d e : ℝ) :
    dist (flow T d) (flow T e) = Real.exp T * dist d e := by
  have pt (t : Icc (0 : ℝ) T) :
      dist (flow T d t) (flow T e t) = Real.exp t * dist d e := by
    change dist (Real.exp t * d) (Real.exp t * e) = _
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _), Real.dist_eq]
  apply le_antisymm
  · refine (ContinuousMap.dist_le (by positivity)).mpr fun t => ?_
    rw [pt]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr t.property.2) dist_nonneg
  · exact (pt ⟨T, hT, le_rfl⟩).symm.le.trans (ContinuousMap.dist_apply_le_dist _)

theorem growth : Growth := by
  constructor
  · intro T hT
    refine ⟨differenceEstimate _ (Real.exp T) ?_ ?_, solve T, flowDist T hT⟩
    · exact fun d => ⟨_, (solve T d _).mpr rfl⟩
    · intro d e x y hx hy
      rw [(solve T d x).mp hx, (solve T e y).mp hy, flowDist T hT]
  · intro K
    let T := |K| + 1
    have ht : 0 < T := by unfold T; positivity
    refine ⟨T, ht, ?_⟩
    rw [flowDist T ht.le, Real.dist_eq, sub_zero, abs_one, mul_one]
    exact lt_of_lt_of_le (by unfold T; linarith [le_abs_self K]) (Real.add_one_le_exp T)

theorem dataTopology : DataTopology := by
  have limit : Tendsto wave atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => 1 / (n : ℝ)) ?_
      tendsto_one_div_atTop_nhds_zero_nat
    intro n
    refine ((wave n).norm_le (by positivity)).mpr fun x => ?_
    change ‖Real.sin (n * (x : ℝ)) / n‖ ≤ _
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ n by positivity)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  have jets : ∀ n : ℕ, 0 < n → ∃ v, Jet (wave n) v ∧ v ⟨0, by simp [Interval]⟩ = 1 := by
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    refine ⟨⟨fun x => Real.cos (n * (x : ℝ)), by fun_prop⟩,
      ⟨fun x => Real.sin (n * x) / n, fun x => ⟨rfl, ?_⟩⟩, by simp⟩
    apply HasDerivAt.hasDerivWithinAt
    simpa [hn'] using (((hasDerivAt_id' (x : ℝ)).const_mul (n : ℝ)).sin.div_const (n : ℝ))
  refine ⟨?_, ?_, limit, jets, ?_⟩
  · rintro u v w ⟨f, hf⟩ ⟨g, hg⟩
    ext x
    have eq : ∀ y ∈ Interval, f y = g y :=
      fun y hy => (hf ⟨y, hy⟩).1.trans (hg ⟨y, hy⟩).1.symm
    exact UniqueDiffWithinAt.eq_deriv Interval (uniqueDiffOn_Icc zero_lt_one x x.property)
      (hf x).2 ((hg x).2.congr eq (eq x x.property))
  · intro u v _
    rw [← Real.norm_eq_abs]
    exact (v.norm_coe_le_norm _).trans (le_add_of_nonneg_left (norm_nonneg _))
  · rintro ⟨F, hc, hF⟩
    have z : Jet 0 0 :=
      ⟨fun _ => 0, fun x => ⟨rfl, (hasDerivAt_const (x : ℝ) (0 : ℝ)).hasDerivWithinAt⟩⟩
    have h0 : F 0 = 0 := hF _ _ z
    have ht : Tendsto (fun n => F (wave n)) atTop (𝓝 (F 0)) := by
      apply (hc 0 ⟨0, z⟩).tendsto.comp
      refine tendsto_nhdsWithin_iff.mpr ⟨limit, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn
      obtain ⟨v, hv, _⟩ := jets n hn
      exact ⟨v, hv⟩
    rw [h0] at ht
    have h1 : Tendsto (fun n => F (wave n)) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop 0] with n hn
      obtain ⟨v, hv, he⟩ := jets n hn
      exact ((hF _ _ hv).trans he).symm
    exact zero_ne_one (tendsto_nhds_unique ht h1)

end FourVolumes.EQ01.C03_02
