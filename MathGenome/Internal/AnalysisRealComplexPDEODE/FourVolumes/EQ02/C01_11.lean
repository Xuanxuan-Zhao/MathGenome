import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C01_11
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.GrowthClock
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_03
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_10
import Mathlib.Analysis.ODE.Gronwall

open Set Filter
open scoped Topology
namespace FourVolumes.EQ02.Growth
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E}

private theorem forward {s t T a b : ℝ} (h : ClassicalSolution U f I x)
    (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) (hd : t - s ≤ T) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hv : ∀ r ∈ Icc s t, ‖f r (x r)‖ ≤ a + b * ‖x r‖) :
    ‖x t‖ ≤ (‖x s‖ + a * T) * Real.exp (b * T) := by
  have sub := h.1.1.out hs ht
  have der : ∀ r ∈ Ico s t, HasDerivWithinAt x (f r (x r)) (Ici r) r := by
    intro r hr
    apply (h.2.2.2.2 r (sub ⟨hr.1,hr.2.le⟩)).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr.2)]
      with v hv vt using sub ⟨hr.1.trans hv, le_of_lt vt⟩
  have bound := norm_le_gronwallBound_of_norm_deriv_right_le
    (h.2.2.1.mono sub) (f' := fun r => f r (x r)) der le_rfl
    (K := b) (ε := a) (fun r hr => by rw [add_comm]; exact hv r ⟨hr.1, hr.2.le⟩)
    t (right_mem_Icc.mpr hst)
  refine (bound.trans (gronwallBound_mono (norm_nonneg _) ha hb hd)).trans ?_
  rcases hb.eq_or_lt with e|pos
  · subst b
    simp [gronwallBound_K0]
  rw [gronwallBound_of_K_ne_0 pos.ne', add_mul]
  apply add_le_add_right
  have he := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(b*T))) (Real.exp_pos (b*T)).le
  rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne'] at he
  calc
    _ ≤ a / b * (b * T * Real.exp (b*T)) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg ha pos.le)
    _ = _ := by field_simp

theorem estimate : Types.estimate.{u} := by
  intro E _ _ _ U f I x s t T a b h hs ht hd ha hb hv
  rcases le_total s t with hst|hst
  · rw [uIcc_of_le hst] at hv
    exact forward h hs ht hst ((le_abs_self _).trans hd) ha hb hv
  rw [uIcc_of_ge hst] at hv
  have hs' : -s ∈ (fun r => -r) ⁻¹' I := by simpa using hs
  have ht' : -t ∈ (fun r => -r) ⁻¹' I := by simpa using ht
  have e := forward (Escape.reverseTime h) hs' ht' (neg_le_neg hst)
    (T := T) (by linarith [neg_le_abs (t-s)]) ha hb (by
      intro r hr
      rw [norm_neg]
      exact hv _ ⟨by linarith [hr.2], by linarith [hr.1]⟩)
  simpa using e

private theorem globalOfBound (hf : Continuous (Function.uncurry f))
    (h : MaximalClassicalSolution univ f I x)
    (bound : ∀ l r s : ℝ, s ∈ I → s ∈ Icc l r →
      ∃ M : ℝ, ∀ t ∈ I, t ∈ Icc l r → ‖x t‖ ≤ M) : I = univ := by
  obtain ⟨a,ha,c,hc,hac⟩ := h.1.1.2.exists_lt
  have up : ¬ BddAbove I := by
    intro hu
    have hb := isLUB_csSup ⟨a,ha⟩ hu
    have hab := hac.trans_le (hb.1 hc)
    obtain ⟨M,hM⟩ := bound a _ a ha (left_mem_Icc.mpr hab.le)
    have ht := Escape.divergeRight hf.continuousOn h.1 hb (Escape.maximalNoRight h hb)
    obtain ⟨t,ht',hm⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hab)).and
      (ht.eventually (eventually_gt_atTop M))).exists
    obtain ⟨v,hv,hv'⟩ := hb.exists_between ht'.2
    exact hm.not_ge (hM t (h.1.1.1.out ha hv ⟨ht'.1.le,hv'.1.le⟩) ⟨ht'.1.le,ht'.2.le⟩)
  have lo : ¬ BddBelow I := by
    intro hl
    have hb := isGLB_csInf ⟨a,ha⟩ hl
    have hbc := (hb.1 ha).trans_lt hac
    obtain ⟨M,hM⟩ := bound _ c c hc (right_mem_Icc.mpr hbc.le)
    have ht := Escape.divergeLeft hf.continuousOn h.1 hb (Escape.maximalNoLeft h hb)
    obtain ⟨t,ht',hm⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hbc)).and
      (ht.eventually (eventually_gt_atTop M))).exists
    obtain ⟨v,hv,hv'⟩ := hb.exists_between ht'.1
    exact hm.not_ge (hM t (h.1.1.1.out hv hc ⟨hv'.2.le,ht'.2.le⟩) ⟨ht'.1.le,ht'.2.le⟩)
  apply eq_univ_of_forall
  intro t
  obtain ⟨l,hl,lt⟩ := not_bddBelow_iff.mp lo t
  obtain ⟨r,hr,tr⟩ := not_bddAbove_iff.mp up t
  exact h.1.1.1.out hl hr ⟨lt.le,tr.le⟩

private lemma width {s t l r : ℝ} (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) :
    |t - s| ≤ r - l :=
  abs_sub_le_iff.mpr ⟨sub_le_sub ht.2 hs.1, sub_le_sub hs.2 ht.1⟩

theorem linearGlobal : Types.linearGlobal.{u} := by
  intro E _ _ _ f I x hf strip h
  apply globalOfBound hf h
  intro l r s hs hsr
  obtain ⟨a,b,ha,hb,hv⟩ := strip l r (hsr.1.trans hsr.2)
  refine ⟨(‖x s‖ + a * (r-l)) * Real.exp (b * (r-l)), fun t ht htr => ?_⟩
  exact estimate h.1 hs ht (width hsr htr) ha hb fun v hv' =>
    hv v (uIcc_subset_Icc hsr htr hv') _

theorem integralGlobal : Types.integralGlobal.{u} := by
  intro E _ _ _ f I x hf strip h
  apply globalOfBound hf h
  intro l r s hs hsr
  obtain ⟨g,hg,hp,hd,hv⟩ := strip l r (hsr.1.trans hsr.2)
  let G := fun R => ∫ v in (0 : ℝ)..R, 1 / g v
  have hc : ContinuousOn (fun v => 1 / g v) (Ici 0) :=
    continuousOn_const.div hg fun v hv' => (hp v hv').ne'
  obtain ⟨M,hM⟩ := eventually_atTop.1 (hd.eventually
    (eventually_gt_atTop (r - l + G ‖x s‖ - G 1)))
  refine ⟨M, fun t ht htr => ?_⟩
  by_contra! hlt
  have hm : r - l + G ‖x s‖ - G 1 < ∫ v in (1 : ℝ)..‖x t‖, 1 / g v := hM _ hlt.le
  have hi : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      IntervalIntegrable (fun v => 1 / g v) MeasureTheory.volume a b := by
    intro a b ha hb
    exact (hc.mono (ordConnected_Ici.uIcc_subset ha hb)).intervalIntegrable
  have add : G 1 + (∫ v in (1 : ℝ)..‖x t‖, 1 / g v) = G ‖x t‖ :=
    intervalIntegral.integral_add_adjacent_intervals (hi 0 1 le_rfl zero_le_one)
      (hi 1 _ zero_le_one (norm_nonneg _))
  have bd : G ‖x t‖ - G ‖x s‖ ≤ r - l :=
    (le_abs_self _).trans ((h.1.growthClock_le hs ht hg hp
      (fun v hv' => hv v (uIcc_subset_Icc hsr htr hv') _)).trans (width hsr htr))
  linarith

theorem square : Types.square := by
  intro s ξ hp f b x
  let D := fun t : ℝ => 1 - ξ * (t - s)
  have sb : s < b := lt_add_of_pos_right _ (one_div_pos.mpr hp)
  have db : D b = 0 := by simp [D,b,hp.ne']
  have pos : ∀ t ∈ Iio b, 0 < D t := by
    intro t ht
    have lt : t < b := ht
    unfold D at *
    nlinarith
  have dd : ∀ t, HasDerivAt D (-ξ) t := by
    intro t
    simpa [D, Pi.sub_def] using! (hasDerivAt_const t (1 : ℝ)).sub
      (((hasDerivAt_id' t).sub_const s).const_mul ξ)
  have der : ∀ t ∈ Iio b, HasDerivWithinAt x (f t (x t)) (Iio b) t := by
    intro t ht
    convert ((hasDerivAt_const t ξ).div (dd t) (pos t ht).ne').hasDerivWithinAt using 1
    change (ξ / D t)^2 = _
    rw [div_pow]
    ring
  have cx : ContinuousOn x (Iio b) := fun t ht => (der t ht).continuousWithinAt
  have sol : ClassicalSolution univ f (Iio b) x :=
    ⟨⟨ordConnected_Iio, s, sb, (s+b)/2, show (s+b)/2 < b by linarith, by linarith⟩,
      fun _ _ => mem_univ _, cx, cx.pow 2, der⟩
  have xs : x s = ξ := by simp [x]
  have uniq : ∀ {I y}, ClassicalIVP univ f I y s ξ → I ⊆ Iio b ∧ EqOn y x I := by
    intro I y hy
    let w := fun t => y t * D t - ξ
    have dw : ∀ t ∈ I, HasDerivWithinAt w (y t * w t + 0) I t := by
      intro t ht
      convert ((hy.1.2.2.2.2 t ht).mul (dd t).hasDerivWithinAt).sub_const ξ using 1
      unfold w f
      ring
    have cw : ContinuousOn w I := fun t ht => (dw t ht).continuousWithinAt
    have hw : Separation.Sol I (fun t z => y t * z + 0) w :=
      ⟨hy.1.1, fun _ _ => mem_univ _, cw, (hy.1.2.2.1.mul cw).add continuousOn_const, dw⟩
    have eq : ∀ t ∈ I, y t * D t = ξ := by
      intro t ht
      apply sub_eq_zero.mp
      change w t = 0
      have ws : w s = 0 := by simp [w, D, hy.2.2]
      simpa [ws, Separation.prim] using
        (Separation.factor hy.1.2.2.1 continuousOn_const hy.2.1 hw t ht).2
    have sub : I ⊆ Iio b := by
      intro t ht
      show t < b
      by_contra! hbt
      have e := eq b (hy.1.1.1.out hy.2.1 ht ⟨sb.le,hbt⟩)
      rw [db,mul_zero] at e
      exact hp.ne e
    exact ⟨sub,fun t ht => (eq_div_iff (pos t (sub ht)).ne').mpr (eq t ht)⟩
  refine ⟨⟨sol,sb,xs⟩, ⟨sol,fun J z hj he => (uniq (y := z)
    ⟨hj,he.1 sb,(he.2 sb).trans xs⟩).1⟩, ?_, uniq⟩
  have lim : Tendsto (fun t => D t / ξ) (𝓝[<] b) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [db] using (((dd b).continuousAt.div_const ξ).continuousWithinAt
        (s := Iio b)).tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht using div_pos (pos t ht) hp
  simpa [Pi.inv_def, inv_div, D, x] using lim.inv_tendsto_nhdsGT_zero

end FourVolumes.EQ02.Growth
