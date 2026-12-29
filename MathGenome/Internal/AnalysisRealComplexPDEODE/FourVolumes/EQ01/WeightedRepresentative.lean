import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.WeightedOscillation
import Mathlib.Topology.ExtendFrom
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace FourVolumes.EQ01.Weighted
universe u
variable {q : Params} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {v : ℝ → E}

open private pp an exponentPos from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.WeightedOscillation

private def devC (p k : ℝ) :=
  (4 : ℝ) ^ (1/p) / (1 - (1/2 : ℝ) ^ (k - 1/p))

private lemma devPos (hk : theta q < q.k) : 0 < devC q.p q.k :=
  div_pos (by positivity) (sub_pos.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) (exponentPos hk)))

private def good (q : Params) (v : ℝ → E) :=
  {x | x ∈ Ioo 0 q.b ∧ LebesgueValue v x}

private lemma nearby (hv : Mem q v) (hk : theta q < q.k)
    {x y : ℝ} (hx : x ∈ good q v) (hy : y ∈ good q v) (hlt : x < y)
    (hd : y-x ≤ x) :
    dist (v x) (v y) ≤ 2 * devC q.p q.k * seminorm q v * (y-x)^(q.k-theta q) := by
  have h := sub_pos.mpr hlt
  -- Use the left endpoint as weight scale.
  have D := deviation q v hv hk x x y
  have dx := D x hx.1.1 le_rfl hlt (by linarith [hx.1.1]) hy.1.2.le ⟨le_rfl,hlt.le⟩ hx.2
  have dy := D y hx.1.1 le_rfl hlt (by linarith [hx.1.1]) hy.1.2.le ⟨hlt.le,le_rfl⟩ hy.2
  refine (dist_triangle_right (v x) (v y) (⨍ s in Ioo x y, v s)).trans ?_
  rw [dist_eq_norm, dist_eq_norm]
  refine (add_le_add dx dy).trans ?_
  have hs : 0 ≤ seminorm q v := ENNReal.toReal_nonneg
  have hdv := devPos hk
  have hn := Real.rpow_le_rpow_of_nonpos h hd
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (an q)) (pp q).le)
  unfold devC at *
  rw [show q.k-theta q = (q.k-1/q.p) + -a q/q.p by unfold theta; ring,
    Real.rpow_add h]
  have he := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hn (mul_nonneg hdv.le
      (Real.rpow_nonneg h.le (q.k-1/q.p)))) hs
  linarith

private lemma denseGood (hv : Mem q v) (hk : theta q < q.k) :
    Icc 0 q.b ⊆ closure (good q v) := by
  have hd := Measure.dense_of_ae (ae_imp_of_ae_restrict (aeLebesgueValue q v hv hk))
  rw [← closure_Ioo q.hb.ne]
  apply closure_minimal _ isClosed_closure
  intro x hx
  exact mem_closure_iff.mpr fun o ho hxo => by
    obtain ⟨z, ⟨hz, hz'⟩, hzv⟩ := hd.inter_open_nonempty _ (ho.inter isOpen_Ioo) ⟨x,hxo,hx⟩
    exact ⟨z,hz,hz',hzv hz'⟩

private def chainC (p k d : ℝ) := 2 * devC p k / (1 - (3/4 : ℝ)^d)

private lemma chainPos (hk : theta q < q.k) : 0 < chainC q.p q.k (q.k-theta q) :=
  div_pos (mul_pos (by norm_num) (devPos hk)) (sub_pos.mpr
    (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hk)))

/-- Split above the midpoint at a good point. The left gap contracts by 3/4,
while the right gap is small enough for the local estimate. -/
private lemma chain (hv : Mem q v) (hk : theta q < q.k)
    {x y : ℝ} (hx : x ∈ good q v) (hy : y ∈ good q v) (hlt : x < y) :
    dist (v x) (v y) ≤ chainC q.p q.k (q.k-theta q) * seminorm q v *
      (y-x)^(q.k-theta q) := by
  let d := q.k-theta q
  let R := (3/4 : ℝ)^d
  let A := chainC q.p q.k d * seminorm q v
  let B := 2 * devC q.p q.k * seminorm q v
  have hd : 0 < d := sub_pos.mpr hk
  have hr : R < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hd
  have hs : 0 ≤ seminorm q v := ENNReal.toReal_nonneg
  have ha : 0 ≤ A := mul_nonneg (chainPos hk).le hs
  have hb : 0 ≤ B := mul_nonneg (mul_pos (by norm_num) (devPos hk)).le hs
  have he : A * R + B = A := by
    have H : A * (1-R) = B := by
      change 2 * devC q.p q.k / (1-R) * seminorm q v * (1-R) = _
      rw [mul_right_comm, div_mul_cancel₀ _ (sub_pos.mpr hr).ne']
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hx.1.1 (sub_pos.mpr hlt))
    (by norm_num : (3/4 : ℝ) < 1)
  replace hn := ((lt_div_iff₀ (sub_pos.mpr hlt)).mp hn).le
  change _ ≤ A * (y-x)^d
  induction n generalizing y with
  | zero =>
    simp only [pow_zero, one_mul] at hn
    exact (nearby hv hk hx hy hlt hn).trans (mul_le_mul_of_nonneg_right
      (show B ≤ A by linarith [mul_nonneg ha (show 0 ≤ R by unfold R; positivity)])
      (Real.rpow_nonneg (sub_nonneg.mpr hlt.le) _))
  | succ n ih =>
    have hm : (3*x+5*y)/8 ∈ Icc 0 q.b := ⟨by linarith [hx.1.1],by linarith [hy.1.2]⟩
    obtain ⟨z, ⟨hz, hz'⟩, hzg⟩ := mem_closure_iff.mp (denseGood hv hk hm)
      (Ioo ((x+y)/2) (x + 3/4*(y-x))) isOpen_Ioo
      ⟨by linarith [hx.1.1],by linarith⟩
    have hzx : x < z := by linarith
    have hzy : z < y := by linarith
    have hstep : (3/4 : ℝ)^n * (z-x) ≤ x := by
      rw [pow_succ, mul_assoc] at hn
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hn
    refine (dist_triangle _ (v z) _).trans ((add_le_add (ih hzg hzx hstep)
      (nearby hv hk hzg hy hzy (by linarith [hx.1.1]))).trans ?_)
    calc
      _ ≤ A * (3/4*(y-x))^d + B * (y-x)^d := add_le_add
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hd.le) ha)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hd.le) hb)
      _ = A * (y-x)^d := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3/4) (sub_nonneg.mpr hlt.le),
          ← mul_assoc, ← add_mul, he]

omit [NormedSpace ℝ E] in
private lemma extendBound {S : Set ℝ} {A d : ℝ} (ha : 0 ≤ A) (hd : 0 < d)
    (hs : S ⊆ Icc 0 q.b) (hc : Icc 0 q.b ⊆ closure S)
    (h : ∀ {x y : ℝ}, x ∈ S → y ∈ S → x < y →
      dist (v x) (v y) ≤ A * (y-x)^d) :
    ContinuousOn (extendFrom S v) (Icc 0 q.b) ∧ EqOn (extendFrom S v) v S ∧
    ∀ y ∈ S, dist (extendFrom S v 0) (v y) ≤ A * q.b^d := by
  have H (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) :
      dist (v x) (v y) ≤ A * (dist x y)^d := by
    rcases lt_trichotomy x y with hxy|rfl|hxy
    · rw [dist_comm x, Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]
      exact h hx hy hxy
    · simp [Real.zero_rpow hd.ne']
    · rw [dist_comm (v x), Real.dist_eq, abs_of_pos (sub_pos.mpr hxy)]
      exact h hy hx hxy
  have hu : UniformContinuousOn v S := by
    refine Metric.uniformContinuousOn_iff.mpr fun ε he => ?_
    have ht : Tendsto (fun t : ℝ => A * t^d) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hd.ne'] using
        ((Real.continuousAt_rpow_const 0 d (.inr hd.le)).tendsto.const_mul A)
    obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (ht (gt_mem_nhds he))
    refine ⟨δ,hδ,fun x hx y hy hxy => lt_of_le_of_lt (H x hx y hy) (hb ?_)⟩
    simpa [Metric.mem_ball,Real.dist_eq,abs_of_nonneg dist_nonneg] using hxy
  have lim (x : ℝ) (hx : x ∈ Icc 0 q.b) : ∃ a, Tendsto v (𝓝[S] x) (𝓝 a) := by
    have := mem_closure_iff_nhdsWithin_neBot.mp (hc hx)
    apply CompleteSpace.complete
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε he => ?_⟩
    obtain ⟨δ,hδ,hb⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
    refine ⟨v '' (Metric.ball x (δ/2) ∩ S), image_mem_map
      (by rw [inter_comm]; exact inter_mem_nhdsWithin S (Metric.ball_mem_nhds x (half_pos hδ))), ?_⟩
    rintro _ ⟨a,⟨ha',haS⟩,rfl⟩ _ ⟨b,⟨hb',hbS⟩,rfl⟩
    exact hb a haS b hbS ((dist_triangle_right a b x).trans_lt
      (by linarith [Metric.mem_ball.mp ha', Metric.mem_ball.mp hb']))
  refine ⟨continuousOn_extendFrom hc lim, fun _ hx => extendFrom_extends hu.continuousOn _ hx, ?_⟩
  intro y hy
  have hz : (0:ℝ) ∈ Icc 0 q.b := ⟨le_rfl,q.hb.le⟩
  have := mem_closure_iff_nhdsWithin_neBot.mp (hc hz)
  apply le_of_tendsto ((tendsto_extendFrom (lim 0 hz)).dist (tendsto_const_nhds (x := v y)))
  filter_upwards [self_mem_nhdsWithin] with x hx
  refine (H x hx y hy).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg ?_ hd.le) ha)
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [(hs hx).1,(hs hx).2,(hs hy).1,(hs hy).2]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma lowerLp (hv : Mem q v) {z : ℝ} (hz : 0 < z)
    (hl : ∀ᵐ t ∂volume.restrict (Ioo 0 q.b), z ≤ ‖v t‖) :
    z ≤ (2:ℝ)^(theta q) * (q.b ^ (-theta q) * lpNorm q v) := by
  have hp := pp q
  have hb := q.hb
  let r := q.b/2
  have hr : 0 < r := by unfold r; positivity
  have hsub : Ioo r q.b ⊆ Ioo 0 q.b := Ioo_subset_Ioo hr.le le_rfl
  have h : (ENNReal.ofReal r ^ a q * ENNReal.ofReal z ^ q.p) *
      ENNReal.ofReal r ≤ lpPower q v := by
    calc
      _ = ∫⁻ _t in Ioo r q.b, ENNReal.ofReal r ^ a q * ENNReal.ofReal z ^ q.p := by
        rw [setLIntegral_const, Real.volume_Ioo, show q.b-r = r by unfold r; ring]
      _ ≤ ∫⁻ t in Ioo r q.b, ENNReal.ofReal t ^ a q * ‖v t‖ₑ ^ q.p := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae_restrict_of_subset hsub hl] with t ht ht'
        exact mul_le_mul (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal ht.1.le) (an q))
          (ENNReal.rpow_le_rpow (by simpa using ENNReal.ofReal_le_ofReal ht') hp.le) (by positivity) (by positivity)
      _ ≤ _ := lintegral_mono_set hsub
  have h' := ENNReal.toReal_mono hv.2.1.ne h
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal hz.le] at h'
  have H := Real.rpow_le_rpow (by positivity) h' (show 0 ≤ 1/q.p by positivity)
  rw [mul_right_comm, ← Real.rpow_add_one hr.ne', Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hr.le, ← Real.rpow_mul hz.le, mul_one_div_cancel hp.ne', Real.rpow_one,
    show (a q+1)*(1/q.p) = theta q by unfold theta; ring] at H
  unfold lpNorm
  rw [← ENNReal.toReal_rpow, Real.rpow_neg hb.le, ← mul_assoc,
    ← div_eq_mul_inv, ← Real.div_rpow (by norm_num) hb.le,
    show 2/q.b = r⁻¹ by unfold r; rw [inv_div], Real.inv_rpow hr.le]
  exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hr _)).mpr H
theorem representative :
  ∃ C : ℝ → ℝ → ℝ → ℝ, ∀ q : Params, theta q < q.k →
    0 < C q.p q.k q.μ ∧
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (v : ℝ → E), Mem q v →
      ∃ w : ℝ → E, ContinuousOn w (Icc 0 q.b) ∧ SameAE q v w ∧
        ‖w 0‖ ≤ C q.p q.k q.μ *
          (q.b ^ (-theta q) * lpNorm q v + q.b ^ (q.k - theta q) * seminorm q v) ∧
        ∀ z : ℝ → E, ContinuousOn z (Icc 0 q.b) → SameAE q v z → EqOn z w (Icc 0 q.b) := by
  let T := fun p μ : ℝ => (1 + p * (1-μ))/p
  refine ⟨fun p k μ => max ((2:ℝ)^(T p μ)) (chainC p k (k-T p μ)), ?_⟩
  intro q hk
  refine ⟨lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro E _ _ _ v hv
  let S := good q v
  let d := q.k-theta q
  let K := chainC q.p q.k d
  have hK : 0 < K := chainPos hk
  have hs : 0 ≤ seminorm q v := ENNReal.toReal_nonneg
  have hl : 0 ≤ lpNorm q v := ENNReal.toReal_nonneg
  have hb := q.hb
  obtain ⟨hw,he,hd⟩ := extendBound (v := v) (q := q) (S := S)
    (mul_nonneg hK.le hs) (sub_pos.mpr hk) (fun _ hx => Ioo_subset_Icc_self hx.1)
    (denseGood hv hk) (fun hx hy hxy => chain hv hk hx hy hxy)
  let w := extendFrom S v
  have hae : ∀ᵐ x ∂volume.restrict (Ioo 0 q.b), x ∈ S :=
    (ae_restrict_mem measurableSet_Ioo).and (aeLebesgueValue q v hv hk)
  have heq : v =ᵐ[volume.restrict (Ioo 0 q.b)] w := hae.mono fun _ hx => (he hx).symm
  refine ⟨w,hw,heq,?_,?_⟩
  · let B := K * seminorm q v * q.b^d
    have hle : ‖w 0‖ - B ≤ (2:ℝ)^(theta q) * (q.b ^ (-theta q) * lpNorm q v) := by
      by_cases hz : 0 < ‖w 0‖ - B
      · apply lowerLp hv hz
        filter_upwards [hae] with t ht
        have H : dist (w 0) (v t) ≤ B := hd t ht
        rw [dist_eq_norm] at H
        linarith [norm_sub_norm_le (w 0) (v t)]
      · exact (le_of_not_gt hz).trans (by positivity)
    change ‖w 0‖ ≤ max ((2:ℝ)^(theta q)) K *
      (q.b ^ (-theta q) * lpNorm q v + q.b ^ d * seminorm q v)
    rw [mul_add]
    refine le_trans ?_ (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    unfold B at hle
    linarith
  · intro z hz hzv
    unfold SameAE at hzv
    exact (Measure.eqOn_Ioo_of_ae_eq volume (hzv.symm.trans heq)
      (hz.mono Ioo_subset_Icc_self) (hw.mono Ioo_subset_Icc_self)).of_subset_closure
        hz hw Ioo_subset_Icc_self (closure_Ioo hb.ne).symm.subset

end FourVolumes.EQ01.Weighted
