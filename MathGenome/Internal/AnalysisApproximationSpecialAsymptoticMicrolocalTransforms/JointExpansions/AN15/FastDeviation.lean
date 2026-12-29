import Mathlib.Analysis.Calculus.Deriv.MeanValue
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.FastDeviation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.ODEData
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace JointExpansions.AN15
open Set Real Fast
open scoped Topology

private theorem compareFast {w dw : ℝ → ℝ} {b A B c e : ℝ}
    (hc : 0 < c) (he : 0 < e) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : ∀ s ∈ Icc 0 b, HasDerivWithinAt w (dw s) (Icc 0 b) s)
    (hi : w 0 ≤ A)
    (h : ∀ s ∈ Icc 0 b, 0 ≤ w s → dw s ≤ -c / e * w s + B)
    (t : ℝ) (ht : t ∈ Icc 0 b) :
    w t ≤ A * exp (-c * t / e) + B / c * e * (1 - exp (-c * t / e)) := by
  let k := -c / e
  have hk : k < 0 := div_neg_of_neg_of_pos (neg_neg_of_pos hc) he
  have H : ∀ r ∈ Ioi B, w t ≤ gronwallBound A k r t := by
    intro r hr
    change B < r at hr
    refine image_le_of_deriv_right_lt_deriv_boundary (f' := dw)
      (fun s hs => (hd s hs).continuousWithinAt)
      (fun s hs => (hd s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem hs)) (by rwa [gronwallBound_x0])
      (hasDerivAt_gronwallBound A k r) ?_ ht
    intro s hs eq
    have hw : 0 ≤ w s := by
      rw [eq, gronwallBound_of_K_ne_0 hk.ne]
      exact add_nonneg (mul_nonneg hA (exp_pos _).le)
        (mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonneg_of_nonpos (hB.trans hr.le) hk.le)
          (sub_nonpos.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hk.le hs.1))))
    exact (h s (Ico_subset_Icc_self hs) hw).trans_lt (by rw [eq]; exact add_lt_add_right hr _)
  have L : w t ≤ gronwallBound A k B t :=
    ContinuousWithinAt.closure_le (s := Ioi B) (x := B) (f := fun _ => w t)
      (by rw [closure_Ioi]; exact self_mem_Ici) continuousWithinAt_const
      (gronwallBound_continuous_ε A k t).continuousWithinAt H
  rw [gronwallBound_of_K_ne_0 hk.ne] at L
  dsimp [k] at L
  rw [div_mul_eq_mul_div] at L
  convert L using 1
  field_simp
  ring

private theorem integrateFast {z : ℝ → ℝ} {b B c e T : ℝ}
    (hc : 0 < c) (he : 0 < e) (hB : 0 ≤ B) (hb : b ≤ T)
    (hz : ContinuousOn z (Icc 0 b))
    (h : ∀ s ∈ Icc 0 b, |z s| ≤ |z 0| * exp (-c * s / e) +
      B / c * e * (1 - exp (-c * s / e)))
    (t : ℝ) (ht : t ∈ Icc 0 b) :
    (∫ s in (0 : ℝ)..t, |z s|) ≤ e * (|z 0| + B * T) / c := by
  let F := fun s : ℝ => -(e / c * |z 0|) * exp (-c * s / e) + B / c * e * s
  let G := fun s : ℝ => |z 0| * exp (-c * s / e) + B / c * e
  have hd : ∀ s, HasDerivAt F (G s) s := by
    intro s
    unfold F G
    convert! (((((hasDerivAt_id' s).const_mul (-c)).div_const e).exp.const_mul
      (-(e / c * |z 0|))).add ((hasDerivAt_id' s).const_mul (B / c * e))) using 1
    field_simp
  have hg : IntervalIntegrable G MeasureTheory.volume 0 t :=
    (show Continuous G by unfold G; fun_prop).intervalIntegrable _ _
  have sub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
  refine (intervalIntegral.integral_mono_on ht.1
    ((hz.abs.mono sub).intervalIntegrable_of_Icc ht.1) hg ?_).trans ?_
  · intro s hs
    exact (h s (sub hs)).trans (add_le_add_right
      (mul_le_of_le_one_right (by positivity) (sub_le_self _ (exp_pos _).le)) _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hg]
  unfold F
  simp only [mul_zero, zero_div, exp_zero, mul_one, add_zero]
  have hn := mul_nonpos_of_nonpos_of_nonneg
    (show -(e / c * |z 0|) ≤ 0 by exact neg_nonpos.mpr (by positivity)) (exp_pos (-c * t / e)).le
  have hT := mul_le_mul_of_nonneg_left (ht.2.trans hb) (show 0 ≤ B / c * e by positivity)
  rw [show e * (|z 0| + B * T) / c = e / c * |z 0| + B / c * e * T by ring]
  linarith

private theorem segmentSlope {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : Set V} {g : V → ℝ} (hg : ∀ p ∈ D, ContDiffAt ℝ 1 g p)
    (p : ℝ → V) (v : V) (a : ℝ)
    (hp : ∀ u ∈ Icc (0 : ℝ) 1, p u ∈ D)
    (hd : ∀ u, HasDerivAt p (a • v) u) :
    ∃ q ∈ D, g (p 1) - g (p 0) = fderiv ℝ g q v * a := by
  have H : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt (g ∘ p) (fderiv ℝ g (p u) (a • v)) u :=
    fun u hu => ((hg _ (hp u hu)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt u (hd u)
  obtain ⟨u, hu, eq⟩ := exists_hasDerivAt_eq_slope (g ∘ p)
    (fun u => fderiv ℝ g (p u) (a • v)) zero_lt_one
    (fun s hs => (H s hs).continuousAt.continuousWithinAt)
    (fun s hs => H s (Ioo_subset_Icc_self hs))
  refine ⟨p u, hp u (Ioo_subset_Icc_self hu), ?_⟩
  simpa [Function.comp_def, mul_comm] using eq.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem compactRegion {K : Set E} {m : E → ℝ} {R e₀ : ℝ}
    (hK : IsCompact K) (hm : ∀ x ∈ K, ContDiffAt ℝ 1 m x) :
    IsCompact (region K m R e₀) := by
  let P := fun p : E × ℝ × ℝ => (p.1, m p.1 + p.2.1, p.2.2)
  let S := K ×ˢ (Icc (-R) R ×ˢ Icc 0 e₀)
  have hP : ContinuousOn P S := by
    intro p hp
    exact continuousWithinAt_fst.prodMk
      ((((hm _ hp.1).continuousAt.comp continuousAt_fst).add
        (continuousAt_fst.comp continuousAt_snd)).continuousWithinAt.prodMk
        (continuousAt_snd.comp continuousAt_snd).continuousWithinAt)
  have eq : region K m R e₀ = P '' S := by
    ext ⟨x,y,e⟩
    constructor
    · rintro ⟨hx,hy,he⟩
      exact ⟨(x,y-m x,e), ⟨hx,abs_le.mp hy,he⟩, by simp [P]⟩
    · rintro ⟨⟨x',z,e'⟩,⟨hx,hz,he⟩,eqp⟩
      rw [← eqp]
      exact ⟨hx, by simpa [P] using (abs_le.mpr hz : |z| ≤ R),he⟩
  rw [eq]
  exact (hK.prod (isCompact_Icc.prod isCompact_Icc)).image_of_continuousOn hP

private theorem splitFast {K : Set E} {m : E → ℝ} {R e₀ c : ℝ}
    {g : E × ℝ × ℝ → ℝ}
    (hg : ∀ p ∈ region K m R e₀, ContDiffAt ℝ 1 g p)
    (hneg : ∀ p ∈ region K m R e₀, fderiv ℝ g p (0, 1, 0) ≤ -c)
    {x : E} {y e : ℝ} (hx : x ∈ K) (hy : |y - m x| ≤ R) (he : e ∈ Icc 0 e₀)
    (hr : g (x,m x,0) = 0) :
    ∃ a ≤ -c, ∃ q ∈ region K m R e₀,
      g (x,y,e) = a * (y - m x) + fderiv ℝ g q (0,0,1) * e := by
  obtain ⟨p,hp,h1⟩ := segmentSlope hg (fun u => (x,m x + u * (y - m x),e))
    (0,1,0) (y - m x) (by
      intro u hu
      refine ⟨hx, ?_, he⟩
      simp only [add_sub_cancel_left, abs_mul, abs_of_nonneg hu.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hu.2).trans hy)
    (by
      intro u
      simpa using (hasDerivAt_const u x).prodMk
        ((((hasDerivAt_id' u).mul_const (y - m x)).const_add (m x)).prodMk (hasDerivAt_const u e)))
  obtain ⟨q,hq,h2⟩ := segmentSlope hg (fun u => (x,m x,u * e)) (0,0,1) e
    (by
      intro u hu
      exact ⟨hx, by simpa using (abs_nonneg _).trans hy,
        mul_nonneg hu.1 he.1, (mul_le_of_le_one_left he.1 hu.2).trans he.2⟩)
    (by
      intro u
      simpa using (hasDerivAt_const u x).prodMk
        ((hasDerivAt_const u (m x)).prodMk ((hasDerivAt_id' u).mul_const e)))
  simp [hr] at h1 h2
  exact ⟨_, hneg p hp, q, hq, by rw [← h2, ← h1, sub_add_cancel]⟩

private theorem scalarFast {z dz : ℝ → ℝ} {b B c e : ℝ}
    (hc : 0 < c) (he : 0 < e) (hB : 0 ≤ B)
    (hd : ∀ s ∈ Icc 0 b, HasDerivWithinAt z (dz s) (Icc 0 b) s)
    (h : ∀ s ∈ Icc 0 b, ∃ a ≤ -c, ∃ r : ℝ, |r| ≤ B ∧ dz s = a / e * z s + r)
    (t : ℝ) (ht : t ∈ Icc 0 b) :
    |z t| ≤ |z 0| * exp (-c * t / e) + B / c * e * (1 - exp (-c * t / e)) := by
  rw [abs_le, neg_le]
  constructor
  · refine compareFast (w := fun s => -z s) (dw := fun s => -dz s) hc he (abs_nonneg _) hB
      (fun s hs => (hd s hs).neg) (neg_le_abs _) ?_ t ht
    intro s hs hn
    obtain ⟨a,ha,r,hr,eq⟩ := h s hs
    rw [eq, neg_add, ← mul_neg]
    exact add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha he.le) hn)
      ((neg_le_abs _).trans hr)
  · refine compareFast hc he (abs_nonneg _) hB hd (le_abs_self _) ?_ t ht
    intro s hs hn
    obtain ⟨a,ha,r,hr,eq⟩ := h s hs
    rw [eq]
    exact add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha he.le) hn)
      ((le_abs_self _).trans hr)

/-- Uniform transient and integrated fast error on every initial interval in the tube. -/
theorem fastDeviation : Fast.estimate := by
  intro E _ _ _ f g m X T ρ R e₀ c _ _ _ _ hc hX K D hm hroot hf hg hneg
  have hK : IsCompact K := by
    apply (isCompact_Icc.prod (isCompact_closedBall (0 : E) ρ)).image_of_continuousOn
    exact (hX.comp continuousOn_fst (fun _ hp => hp.1)).add continuousOn_snd
  have hD : IsCompact D := compactRegion hK hm
  have cm : ContinuousOn (fun p : E × ℝ × ℝ => fderiv ℝ m p.1 (f p)) D := by
    intro p hp
    exact (((hm _ hp.1).continuousAt_fderiv one_ne_zero).comp continuousAt_fst).clm_apply
      (hf p hp).continuousAt |>.continuousWithinAt
  have cg : ContinuousOn (fun p => fderiv ℝ g p (0,0,1)) D := by
    intro p hp
    exact ((hg p hp).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
      |>.continuousWithinAt
  obtain ⟨M,hM⟩ := hD.exists_bound_of_continuousOn cm
  obtain ⟨G,hG⟩ := hD.exists_bound_of_continuousOn cg
  let B := |G| + |M|
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B,hB,?_⟩
  intro e he he₀ b hb x y hx hy hclose z hz
  have mem : ∀ s ∈ Icc 0 b, x s ∈ K := by
    intro s hs
    refine ⟨(s,x s - X s), ⟨⟨hs.1,hs.2.trans hb.2⟩,?_⟩, by simp⟩
    simpa [Metric.mem_closedBall] using hclose s hs
  let dz := fun s => g (x s,y s,e) / e - fderiv ℝ m (x s) (f (x s,y s,e))
  have hd : ∀ s ∈ Icc 0 b, HasDerivWithinAt z (dz s) (Icc 0 b) s := by
    intro s hs
    exact (hy.2 s hs).sub (((hm _ (mem s hs)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt s (hx.2 s hs))
  have h : ∀ s ∈ Icc 0 b, ∃ a ≤ -c, ∃ r : ℝ, |r| ≤ B ∧ dz s = a / e * z s + r := by
    intro s hs
    obtain ⟨a,ha,q,hq,eq⟩ := splitFast hg hneg (mem s hs) (hz s hs)
      ⟨he.le,he₀⟩ (hroot _ (mem s hs))
    refine ⟨a,ha,fderiv ℝ g q (0,0,1) - fderiv ℝ m (x s) (f (x s,y s,e)),?_,?_⟩
    · have hq' := hG q hq
      have hp' := hM (x s,y s,e) ⟨mem s hs,hz s hs,he.le,he₀⟩
      simp only [Real.norm_eq_abs] at hq' hp'
      exact (abs_sub _ _).trans (add_le_add (hq'.trans (le_abs_self _)) (hp'.trans (le_abs_self _)))
    · unfold dz z
      rw [eq]
      field_simp
      <;> ring
  have bound := scalarFast hc he hB hd h
  exact fun t ht => ⟨bound t ht, integrateFast hc he hB hb.2
    (fun s hs => (hd s hs).continuousWithinAt) bound t ht⟩

end JointExpansions.AN15
