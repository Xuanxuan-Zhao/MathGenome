import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.AiryPerturb
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.AiryGreen
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.LinearIVP
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
open scoped Real Interval
open Set MeasureTheory
namespace JointExpansions.AN15.Airy.Green
open private A B mc mp np ep tails size size_cont from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.AiryGreen
set_option maxHeartbeats 1000000
private lemma integrate {l r a s D : ℝ} {v g : ℝ → ℝ}
    (ha : a ∈ Icc l r) (hs : s ∈ Icc l r)
    (dv : ∀ t ∈ Icc l r, HasDerivWithinAt v (g t) (Icc l r) t)
    (cg : ContinuousOn g (Icc l r)) (hd : 0 ≤ D)
    (bg : ∀ t ∈ [[a,s]], |g t| ≤ D * m t ^ 2) :
    |v s - v a| ≤ D * |∫ t in l..r, m t ^ 2| := by
  have sub : [[a,s]] ⊆ Icc l r := uIcc_subset_Icc ha hs
  have ig := (cg.mono sub).intervalIntegrable (μ := volume)
  have eq : (∫ t in a..s, g t) = v s - v a := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right _ _ ig
    · exact fun t ht => ((dv t (sub ht)).mono sub).continuousWithinAt
    · intro t ht
      exact (((dv t (sub (Ioo_subset_Icc_self ht))).mono sub).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivWithinAt
  rw [← eq, intervalIntegral.abs_integral_eq_abs_integral_uIoc]
  have im := (mc.pow 2).intervalIntegrable (μ := volume) a s
  refine abs_integral_le_integral_abs.trans ?_
  refine (setIntegral_mono_on ig.def'.abs (im.def'.const_mul D) measurableSet_uIoc
    (fun t ht => bg t (Ioc_subset_Icc_self ht))).trans ?_
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hd
  refine (le_abs_self _).trans ?_
  rw [← intervalIntegral.abs_integral_eq_abs_integral_uIoc]
  apply intervalIntegral.abs_integral_mono_interval _ (Filter.Eventually.of_forall
    (fun t => sq_nonneg (m t))) ((mc.pow 2).intervalIntegrable _ _)
  rw [uIoc_of_le (ha.1.trans ha.2)]
  exact Ioc_subset_Ioc (le_min ha.1 hs.1) (max_le ha.2 hs.2)

private def sys (p : ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) := (z.2,(t+p t)*z.1)

private lemma variation {l r a : ℝ} {p f : ℝ → ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.SolvesIVP l r a (sys p) (f a, deriv f a) x)
    (hf : ∀ t, HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (t*f t) t)
    (t : ℝ) (ht : t ∈ Icc l r) (H J : ℝ → ℝ)
    (dH : HasDerivAt H (J t) t) (dJ : HasDerivAt J (t*H t) t) :
    HasDerivWithinAt (fun u => H u * ((x u).2 - deriv f u) - J u * ((x u).1 - f u))
      (H t * p t * (x t).1) (Icc l r) t := by
  have d := (hx.2.2.2 t ht).hasFDerivWithinAt
  have d1 : HasDerivWithinAt (fun u => (x u).1) (x t).2 (Icc l r) t := by
    simpa [sys] using d.fst.hasDerivWithinAt
  have d2 : HasDerivWithinAt (fun u => (x u).2) ((t+p t)*(x t).1) (Icc l r) t := by
    simpa [sys] using d.snd.hasDerivWithinAt
  convert (dH.hasDerivWithinAt.mul (d2.sub (hf t).2.hasDerivWithinAt)).sub
    (dJ.hasDerivWithinAt.mul (d1.sub (hf t).1.hasDerivWithinAt)) using 1
  <;> first | rfl | (simp only [Pi.sub_apply]; ring)

private def J (b c t : ℝ) := π * (b * deriv AiReal t - c * deriv BiReal t)
private def H (b c t : ℝ) := π * (b * AiReal t - c * BiReal t)
private lemma aux (b c t : ℝ) :
    HasDerivAt (H b c) (J b c t) t ∧ HasDerivAt (J b c) (t * H b c t) t := by
  constructor
  · exact (((A t).2.2.1.const_mul b).sub ((B t).2.2.1.const_mul c)).const_mul π
  · convert (((A t).2.2.2.const_mul b).sub ((B t).2.2.2.const_mul c)).const_mul π using 1
    · rfl
    unfold H
    ring

private lemma solve {l r a P G M F : ℝ} {p f w z : ℝ → ℝ}
    (hl : l < r) (ha : a ∈ Icc l r)
    (cp : ContinuousOn p (Icc l r)) (bp : ∀ t ∈ Icc l r, |p t| ≤ P)
    (hP : 0 < P) (hG : 0 < G) (hM : 0 < M) (hF : 0 < F)
    (massB : |∫ t in l..r, m t ^ 2| ≤ M) (small : G*P*M ≤ 1/2)
    (hf : ∀ t, HasDerivAt f (deriv f t) t ∧ HasDerivAt (deriv f) (t*f t) t)
    (bf : ∀ t, |f t| ≤ F*w t) (cw : Continuous w)
    (pw : ∀ t, 0 < w t) (pz : ∀ t, 0 < z t)
    (bk : ∀ s ∈ Icc l r, ∀ t ∈ [[a,s]],
      |K s t| * w t ≤ G * w s * m t ^ 2 ∧ |Ks s t| * w t ≤ G * z s * m t ^ 2) :
    ∃ x, ODE.SolvesIVP l r a (sys p) (f a, deriv f a) x ∧
      ∀ s ∈ Icc l r, |(x s).1 - f s| ≤ G*P*M*(2*F)*w s ∧
        |(x s).2 - deriv f s| ≤ G*P*M*(2*F)*z s := by
  obtain ⟨x,hx,_⟩ := secondOrderIVP (𝕂 := ℝ) hl ha (fun t => t+p t)
    (fun _ => 0) (fun _ => 0) (f a) (deriv f a) (continuousOn_id.add cp)
    continuousOn_const continuousOn_const
  have sol : ODE.SolvesIVP l r a (sys p) (f a, deriv f a) x := by
    simpa [sys] using! hx
  have cx : ContinuousOn x (Icc l r) := fun t ht => (sol.2.2.2 t ht).continuousWithinAt
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨a,ha⟩
    (cx.fst.abs.div cw.continuousOn (fun t _ => (pw t).ne'))
  let N := |(x u).1| / w u
  have hn : 0 ≤ N := div_nonneg (abs_nonneg _) (pw u).le
  have bx (t) (ht : t ∈ Icc l r) : |(x t).1| ≤ N * w t := (div_le_iff₀ (pw t)).mp (hm ht)
  have bound (s) (hs : s ∈ Icc l r) (b c W : ℝ) (hw : 0 < W)
      (bh : ∀ t ∈ [[a,s]], |H b c t| * w t ≤ G * W * m t ^ 2) :
      |H b c s * ((x s).2 - deriv f s) - J b c s * ((x s).1 - f s)| ≤ G*P*M*N*W := by
    have ch : Continuous (H b c) := continuous_iff_continuousAt.mpr fun t => (aux b c t).1.continuousAt
    have hh := integrate ha hs
      (fun t ht => variation sol hf t ht _ _ (aux b c t).1 (aux b c t).2)
      ((ch.continuousOn.mul cp).mul cx.fst) (by positivity : 0 ≤ G*W*P*N)
    simp only [sol.2.1, sub_self, mul_zero, sub_zero] at hh
    refine (hh ?_).trans ((mul_le_mul_of_nonneg_left massB (by positivity)).trans_eq (by ring))
    intro t ht
    have ht' := uIcc_subset_Icc ha hs ht
    rw [abs_mul, abs_mul]
    calc
      _ ≤ |H b c t| * P * (N * w t) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (bp t ht') (abs_nonneg _)) (bx t ht')
          (abs_nonneg _) (by positivity)
      _ = |H b c t| * w t * (P*N) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right (bh t ht) (by positivity : 0 ≤ P*N)).trans_eq (by ring)
  have val (s) (hs : s ∈ Icc l r) : |(x s).1 - f s| ≤ G*P*M*N*w s := by
    have eq : J (BiReal s) (AiReal s) s = -1 := by
      unfold J
      rw [← (identities.1 s).2]
      unfold Ks
      ring
    have h := bound s hs (BiReal s) (AiReal s) _ (pw s) (fun t ht => (bk s hs t ht).1)
    rw [show H (BiReal s) (AiReal s) s = 0 from (identities.1 s).1, eq] at h
    simpa using h
  have hn' : N ≤ 2*F := by
    have h := (abs_sub_abs_le_abs_sub (x u).1 (f u)).trans (val u hu)
    have k : N ≤ G*P*M*N + F := by
      apply (div_le_iff₀ (pw u)).mpr
      rw [add_mul]
      linarith [bf u]
    linarith [mul_le_mul_of_nonneg_right small hn]
  refine ⟨x,sol,fun s hs => ⟨(val s hs).trans ?_, ?_⟩⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn' (by positivity)) (pw s).le
  have h := bound s hs (deriv BiReal s) (deriv AiReal s) _ (pz s) (fun t ht => (bk s hs t ht).2)
  rw [show H (deriv BiReal s) (deriv AiReal s) s = 1 from (identities.1 s).2,
    show J (deriv BiReal s) (deriv AiReal s) s = 0 by unfold J; ring, one_mul, zero_mul, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn' (by positivity)) (pz s).le)

private lemma detRadius :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : ℝ × ℝ,
      |x.1 - AiReal 0| < ε → |x.2 - deriv AiReal 0| < ε →
      |y.1 - BiReal 0| < ε → |y.2 - deriv BiReal 0| < ε →
      x.1*y.2 - x.2*y.1 ≠ 0 := by
  let d : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z => z.1.1*z.2.2 - z.1.2*z.2.1
  let q := ((AiReal 0,deriv AiReal 0),(BiReal 0,deriv BiReal 0))
  have h : d q ≠ 0 := by
    intro e
    have k := (identities.1 0).2
    unfold Ks at k
    simp only [d,q] at e
    rw [mul_comm (deriv BiReal 0), e, mul_zero] at k
    exact zero_ne_one k
  have cd : Continuous d := by unfold d; fun_prop
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp (cd.continuousAt.eventually_ne h :
    {z | d z ≠ 0} ∈ nhds q)
  refine ⟨ε,he,fun x y h1 h2 h3 h4 => hb (a := (x,y)) ?_⟩
  simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq,q] using
    And.intro (And.intro h1 h2) (And.intro h3 h4)

private lemma airyBound : ∃ F : ℝ, 0 < F ∧ ∀ t,
    |AiReal t| ≤ F*(m t/E t) ∧ |BiReal t| ≤ F*(m t*E t) := by
  obtain ⟨R,D,h⟩ := tails
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    size_cont.continuousOn
  let F := max 1 (max D M)
  refine ⟨F, zero_lt_one.trans_le (le_max_left _ _), fun t => ?_⟩
  have b : size t ≤ F := by
    refine le_trans ?_ (le_max_right _ _)
    rcases le_total R t with ht|ht
    · exact le_max_of_le_left (h t ht).2
    rcases le_total (-R) t with hn|hn
    · exact le_max_of_le_right ((le_abs_self _).trans (hM t ⟨hn,ht⟩))
    · apply le_max_of_le_left
      simpa only [neg_neg] using (h (-t) (by linarith)).1
  simp only [size,max_le_iff] at b
  rw [← mul_div_assoc, le_div_iff₀ (ep t)]
  exact ⟨(div_le_iff₀ (mp t)).mp b.1, (div_le_iff₀ (mul_pos (mp t) (ep t))).mp b.2.2.1⟩

theorem perturb : Expected.perturb := by
  intro L U R hl hu cr
  obtain ⟨D,hd⟩ := isCompact_Icc.exists_bound_of_continuousOn cr
  let T := max 1 D
  have ht : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨G,hg,bg⟩ := estimates
  obtain ⟨M,hm,bm⟩ := mass L U hl hu
  obtain ⟨F,hf,bf⟩ := airyBound
  obtain ⟨ε,he,det⟩ := detRadius
  let C := G*T*M*(2*F)
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,min ((1/2)/(G*T*M)) (ε/C),hc,by positivity,?_⟩
  intro h hh hδ
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hδ
  have small := (lt_div_iff₀ (by positivity : 0 < G*T*M)).mp h1
  have close : C*h < ε := by rw [mul_comm]; exact (lt_div_iff₀ hc).mp h2
  let d := h ^ (-(2/3) : ℝ)
  let l := L*d
  let r := U*d
  have pd : 0 < d := by unfold d; positivity
  have nl : l < 0 := mul_neg_of_neg_of_pos hl pd
  have pr : 0 < r := mul_pos hu pd
  have lr := nl.trans pr
  let p := fun t => h ^ (4/3 : ℝ) * R (h ^ (2/3 : ℝ) * t)
  let P := h ^ (4/3 : ℝ) * T
  let Q := M * h ^ (-(1/3) : ℝ)
  have hp : 0 < P := by unfold P; positivity
  have hq : 0 < Q := by unfold Q; positivity
  have maps : MapsTo (fun t => h ^ (2/3 : ℝ) * t) (Icc l r) (Icc L U) := by
    have eq (X : ℝ) : h ^ (2/3 : ℝ) * (X*d) = X := by
      unfold d
      rw [Real.rpow_neg hh.le]
      have : 0 < h ^ (2/3 : ℝ) := by positivity
      field_simp
    intro t ht'
    exact ⟨(eq L).symm.le.trans (mul_le_mul_of_nonneg_left ht'.1 (by positivity)),
      (mul_le_mul_of_nonneg_left ht'.2 (by positivity : 0 ≤ h ^ (2/3 : ℝ))).trans (eq U).le⟩
  have cp : ContinuousOn p (Icc l r) :=
    continuousOn_const.mul (cr.comp (continuousOn_const.mul continuousOn_id) maps)
  have bp (t) (ht' : t ∈ Icc l r) : |p t| ≤ P := by
    unfold p P
    rw [abs_mul, abs_of_pos (by positivity : 0 < h ^ (4/3 : ℝ)), ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hd _ (maps ht')).trans (le_max_right _ _)) (by positivity)
  have scale : G*P*Q = h*(G*T*M) := by
    have e : h ^ (4/3 : ℝ) * h ^ (-(1/3) : ℝ) = h := by
      rw [← Real.rpow_add hh, show (4/3:ℝ) + -(1/3) = 1 by norm_num, Real.rpow_one]
    unfold P Q
    linear_combination G*T*M*e
  have sm : G*P*Q ≤ 1/2 := scale.le.trans small.le
  have ec : Continuous E := by unfold E; fun_prop
  obtain ⟨x,hx,ex⟩ := solve (f := AiReal) (w := fun s => m s/E s) (z := fun s => n s/E s)
    lr (right_mem_Icc.mpr lr.le) cp bp hp hg hq hf (bm h hh) sm
    (fun t => (A t).2.2) (fun t => (bf t).1) (mc.div ec (fun t => (ep t).ne'))
    (fun t => div_pos (mp t) (ep t)) (fun t => div_pos (np t) (ep t))
    (fun s hs t ht' => (bg s t).1 (by rw [uIcc_of_ge hs.2] at ht'; exact ht'.1))
  obtain ⟨y,hy,ey⟩ := solve (f := BiReal) (w := fun s => m s*E s) (z := fun s => n s*E s)
    lr (left_mem_Icc.mpr lr.le) cp bp hp hg hq hf (bm h hh) sm
    (fun t => (B t).2.2) (fun t => (bf t).2) (mc.mul ec)
    (fun t => mul_pos (mp t) (ep t)) (fun t => mul_pos (np t) (ep t))
    (fun s hs t ht' => (bg s t).2 (by rw [uIcc_of_le hs.1] at ht'; exact ht'.2))
  have e : G*P*Q*(2*F) = C*h := by rw [scale]; unfold C; ring
  rw [e] at ex ey
  refine ⟨x,y,hx,hy,fun s hs => ⟨(ex s hs).1,(ex s hs).2,ey s hs⟩,?_⟩
  have ax := ex 0 ⟨nl.le,pr.le⟩
  have ay := ey 0 ⟨nl.le,pr.le⟩
  have e0 : E 0 = 1 := by norm_num [E, Real.zero_rpow]
  simp [m,n,e0] at ax ay
  exact det _ _ (ax.1.trans_lt close) (ax.2.trans_lt close) (ay.1.trans_lt close) (ay.2.trans_lt close)

end JointExpansions.AN15.Airy.Green
