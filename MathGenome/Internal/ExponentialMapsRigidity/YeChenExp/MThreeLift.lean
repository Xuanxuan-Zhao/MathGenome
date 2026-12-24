import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MThreeLift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MThreeMetric
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MHorizontal
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Convex.Contractible

noncomputable section

open Set Filter Function MeasureTheory
open scoped Asymptotics ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.MThreeData Specs.YeChenExp.MThreeLift
open Specs.YeChenExp.Exp (Parameter)
open private EdgeScale.a_pos EdgeScale.a_lt_d EdgeScale.d_lt_third EdgeScale.third_lt_b
  EdgeScale.gap_pos EdgeScale.orbit EdgeScale.right_le_neg_one from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MThreeEdges
open private eventually_edgeScale density_X_le_of_ball strip_subset_X from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MThreeEdges
open private one_piece_path from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic

theorem threeMarked_liftException : threeMarked_liftException_type := by
  intro c s
  have he : (liftException c s).Countable := by
    unfold liftException
    exact Set.countable_iUnion fun k => Set.countable_iUnion fun j =>
      iterate_preimage_countable c.property j (threeMarked_cover c (s k)).1.countable
  exact ⟨he, he.measure_zero _⟩

private theorem norm_f_lt_entryRadius (c : Parameter) (s : ThreeMarkedOrbitData)
    (A : ℝ) (hz : 0 < ‖s.z 2‖) (w : ℂ) :
    ‖Specs.YeChenExp.Exp.f (c : ℂ) w‖ < entryRadius s A ↔ w.re < h c s - A := by
  have hc : 0 < ‖(c : ℂ)‖ := norm_pos_iff.mpr c.property
  have heq : entryRadius s A = ‖(c : ℂ)‖ * Real.exp (h c s - A) := by
    change ‖s.z 2‖ * Real.exp (-A) =
      ‖(c : ℂ)‖ * Real.exp (Real.log (‖s.z 2‖ / ‖(c : ℂ)‖) - A)
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (div_pos hz hc), ← mul_assoc,
      mul_div_cancel₀ _ hc.ne']
  rw [heq]
  change ‖(c : ℂ) * Complex.exp w‖ < _ ↔ _
  rw [norm_mul, Complex.norm_exp, mul_lt_mul_iff_right₀ hc, Real.exp_lt_exp]

theorem threeMarked_firstCrossing : threeMarked_firstCrossing_type := by
  intro c l s A E C hs hA ⟨r, hr, hsep⟩ ⟨r₀, hr₀, hentry⟩
  filter_upwards [eventually_edgeScale hs, tendsto_atTop.mp hA 0,
    hs.1.eventually_lt_const (lt_min hr hr₀)] with k hk ha hb
  have hz := (EdgeScale.a_pos hk).trans ((EdgeScale.a_lt_d hk).trans (EdgeScale.d_lt_third hk))
  have hp : 0 < entryRadius (s k) (A k) := mul_pos hz (Real.exp_pos _)
  have hlt : entryRadius (s k) (A k) < min r r₀ := by
    apply lt_of_le_of_lt _ ((EdgeScale.third_lt_b hk).trans hb)
    have he : Real.exp (-A k) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    change ‖(s k).z 2‖ * Real.exp (-A k) ≤ _
    simpa using mul_le_mul_of_nonneg_left he hz.le
  intro x hx
  obtain ⟨n, hn, hj, hc⟩ := hentry _ ⟨hp, hlt.trans_le (min_le_right _ _)⟩ x hx
  cases n with
  | zero =>
    simp only [iterate_zero, id_eq] at hn
    exact False.elim (not_lt_of_ge (hlt.le.trans ((min_le_left _ _).trans (hsep x hx))) hn)
  | succ n =>
    rw [iterate_succ_apply'] at hn hc
    have hw := (norm_f_lt_entryRadius c (s k) (A k) hz _).mp hn
    refine ⟨n, ⟨hw, ?_⟩, ⟨by linarith, ?_⟩, fun j hjn => hj j (by omega), ?_⟩
    · intro j hjn
      have hj' := hj (j + 1) (by omega)
      rw [iterate_succ_apply'] at hj'
      exact le_of_not_gt (fun hlt' =>
        (not_lt_of_ge hj') ((norm_f_lt_entryRadius c (s k) (A k) hz _).mpr hlt'))
    · have hnorm : ‖(c : ℂ)‖ * Real.exp ((h c (s k) - A k) - C) ≤
          ‖(c : ℂ)‖ * Real.exp (((Specs.YeChenExp.Exp.f (c : ℂ))^[n] x).re) := by
        convert hc using 1
        · change _ = Real.exp (-C) * (‖(s k).z 2‖ * Real.exp (-A k))
          rw [show h c (s k) - A k - C = h c (s k) + (-A k + -C) by ring,
            Real.exp_add, Real.exp_add]
          have he : Real.exp (h c (s k)) = ‖(s k).z 2‖ / ‖(c : ℂ)‖ :=
            Real.exp_log (div_pos hz (norm_pos_iff.mpr c.property))
          rw [he, ← mul_assoc, mul_div_cancel₀ _ (norm_pos_iff.mpr c.property).ne']
          ring
        · change _ = ‖(c : ℂ) * Complex.exp ((Specs.YeChenExp.Exp.f (c : ℂ))^[n] x)‖
          rw [norm_mul, Complex.norm_exp]
      have hre := Real.exp_le_exp.mp
        ((mul_le_mul_iff_right₀ (norm_pos_iff.mpr c.property)).mp hnorm)
      linarith
    · rw [iterate_succ_apply']
      exact hn

private theorem segment_length_le {U : Set ℂ} {x z : ℂ} {D : ℝ}
    (hD : ∀ w ∈ range (Path.segment x z), hyperbolicDensity U w ≤ D) :
    hyperbolicLength U (Path.segment x z) ≤ ENNReal.ofReal (D * ‖z - x‖) := by
  let γ := Path.segment x z
  change (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal
    (hyperbolicDensity U (γ.extend t) * ‖deriv γ.extend t‖)) ≤ _
  rw [← restrict_Ioo_eq_restrict_Icc]
  calc
    _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (D * ‖z - x‖) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have he : (γ.extend : ℝ → ℂ) =ᶠ[𝓝 t] fun v : ℝ => v • (z - x) + x := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with v hv
        simpa [γ, AffineMap.lineMap_apply] using Path.eqOn_extend_segment x z hv
      have hd : deriv γ.extend t = z - x := by
        rw [he.deriv_eq]
        simpa using (((hasDerivAt_id t).smul_const (z - x)).add_const x).deriv
      rw [hd]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (hD _ ⟨projIcc 0 1 zero_le_one t, rfl⟩) (norm_nonneg _))
    _ = _ := by simp [Real.volume_Ioo]

theorem threeMarked_radialLength : threeMarked_radialLength_type := by
  intro c l s A hs hA hAJ C S hS
  let D := Real.sinh S + Real.cosh S + 1
  have hD : 0 < D := by dsimp [D]; linarith [(Real.sinh_pos_iff.mpr hS), Real.one_le_cosh S]
  refine ⟨8 * D, by positivity, ?_⟩
  filter_upwards [eventually_edgeScale hs, tendsto_atTop.mp hA (max 1 C),
    hAJ.bound (show 0 < 1 / (4 * D) by positivity)] with k hk ha hsmall
  have ha1 : 1 ≤ A k := (le_max_left _ _).trans ha
  have hac : C ≤ A k := (le_max_right _ _).trans ha
  have hJp : 0 < J (s k) := EdgeScale.gap_pos hk
  rw [Real.norm_of_nonneg (by linarith : 0 ≤ A k), Real.norm_of_nonneg hJp.le,
    one_div_mul_eq_div, le_div_iff₀ (by positivity : 0 < 4 * D)] at hsmall
  intro σ hlow hu z hz
  let T := h c (s k) - σ.re
  have hT : 0 < T := by dsimp [T]; linarith
  have hT2 : T ≤ 2 * A k := by dsimp [T]; linarith
  have hre : σ.re < h c (s k) := by linarith
  let m : ℂ := ⟨h c (s k) - T * Real.cosh S, σ.im⟩
  have hball :
      hyperbolicBall {w : ℂ | w.re < h c (s k)} σ (ENNReal.ofReal S) =
        Metric.ball m (T * Real.sinh S) :=
    ((hyperbolicBall_halfPlane _ _ _ hS.le).1 hre)
  change z ∈ hyperbolicBall {w : ℂ | w.re < h c (s k)} σ (ENNReal.ofReal S) at hz
  rw [hball] at hz
  have hsinh := (Real.sinh_pos_iff.mpr hS)
  have hcosh := Real.one_le_cosh S
  have hmσ : ‖m - σ‖ = T * (Real.cosh S - 1) := by
    have he : m - σ = ((T * (1 - Real.cosh S) : ℝ) : ℂ) := by
      apply Complex.ext
      · change h c (s k) - T * Real.cosh S - σ.re = _
        simp only [Complex.ofReal_re]
        dsimp [T]
        ring
      · simp [m]
    rw [he, Complex.norm_real, Real.norm_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hT.le (by linarith))]
    ring
  have hdist : ‖z - σ‖ ≤ T * (D - 1) := by
    have hzm : ‖z - m‖ < T * Real.sinh S := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    calc
      ‖z - σ‖ ≤ ‖z - m‖ + ‖m - σ‖ := by simpa only [dist_eq_norm] using dist_triangle z m σ
      _ ≤ T * (D - 1) := by
        rw [hmσ]
        dsimp [D]
        linarith
  have hrange : range (Path.segment σ z) ⊆ Metric.closedBall σ (T * (D - 1)) := by
    rw [Path.range_segment]
    exact (convex_closedBall σ _).segment_subset
      (Metric.mem_closedBall_self (by
        apply mul_nonneg hT.le
        dsimp [D]
        linarith)) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hdist)
  have hnear (w : ℂ) (hw : w ∈ range (Path.segment σ z)) :
      |w.re - h c (s k)| ≤ J (s k) / 2 := by
    have hnorm : ‖w - σ‖ ≤ T * (D - 1) := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hrange hw
    have hreal : |w.re - σ.re| ≤ ‖w - σ‖ := by
      simpa only [Complex.sub_re] using Complex.abs_re_le_norm (w - σ)
    have hσ : |σ.re - h c (s k)| = T := by
      rw [abs_of_neg (sub_neg.mpr hre)]
      dsimp [T]
      ring
    calc
      |w.re - h c (s k)| ≤ |w.re - σ.re| + |σ.re - h c (s k)| := by
        rw [← show w.re - σ.re + (σ.re - h c (s k)) = w.re - h c (s k) by ring]
        exact abs_add_le _ _
      _ ≤ T * D := by rw [hσ]; linarith
      _ ≤ J (s k) / 2 := by nlinarith [mul_le_mul_of_nonneg_right hT2 hD.le]
  refine ⟨fun w hw => strip_subset_X hk (by
    change |w.re - h c (s k)| < J (s k)
    linarith [hnear w hw, (EdgeScale.gap_pos hk)]), ?_⟩
  have hbd (w : ℂ) (hw : w ∈ range (Path.segment σ z)) :
      hyperbolicDensity (X c (s k)) w ≤ 4 / J (s k) := by
    have hb : Metric.ball w (J (s k) / 2) ⊆ X c (s k) := by
      intro v hv
      apply strip_subset_X hk
      change |v.re - h c (s k)| < J (s k)
      have hv' : ‖v - w‖ < J (s k) / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hv
      have hrel : |v.re - w.re| ≤ ‖v - w‖ := by
        simpa only [Complex.sub_re] using Complex.abs_re_le_norm (v - w)
      have he : |v.re - h c (s k)| ≤ |v.re - w.re| + |w.re - h c (s k)| := by
        rw [← show v.re - w.re + (w.re - h c (s k)) = v.re - h c (s k) by ring]
        exact abs_add_le _ _
      linarith [hnear w hw]
    calc
      _ ≤ 2 / (J (s k) / 2) := density_X_le_of_ball hk (by positivity) hb
      _ = 4 / J (s k) := by rw [div_div_eq_mul_div]; norm_num
  apply (segment_length_le hbd).trans
  apply ENNReal.ofReal_le_ofReal
  rw [div_mul_eq_mul_div, ← mul_div_assoc (8 * D)]
  apply div_le_div_of_nonneg_right _ hJp.le
  have hb : ‖z - σ‖ ≤ 2 * A k * D := by
    nlinarith [mul_le_mul_of_nonneg_right hT2 hD.le]
  nlinarith


open private partition_displacement_le path_extend_mem from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
open private open_Y third_array orbit_not_Y normalized_density_lower from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MThreeEdges

private theorem distance_of_potential {U : Set ℂ} {z w : ℂ} {F : ℂ → ℝ} {ε : ℝ}
    (hs : ContDiff ℝ 1 F) (he : 0 ≤ ε)
    (hF : ∀ q ∈ U, ε * ‖fderiv ℝ F q‖ ≤ hyperbolicDensity U q)
    (hz : F z = 0) (hw : F w = 1) :
    ENNReal.ofReal ε ≤ hyperbolicDistance U z w := by
  unfold hyperbolicDistance Specs.YeChenExp.Geometry.hyperbolicDistance
  apply le_iInf
  rintro ⟨γ, ⟨n, ts, ht, h0, h1, hc⟩, hγ⟩
  let G : ℝ → ℝ := fun t => ε * F (γ.extend t)
  have hG (i : Fin n) : ContDiffOn ℝ 1 G (Icc (ts i.castSucc) (ts i.succ)) :=
    contDiffOn_const.mul (hs.comp_contDiffOn (hc i))
  have hspeed (i : Fin n) (t : ℝ) (hti : t ∈ Ioo (ts i.castSucc) (ts i.succ)) :
      ‖deriv G t‖ₑ ≤ ENNReal.ofReal
        (hyperbolicDensity U (γ.extend t) * ‖deriv γ.extend t‖) := by
    have hd := ((hc i).differentiableOn (by norm_num) t (Ioo_subset_Icc_self hti)).differentiableAt
      (Icc_mem_nhds hti.1 hti.2)
    have hder : HasDerivAt G
        (ε * fderiv ℝ F (γ.extend t) (deriv γ.extend t)) t :=
      (((hs.differentiable (by norm_num) _).hasFDerivAt).comp_hasDerivAt t hd.hasDerivAt).const_mul ε
    rw [← ofReal_norm, hder.deriv, norm_mul, Real.norm_of_nonneg he]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ε * (‖fderiv ℝ F (γ.extend t)‖ * ‖deriv γ.extend t‖) :=
        mul_le_mul_of_nonneg_left ((fderiv ℝ F (γ.extend t)).le_opNorm _) he
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hF _ (path_extend_mem hγ t)) (norm_nonneg _)
  have hh := partition_displacement_le ht hG hspeed
  rw [h0, h1] at hh
  change ENNReal.ofReal ε ≤ ∫⁻ t in Icc (0 : ℝ) 1, _
  simpa [G, γ.extend_zero, γ.extend_one, hz, hw] using hh

private theorem bump_deriv_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (b : ContDiffBump (0 : V)) :
    ∃ K > (0 : ℝ), ∀ q, ‖fderiv ℝ b q‖ ≤ K := by
  have hc : Continuous (fun q => ‖fderiv ℝ b q‖) :=
    ((b.contDiff (n := 1)).continuous_fderiv (by norm_num)).norm
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : V) b.rOut).bddAbove_image hc.continuousOn
  refine ⟨max 1 K, by positivity, fun q => ?_⟩
  by_cases hq : q ∈ Metric.closedBall 0 b.rOut
  · exact (hK (mem_image_of_mem _ hq)).trans (le_max_right _ _)
  · rw [fderiv_of_notMem_tsupport ℝ (by rwa [b.tsupport_eq] : q ∉ tsupport b), norm_zero]
    positivity

private theorem bump_distance {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {U : Set ℂ} {z w : ℂ}
    {b : ContDiffBump (0 : V)} {K D ε : ℝ} (hK : ∀ q, ‖fderiv ℝ b q‖ ≤ K)
    {L : ℂ →L[ℝ] V} {v : V} (hL : ‖L‖ ≤ D)
    (he : 0 ≤ ε) (_hD : 0 ≤ D)
    (hρ : ∀ q, 0 ≤ hyperbolicDensity U q)
    (hρ' : ∀ q ∈ U, ‖L q + v‖ ≤ b.rOut → ε * (K * D) ≤ hyperbolicDensity U q)
    (hz : b.rOut ≤ ‖L z + v‖) (hw : ‖L w + v‖ ≤ b.rIn) :
    ENNReal.ofReal ε ≤ hyperbolicDistance U z w := by
  let F : ℂ → ℝ := fun q => b (L q + v)
  have hs : ContDiff ℝ 1 F := b.contDiff.comp (L.contDiff.add contDiff_const)
  refine distance_of_potential hs he (fun q hq => ?_)
    (b.zero_of_le_dist (by simpa [dist_zero_right] using hz))
    (b.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, dist_zero_right] using hw))
  have hd : fderiv ℝ F q = (fderiv ℝ b (L q + v)).comp L :=
    ((((b.contDiff (n := 1)).differentiable (by norm_num) _).hasFDerivAt).comp q
      (L.hasFDerivAt.add_const v)).fderiv
  rw [hd]
  by_cases hq' : ‖L q + v‖ ≤ b.rOut
  · exact (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hK _) hL (norm_nonneg _) (le_trans (norm_nonneg _) (hK (L q + v))))) he).trans
      (hρ' q hq hq')
  · have hoff : L q + v ∉ tsupport b := by
      rw [b.tsupport_eq, Metric.mem_closedBall, dist_zero_right]
      exact hq'
    simp only [fderiv_of_notMem_tsupport ℝ hoff, ContinuousLinearMap.zero_comp, norm_zero, mul_zero]
    exact hρ q

private theorem eventually_entryRatio {c : Parameter} {l : Filter ℕ}
    {s : ℕ → ThreeMarkedOrbitData} {A : ℕ → ℝ}
    (hs : Admissible c l s) (hA : Tendsto A l atTop) (hAJ : A =o[l] (fun k => J (s k))) :
    ∀ᶠ k in l, 2 * d (s k) < entryRadius (s k) (A k) := by
  filter_upwards [eventually_edgeScale hs, tendsto_atTop.mp (threeMarked_logGap hs) 4,
    tendsto_atTop.mp hA 0, hAJ.bound (by norm_num : 0 < (1/2 : ℝ))] with k hk hJ ha hsmall
  have hd : 0 < d (s k) := (EdgeScale.a_pos hk).trans (EdgeScale.a_lt_d hk)
  have hz := hd.trans (EdgeScale.d_lt_third hk)
  have hJp : 0 < J (s k) := EdgeScale.gap_pos hk
  rw [Real.norm_of_nonneg ha, Real.norm_of_nonneg hJp.le] at hsmall
  have hgap : 1 < Real.log (‖(s k).z 2‖ / d (s k)) - A k := by
    linarith [show J (s k) ≤ Real.log (‖(s k).z 2‖ / d (s k)) from min_le_left _ _]
  have h := Real.exp_lt_exp.mpr hgap
  rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (div_pos hz hd)] at h
  have he : 2 < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hh := mul_lt_mul_of_pos_left (he.trans h) hd
  simpa only [entryRadius, mul_comm (d (s k)) 2, ← mul_assoc,
    mul_div_cancel₀ _ hd.ne'] using hh

private theorem density_nonnegative (U : Set ℂ) (z : ℂ) : 0 ≤ hyperbolicDensity U z := by
  change 0 ≤ 2 / ‖deriv (pointedDiskCover U z) 0‖
  positivity

theorem threeMarked_barrierDistance : threeMarked_barrierDistance_type := by
  intro c l s A hs hA hAJ
  let b₁ : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
  let b₂ : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
  obtain ⟨K₁, hK₁, hb₁⟩ := bump_deriv_bound b₁
  obtain ⟨K₂, hK₂, hb₂⟩ := bump_deriv_bound b₂
  obtain ⟨C, hC, hmark⟩ := hs.2.2.2.1.1
  obtain ⟨⟨B, hB, hupper⟩, ⟨L, hL, hlower⟩⟩ := hs.2.2.2.2.2.1
  obtain ⟨m, hm, hbound⟩ :=
    hyperbolicDensity_two_punctures_bounded (zero_ne_one' ℂ) ((2 + C) * L)
  obtain ⟨a, ha, harray⟩ := hyperbolicDensity_vertical_array
  let ε := min ((m / B) / K₁) ((a / 4) / K₂)
  have he : 0 < ε := lt_min (by positivity) (by positivity)
  refine ⟨ε, he, ?_⟩
  filter_upwards [eventually_edgeScale hs, hmark, hupper, hlower, eventually_entryRatio hs hA hAJ,
    tendsto_atTop.mp hA 1] with k hk hmark hupper hlower hr ha1
  intro z hz hzr hzre w hw hwe
  rcases hwe with hcircle | hline
  · have hd : 0 < d (s k) := (EdgeScale.a_pos hk).trans (EdgeScale.a_lt_d hk)
    have hdiff : (s k).z 0 ≠ (s k).z 1 := by
      intro heq
      rw [heq, sub_self, norm_zero, mul_zero] at hlower
      exact hd.not_ge hlower
    have hn : ‖(s k).z 1 - (s k).z 0‖ = ‖(s k).z 0 - (s k).z 1‖ := norm_sub_rev _ _
    have hu : (s k).z 0 ∉ Y c (s k) := by
      change (s k).z 0 ∉ ThreeMarkedOrbitData.Y c (s k)
      simpa using orbit_not_Y c (s k) 0 0 (by have := (EdgeScale.orbit hk 0).1; omega)
    have hv : (s k).z 1 ∉ Y c (s k) := by
      change (s k).z 1 ∉ ThreeMarkedOrbitData.Y c (s k)
      simpa using orbit_not_Y c (s k) 1 0 (by have := (EdgeScale.orbit hk 1).1; omega)
    let M : ℂ →L[ℝ] ℂ := (d (s k))⁻¹ • ContinuousLinearMap.id ℝ ℂ
    have hM (q : ℂ) : ‖M q + 0‖ = ‖q‖ / d (s k) := by
      simp [M, abs_of_pos hd, div_eq_inv_mul, Real.norm_eq_abs]
    have hMn : ‖M‖ ≤ (d (s k))⁻¹ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro q
      simpa [div_eq_inv_mul] using (hM q).le
    apply bump_distance (b := b₁) hb₁ (v := 0) hMn he.le (by positivity)
      (density_nonnegative _) ?_ ?_ ?_
    · intro q hq hq'
      have hqnorm : ‖q‖ ≤ 2 * d (s k) := (div_le_iff₀ hd).mp ((hM q) ▸ hq')
      have hR : ‖(q - (s k).z 0) / ((s k).z 1 - (s k).z 0)‖ ≤ (2 + C) * L := by
        rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hdiff.symm)), mul_assoc, hn]
        calc
          ‖q - (s k).z 0‖ ≤ (2 + C) * d (s k) := by linarith [norm_sub_le q ((s k).z 0)]
          _ ≤ _ := mul_le_mul_of_nonneg_left hlower (by positivity)
      have hden := normalized_density_lower (open_Y c (s k)) hdiff hu hv hq hbound hR
      calc
        ε * (K₁ * (d (s k))⁻¹) ≤ ((m / B) / K₁) * (K₁ * (d (s k))⁻¹) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ = m / (B * d (s k)) := by field_simp
        _ ≤ m / ‖(s k).z 1 - (s k).z 0‖ := by
          rw [hn]
          exact div_le_div_of_nonneg_left hm.le (norm_pos_iff.mpr (sub_ne_zero.mpr hdiff)) hupper
        _ ≤ _ := hden
    · rw [hM]
      exact (le_div_iff₀ hd).mpr (hr.le.trans hzr)
    · rw [hM, hcircle, div_self hd.ne']
  · obtain ⟨α, hα⟩ := third_array hk
    have hApos : 0 < A k := by linarith
    let M : ℂ →L[ℝ] ℝ := (A k)⁻¹ • Complex.reCLM
    let v := - (h c (s k) - 2 * A k) / A k
    have hM (q : ℂ) : M q + v = (q.re - (h c (s k) - 2 * A k)) / A k := by
      simp only [M, v, smul_apply, Complex.reCLM_apply, smul_eq_mul]
      ring
    have hMn : ‖M‖ ≤ (A k)⁻¹ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro q
      change ‖(A k)⁻¹ * q.re‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hApos.le), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm q) (by positivity)
    apply bump_distance (b := b₂) hb₂ (v := v) hMn he.le (by positivity)
      (density_nonnegative _) ?_ ?_ ?_
    · intro q hq hq'
      have hclose : |q.re - (h c (s k) - 2 * A k)| ≤ A k := by
        rw [hM, Real.norm_eq_abs, abs_div, abs_of_pos hApos] at hq'
        simpa [b₂] using (div_le_iff₀ hApos).mp hq'
      have hnear : |q.re - h c (s k)| ≤ 3 * A k := by
        have := abs_add_le (q.re - (h c (s k) - 2 * A k)) (-(2 * A k))
        rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ 2 * A k)] at this
        rw [show q.re - (h c (s k) - 2 * A k) + -(2 * A k) = q.re - h c (s k) by ring] at this
        linarith
      calc
        ε * (K₂ * (A k)⁻¹) ≤ ((a / 4) / K₂) * (K₂ * (A k)⁻¹) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = a / (4 * A k) := by field_simp
        _ ≤ a / (1 + |q.re - h c (s k)|) :=
          div_le_div_of_nonneg_left ha.le (by positivity) (by linarith)
        _ ≤ _ := harray (open_Y c (s k)) hα q hq
    · rw [hM, Real.norm_eq_abs, abs_of_nonneg (by
        apply div_nonneg _ hApos.le
        linarith)]
      apply (le_div_iff₀ hApos).mpr
      change 1 * A k ≤ _
      linarith
    · rw [hM, hline, sub_self, zero_div, norm_zero]
      norm_num [b₂]

open private distance_le_length from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
open private yComplement_discrete from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MThreeMetric
open private hyperbolicComponent_of_two_omissions from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ArrayMetric

private theorem segment_piecewiseC1 (x y : ℂ) : PiecewiseC1 (Path.segment x y) := by
  apply one_piece_path
  exact (show ContDiff ℝ 1 (fun t : ℝ => t • (y - x) + x) by fun_prop).contDiffOn.congr
    (fun t ht => by simpa [AffineMap.lineMap_apply] using Path.eqOn_extend_segment x y ht)

private theorem comparison_length {c : Parameter} {s : ThreeMarkedOrbitData} {A : ℝ}
    (hcomp : ∀ z ∈ Y c s, d s ≤ ‖z‖ → h c s - 2 * A ≤ z.re →
      hyperbolicDensity (X c s) z ≤ hyperbolicDensity (Y c s) z)
    {x y : ℂ} (γ : Path x y)
    (hγ : ∀ z ∈ range γ, z ∈ Y c s ∧ d s < ‖z‖ ∧ h c s - 2 * A < z.re) :
    hyperbolicLength (X c s) γ ≤ hyperbolicLength (Y c s) γ := by
  change (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal
    (hyperbolicDensity (X c s) (γ.extend t) * ‖deriv γ.extend t‖)) ≤ _
  apply lintegral_mono
  intro t
  have ht := hγ _ (γ.extend_range ▸ mem_range_self t)
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (hcomp _ ht.1 ht.2.1.le ht.2.2.le) (norm_nonneg _))

/-- Each lift preserves length in the covering metric. Reading it in the
target metric for the next lift can only decrease its length. -/
private theorem shortInverse {c : Parameter} {s : ThreeMarkedOrbitData} {A ε : ℝ}
    {D : Set ℂ} {σ : ℂ} (hD : IsOpen D) (hsc : IsSimplyConnected D) (hconv : Convex ℝ D)
    (hσ : σ ∈ D) {δ : ℝ≥0∞} (hδ : δ < ENNReal.ofReal ε)
    (hradial : ∀ z ∈ D, range (Path.segment σ z) ⊆ X c s ∧
      hyperbolicLength (X c s) (Path.segment σ z) ≤ δ)
    (hYhyp : ∀ z ∈ Y c s, IsHyperbolicComponent (Y c s) z)
    (hregion : ∀ z ∈ Y c s, d s ≤ ‖z‖ → h c s - 2 * A ≤ z.re → z ∈ X c s)
    (hcomp : ∀ z ∈ Y c s, d s ≤ ‖z‖ → h c s - 2 * A ≤ z.re →
      hyperbolicDensity (X c s) z ≤ hyperbolicDensity (Y c s) z)
    {n : ℕ} {x : ℂ} (hx : (Specs.YeChenExp.Exp.f (c : ℂ))^[n] x = σ)
    (hmark : ∀ j < n, let z := (Specs.YeChenExp.Exp.f (c : ℂ))^[j] x
      z ∈ Y c s ∧ d s < ‖z‖ ∧ h c s - 2 * A < z.re ∧
        ∀ w ∈ Y c s, (‖w‖ = d s ∨ w.re = h c s - 2 * A) →
          ENNReal.ofReal ε ≤ hyperbolicDistance (Y c s) z w) :
    ∃ g : ℂ → ℂ, UnivalentOn D g ∧ g σ = x ∧
      EqOn ((Specs.YeChenExp.Exp.f (c : ℂ))^[n] ∘ g) id D ∧
      (∀ j < n, ∀ z ∈ D, let w := (Specs.YeChenExp.Exp.f (c : ℂ))^[j] (g z)
        w ∈ Y c s ∧ d s < ‖w‖ ∧ h c s - 2 * A < w.re) ∧
      MapsTo g D (X c s) ∧
      ∀ z ∈ D, ∃ γ : Path x (g z), range γ ⊆ X c s ∧ PiecewiseC1 γ ∧
        hyperbolicLength (X c s) γ ≤ δ ∧ (∀ t, γ t = g (Path.segment σ z t)) := by
  have hcov := (threeMarked_cover c s).2
  have hrank : 1 < Module.rank ℝ ℂ := Complex.rank_real_complex ▸ Nat.one_lt_ofNat
  have hXcon : IsConnected (X c s) :=
    (threeMarked_cover c s).1.countable.isConnected_compl_of_one_lt_rank hrank
  have hYcon : IsConnected (Y c s) := by
    have hd : (Y c s)ᶜ.Countable :=
      (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete (yComplement_discrete c s)
    simpa only [compl_compl] using hd.isConnected_compl_of_one_lt_rank hrank
  induction n generalizing x with
  | zero =>
    have he : x = σ := hx
    subst x
    exact ⟨id, ⟨⟨hD, fun _ _ => differentiableAt_id⟩, injOn_id D⟩, rfl,
      fun _ _ => rfl, by simp,
      fun z hz => (hradial z hz).1 ⟨1, (Path.segment σ z).target⟩,
      fun z hz => ⟨Path.segment σ z, (hradial z hz).1, segment_piecewiseC1 _ _, (hradial z hz).2, fun _ => rfl⟩⟩
  | succ n ih =>
    have he : (Specs.YeChenExp.Exp.f (c : ℂ))^[n] (Specs.YeChenExp.Exp.f (c : ℂ) x) = σ := hx
    have hmark' (j : ℕ) (hj : j < n) := hmark (j + 1) (by omega)
    obtain ⟨u, hu, huσ, hue, huinside, hux, hpaths⟩ :=
      ih he (fun j hj => by simpa only [iterate_succ_apply] using hmark' j hj)
    have hzero := hmark 0 (Nat.zero_lt_succ n)
    change x ∈ Y c s ∧ d s < ‖x‖ ∧ h c s - 2 * A < x.re ∧ _ at hzero
    obtain ⟨g, hg, hgy, hgσ, hge, _⟩ := Cover.pointed_holomorphic_lift
      Cover.plane_atlas Cover.plane_atlas Cover.plane_atlas hsc hcov
        ((Cover.plane_holomorphic_iff D u).mpr hu.1) hux hσ hzero.1 huσ.symm
    have hgh := (Cover.plane_holomorphic_iff D g).mp hg
    have hgcont : ContinuousOn g D := hg.2.1
    have hΓ (z : ℂ) (hz : z ∈ D) :
        ∃ Γ : Path x (g z), range Γ ⊆ Y c s ∧ PiecewiseC1 Γ ∧
          hyperbolicLength (Y c s) Γ ≤ δ ∧ (∀ t, Γ t = g (Path.segment σ z t)) := by
      obtain ⟨γ, hγ, hγs, hlen, hγeq⟩ := hpaths z hz
      obtain ⟨w, Γ, hΓ, hproj, hΓs, hΓlen, huniq⟩ :=
        hyperbolicPath_lift γ hcov hYcon hXcon hYhyp hzero.1 rfl hγs hγ
      have hseg : range (Path.segment σ z) ⊆ D := by
        rw [Path.range_segment]
        exact hconv.segment_subset hσ hz
      let Γ' : Path x (g z) :=
        ((Path.segment σ z).map' (hgcont.mono hseg)).cast hgσ.symm rfl
      have hΓ'y (t : unitInterval) : Γ' t ∈ Y c s := hgy (hseg (mem_range_self t))
      have heq (t : unitInterval) : Γ t = g (Path.segment σ z t) := by
        apply (huniq (g z) Γ' (forall_mem_range.mpr hΓ'y) (fun u => ?_) t).symm
        exact (hge (hseg (mem_range_self u))).trans (hγeq u).symm
      have hw : w = g z := by simpa using heq 1
      subst w
      exact ⟨Γ, hΓ, hΓs, hΓlen.le.trans hlen, heq⟩
    have hno (z : ℂ) (hz : z ∈ D) :
        ‖g z‖ ≠ d s ∧ (g z).re ≠ h c s - 2 * A := by
      obtain ⟨Γ, hΓy, hΓs, hΓlen, hΓeq⟩ := hΓ z hz
      have hd := distance_le_length hΓs hΓy
      have hb := hzero.2.2.2 (g z) (hgy hz)
      exact ⟨fun e => (not_le_of_gt hδ) ((hb (Or.inl e)).trans (hd.trans hΓlen)),
        fun e => (not_le_of_gt hδ) ((hb (Or.inr e)).trans (hd.trans hΓlen))⟩
    have hinside (z : ℂ) (hz : z ∈ D) :
        g z ∈ Y c s ∧ d s < ‖g z‖ ∧ h c s - 2 * A < (g z).re := by
      refine ⟨hgy hz, ?_, ?_⟩
      · by_contra! hb
        have hi := hconv.isPreconnected.intermediate_value hz hσ hgcont.norm
        obtain ⟨u, hu, he⟩ := hi (show d s ∈ Icc ‖g z‖ ‖g σ‖ from
          ⟨hb, hgσ.symm ▸ hzero.2.1.le⟩)
        exact (hno u hu).1 he
      · by_contra! hb
        have hi := hconv.isPreconnected.intermediate_value hz hσ
          (Complex.continuous_re.comp_continuousOn hgcont)
        obtain ⟨u, hu, he⟩ := hi (show h c s - 2 * A ∈ Icc (g z).re (g σ).re from
          ⟨hb, hgσ.symm ▸ hzero.2.2.1.le⟩)
        exact (hno u hu).2 he
    have hge' (z : ℂ) (hz : z ∈ D) : Specs.YeChenExp.Exp.f (c : ℂ) (g z) = u z := hge hz
    have hiter : EqOn ((Specs.YeChenExp.Exp.f (c : ℂ))^[n + 1] ∘ g) id D := by
      intro z hz
      simpa only [comp_apply, iterate_succ_apply, hge' z hz] using hue hz
    have hmap : MapsTo g D (X c s) := fun z hz =>
      hregion _ (hinside z hz).1 (hinside z hz).2.1.le (hinside z hz).2.2.le
    refine ⟨g, ⟨hgh, fun z hz w hw he => ?_⟩, hgσ, hiter, ?_, hmap, ?_⟩
    · exact (hiter hz).symm.trans ((congrArg ((Specs.YeChenExp.Exp.f (c : ℂ))^[n + 1]) he).trans (hiter hw))
    · intro j hj z hz
      cases j with
      | zero => simpa only [iterate_zero, id_eq] using hinside z hz
      | succ j =>
        simpa only [iterate_succ_apply, hge' z hz] using huinside j (by omega) z hz
    · intro z hz
      obtain ⟨Γ, hΓy, hΓs, hΓlen, hΓeq⟩ := hΓ z hz
      have hinside' : ∀ w ∈ range Γ, w ∈ Y c s ∧ d s < ‖w‖ ∧ h c s - 2 * A < w.re := by
        rintro w ⟨t, rfl⟩
        rw [hΓeq t]
        apply hinside
        apply hconv.segment_subset hσ hz
        rw [← Path.range_segment]
        exact mem_range_self t
      exact ⟨Γ, fun w hw => hregion w (hinside' w hw).1 (hinside' w hw).2.1.le
        (hinside' w hw).2.2.le, hΓs, (comparison_length hcomp Γ hinside').trans hΓlen, hΓeq⟩

private theorem outside_exception {c : Parameter} {s : ℕ → ThreeMarkedOrbitData} {x : ℂ}
    (hx : x ∉ liftException c s) (k j : ℕ) :
    (Specs.YeChenExp.Exp.f (c : ℂ))^[j] x ∈ X c (s k) := by
  intro hbad
  exact hx (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨j, hbad⟩⟩)

private theorem affine_chart_image {h₀ S : ℝ} {σ : ℂ} (hS : 0 < S) (hσ : σ.re < h₀) :
    let T := h₀ - σ.re
    let L := fun ζ : ℂ => (h₀ : ℂ) + (T : ℂ) * ζ + Complex.I * (σ.im : ℂ)
    MapsTo L (horizontalChartDomain (ENNReal.ofReal S))
      (hyperbolicBall {z : ℂ | z.re < h₀} σ (ENNReal.ofReal S)) ∧ L (-1) = σ := by
  dsimp only
  let T := h₀ - σ.re
  let L := fun ζ : ℂ => (h₀ : ℂ) + (T : ℂ) * ζ + Complex.I * (σ.im : ℂ)
  have hT : 0 < T := sub_pos.mpr hσ
  have hdom : horizontalChartDomain (ENNReal.ofReal S) =
      Metric.ball (⟨-Real.cosh S, 0⟩ : ℂ) (Real.sinh S) := by
    change Specs.YeChenExp.Geometry.hyperbolicBall {z : ℂ | z.re < 0} (-1) (ENNReal.ofReal S) = _
    simpa [Specs.YeChenExp.Base.disk] using
      ((hyperbolicBall_halfPlane 0 (-1) S hS.le).1 (by norm_num))
  have himg : hyperbolicBall {z : ℂ | z.re < h₀} σ (ENNReal.ofReal S) =
      Metric.ball (⟨h₀ - T * Real.cosh S, σ.im⟩ : ℂ) (T * Real.sinh S) :=
    (hyperbolicBall_halfPlane h₀ σ S hS.le).1 hσ
  have hcenter : L ⟨-Real.cosh S, 0⟩ = (⟨h₀ - T * Real.cosh S, σ.im⟩ : ℂ) := by
    apply Complex.ext <;> simp [L, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
  constructor
  · change MapsTo L _ _
    rw [hdom, himg, ← hcenter]
    intro ζ hζ
    rw [Metric.mem_ball, dist_eq_norm] at hζ ⊢
    have he : L ζ - L ⟨-Real.cosh S, 0⟩ =
        (T : ℂ) * (ζ - ⟨-Real.cosh S, 0⟩) := by dsimp [L]; ring
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hT.le]
    exact mul_lt_mul_of_pos_left hζ hT
  · change L (-1) = σ
    apply Complex.ext <;> simp [L, T, Complex.mul_re, Complex.mul_im]

private theorem fixedCharts {c : Parameter} {l : Filter ℕ} {s : ℕ → ThreeMarkedOrbitData}
    {A : ℕ → ℝ} {E : Set ℂ} {C : ℝ}
    (hs : Admissible c l s) (hA : Tendsto A l atTop) (hAJ : A =o[l] (fun k => J (s k)))
    (hsep : ∃ r > (0 : ℝ), ∀ x ∈ E, r ≤ ‖x‖) (hentry : FirstEntryBound c E C)
    (S : ℝ) (hS : 0 < S) :
    ∀ᶠ k in l, ∀ x ∈ E \ liftException c s, ∃ P : HorizontalChart c x,
      P.h = h c (s k) ∧ P.S = ENNReal.ofReal S ∧
      FirstCrossing c x (h c (s k)) (A k) P.k ∧
      A k < (Specs.YeChenExp.MHorizontal.HorizontalChart.B P) ∧ (Specs.YeChenExp.MHorizontal.HorizontalChart.B P) ≤ A k + C ∧ StaysInside c (s k) (A k) P := by
  obtain ⟨ε, hε, hbar⟩ := threeMarked_barrierDistance hs hA hAJ
  obtain ⟨K, hK, hrad⟩ := threeMarked_radialLength hs hA hAJ C S hS
  obtain ⟨⟨B, hB, _⟩, ⟨L, hL, hsep'⟩⟩ := hs.2.2.2.2.2.1
  filter_upwards [eventually_edgeScale hs, tendsto_atTop.mp hA 1, hsep',
    threeMarked_firstCrossing hs hA hsep hentry, hbar, hrad, eventually_entryRatio hs hA hAJ,
    threeMarked_region hs hA hAJ, threeMarked_metricComparison hs hA hAJ,
    hAJ.bound (show 0 < ε / (2 * K) by positivity)] with k hk hAk hpair hcross hbar hrad hratio hregion hcmp hsmall
  have hJp : 0 < J (s k) := EdgeScale.gap_pos hk
  have hAp : 0 < A k := by linarith
  have hd : 0 < d (s k) := (EdgeScale.a_pos hk).trans (EdgeScale.a_lt_d hk)
  have hdiff : (s k).z 0 ≠ (s k).z 1 := by
    intro heq
    rw [heq, sub_self, norm_zero, mul_zero] at hpair
    exact hd.not_ge hpair
  have hou : (s k).z 0 ∉ Y c (s k) := by
    change (s k).z 0 ∉ ThreeMarkedOrbitData.Y c (s k)
    simpa using orbit_not_Y c (s k) 0 0 (by have := (EdgeScale.orbit hk 0).1; omega)
  have hov : (s k).z 1 ∉ Y c (s k) := by
    change (s k).z 1 ∉ ThreeMarkedOrbitData.Y c (s k)
    simpa using orbit_not_Y c (s k) 1 0 (by have := (EdgeScale.orbit hk 1).1; omega)
  have hYhyp (z : ℂ) (hz : z ∈ Y c (s k)) : IsHyperbolicComponent (Y c (s k)) z :=
    hyperbolicComponent_of_two_omissions (open_Y c (s k)) hdiff hou hov hz
  have hδ : ENNReal.ofReal (K * (A k / J (s k))) < ENNReal.ofReal ε := by
    apply (ENNReal.ofReal_lt_ofReal_iff hε).mpr
    rw [Real.norm_of_nonneg hAp.le, Real.norm_of_nonneg hJp.le] at hsmall
    have hh : A k / J (s k) ≤ ε / (2 * K) := (div_le_iff₀ hJp).mpr hsmall
    calc
      K * (A k / J (s k)) ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_left hh hK.le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  intro x hx
  obtain ⟨n, hfirst, ⟨hdepth, hdepth'⟩, hprev, _⟩ := hcross x hx.1
  let σ := (Specs.YeChenExp.Exp.f (c : ℂ))^[n] x
  let T := h c (s k) - σ.re
  have hσ : σ.re < h c (s k) := by
    change A k < h c (s k) - σ.re at hdepth
    linarith
  have hT : 0 < T := sub_pos.mpr hσ
  let D := hyperbolicBall {z : ℂ | z.re < h c (s k)} σ (ENNReal.ofReal S)
  let F := fun ζ : ℂ => (h c (s k) : ℂ) + (T : ℂ) * ζ + Complex.I * (σ.im : ℂ)
  obtain ⟨hF, hFσ⟩ := affine_chart_image hS hσ
  have hFmap : MapsTo F (horizontalChartDomain (ENNReal.ofReal S)) D := hF
  have hFn : F (-1) = σ := hFσ
  have hSpos : 0 < ENNReal.ofReal S := ENNReal.ofReal_pos.mpr hS
  have hm : (-1 : ℂ) ∈ horizontalChartDomain (ENNReal.ofReal S) := by
    simpa using horizontalChartDomain_neg_mem (ENNReal.ofReal S) 1 le_rfl
      (by simpa using hSpos)
  have hσD : σ ∈ D := hFn ▸ hFmap hm
  have hDb : D = Metric.ball (⟨h c (s k) - T * Real.cosh S, σ.im⟩ : ℂ)
      (T * Real.sinh S) := (hyperbolicBall_halfPlane _ _ _ hS.le).1 hσ
  have hsc : IsSimplyConnected D := by
    rw [hDb]
    let : ContractibleSpace (Metric.ball (⟨h c (s k) - T * Real.cosh S, σ.im⟩ : ℂ)
        (T * Real.sinh S)) := Metric.contractibleSpace_ball (mul_pos hT (Real.sinh_pos_iff.mpr hS))
    exact inferInstanceAs (SimplyConnectedSpace _)
  obtain ⟨g, hg, hgσ, hge, hginside, _, _⟩ := shortInverse
    (by rw [hDb]; exact Metric.isOpen_ball) hsc (by rw [hDb]; exact convex_ball _ _) hσD hδ
    (hrad σ hdepth hdepth') hYhyp hregion.1 hcmp (rfl : (Specs.YeChenExp.Exp.f (c : ℂ))^[n] x = σ)
    (fun j hj => by
      let w := (Specs.YeChenExp.Exp.f (c : ℂ))^[j] x
      have hw : w ∈ Y c (s k) := by
        change Specs.YeChenExp.Exp.f (c : ℂ) ((Specs.YeChenExp.Exp.f (c : ℂ))^[j] x) ∈ X c (s k)
        rw [← iterate_succ_apply' (Specs.YeChenExp.Exp.f (c : ℂ)) j x]
        exact outside_exception hx.2 k (j + 1)
      have hre := hfirst.2 j hj
      exact ⟨hw, by linarith [hprev j hj.le], by linarith,
        hbar w hw (hprev j hj.le) hre⟩)
  have hFdiff : Differentiable ℂ F := by
    dsimp [F]
    fun_prop
  have hFinj : Injective F := by
    intro z w he
    have hh : (T : ℂ) * z = (T : ℂ) * w := by
      dsimp [F] at he
      linear_combination he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hT.ne') hh
  let P : HorizontalChart c x :=
    { k := n, h := h c (s k), S := ENNReal.ofReal S, P := g ∘ F,
      radius_pos := hSpos
      univalent := ⟨⟨by
        change IsOpen (horizontalChartDomain (ENNReal.ofReal S))
        change IsOpen (Specs.YeChenExp.Geometry.hyperbolicBall {z : ℂ | z.re < 0} (-1) (ENNReal.ofReal S))
        rw [(hyperbolicBall_halfPlane 0 (-1) S hS.le).1 (by norm_num)]
        exact Metric.isOpen_ball,
        fun ζ hζ => (hg.1.2 _ (hFmap hζ)).comp ζ (hFdiff ζ)⟩,
        fun ζ hζ η hη he => hFinj (hg.2 (hFmap hζ) (hFmap hη) he)⟩
      mark := by rw [comp_apply, hFn, hgσ]
      lift_eq := fun ζ hζ => hge (hFmap hζ) }
  exact ⟨P, rfl, rfl, hfirst, hdepth, hdepth', fun j hj ζ hζ => hginside j hj _ (hFmap hζ)⟩

theorem threeMarked_horizontalCharts : threeMarked_horizontalCharts_type := by
  classical
  intro c l s A E C hl hs hA hAJ _ hsep hentry
  let Good (k n : ℕ) : Prop :=
    ∀ x ∈ E \ liftException c s, ∃ P : HorizontalChart c x,
      P.h = h c (s k) ∧ P.S = ENNReal.ofReal (n : ℝ) ∧
      FirstCrossing c x (h c (s k)) (A k) P.k ∧
      A k < (Specs.YeChenExp.MHorizontal.HorizontalChart.B P) ∧ (Specs.YeChenExp.MHorizontal.HorizontalChart.B P) ≤ A k + C ∧ StaysInside c (s k) (A k) P
  have hgood (n : ℕ) (hn : 0 < n) : ∀ᶠ k in l, Good k n :=
    fixedCharts hs hA hAJ hsep hentry n (by exact_mod_cast hn)
  let R (k : ℕ) := Nat.findGreatest (Good k) k
  have hR (n : ℕ) (hn : 0 < n) : ∀ᶠ k in l, n ≤ R k := by
    filter_upwards [hgood n hn, hl (eventually_ge_atTop n)] with k hg hk
    exact le_of_not_gt (fun he => Nat.findGreatest_is_greatest he hk hg)
  refine ⟨fun k => R k, ?_, ?_, ?_⟩
  · apply tendsto_atTop.mpr
    intro b
    obtain ⟨n, hn⟩ := exists_nat_gt (max b 0)
    have hp : 0 < n := by exact_mod_cast (le_max_right b 0).trans_lt hn
    exact (hR n hp).mono fun k hk => (le_max_left b 0).trans
      (hn.le.trans (Nat.cast_le.mpr hk))
  · apply tendsto_atBot.mpr
    intro b
    filter_upwards [eventually_edgeScale hs, tendsto_atTop.mp (threeMarked_logGap hs) (-b)] with k hk hj
    have hle : h c (s k) + J (s k) ≤ -1 := EdgeScale.right_le_neg_one hk
    linarith
  · filter_upwards [hR 1 (by omega)] with k hk
    change Good k (R k)
    exact Nat.findGreatest_of_ne_zero rfl (by omega : R k ≠ 0)

end YeChenExp
