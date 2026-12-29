import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PlaneComparison
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ContinuousMajorants
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.PoissonHarmonic

noncomputable section
open Metric Filter Topology InnerProductSpace MeasureTheory Real Set
open scoped ENNReal
namespace FourVolumes.AN05
open D12Complex.PoissonHarmonic

theorem poissonBoundary : Specs.poissonBoundary := by
  intro R hR b hb w hw
  change Tendsto (poissonIntegral R b) _ _
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let e := ε / 3
  have he : 0 < e := by unfold e; positivity
  obtain ⟨δ, hd, hδ⟩ := Metric.continuousWithinAt_iff.mp (hb w hw) e he
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn
    (hb.sub (continuousOn_const (c := b w)))
  have hw' : ‖w‖ = R := by simpa using hw
  have hnear : ∀ᶠ z : ℂ in 𝓝 w, (R^2 - ‖z‖^2) * C < e * (δ/2)^2 := by
    apply (show Continuous (fun z : ℂ => (R^2 - ‖z‖^2) * C) by fun_prop).continuousAt.eventually
      (gt_mem_nhds _)
    simp only [hw', sub_self, zero_mul]
    positivity
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (inter_mem hnear (ball_mem_nhds w (half_pos hd)))] with z hz hz'
  have hn : ‖z‖ < R := by simpa using hz
  let K := kernel R z
  have hk : ContinuousOn K (sphere 0 R) := by
    apply continuousOn_const.div (by fun_prop)
    intro x hx
    have hx' : ‖x‖ = R := by simpa using hx
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (by rintro rfl; exact hn.ne hx')))
  have hi := hk.circleIntegrable hR.le
  have h1 : circleAverage K 0 R = 1 := kernel_normalized R hR z hn
  have hc : CircleIntegrable (fun _ : ℂ => e) 0 R := continuousOn_const.circleIntegrable hR.le
  have hi' := (hk.mul (hb.sub (continuousOn_const (c := b w)))).circleIntegrable hR.le
  have hle : |circleAverage (fun x => K x * (b x - b w)) 0 R| ≤ e + e := by
    refine abs_circleAverage_le_circleAverage_abs.trans ?_
    have hm := circleAverage_mono hi'.abs
      (((continuousOn_const (c := e)).mul hk).circleIntegrable hR.le |>.add hc)
    refine le_trans (hm ?_) ?_
    · intro x hx
      rw [abs_of_pos hR] at hx
      have hp : 0 < K x := kernel_positive R hR z x hn (by simpa using hx)
      change |K x * (b x - b w)| ≤ e * K x + e
      rw [abs_mul, abs_of_pos hp]
      by_cases h : dist x w < δ
      · have := hδ hx h
        rw [Real.dist_eq] at this
        nlinarith
      · have hd' : δ/2 ≤ ‖x-z‖ := by
          rw [← dist_eq_norm]
          have := mem_ball.mp hz'.2
          linarith [dist_triangle x z w]
        have hb' : |b x - b w| ≤ C := by simpa [Real.norm_eq_abs] using hC x hx
        refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg he.le hp.le))
        unfold K kernel
        rw [div_mul_eq_mul_div, div_le_iff₀ (by exact pow_pos ((half_pos hd).trans_le hd') _ : 0 < ‖x-z‖^2)]
        exact (mul_le_mul_of_nonneg_left hb' (by nlinarith [norm_nonneg z])).trans
          (hz'.1.le.trans (mul_le_mul_of_nonneg_left (by gcongr) he.le))
    · change circleAverage (fun x => e • K x + e) 0 R ≤ _
      rw [circleAverage_fun_add (f₁ := fun x => e • K x) (((continuousOn_const (c := e)).smul hk).circleIntegrable hR.le) hc,
        circleAverage_fun_smul, circleAverage_const, h1, smul_eq_mul, mul_one]
  rw [Real.dist_eq]
  simp_rw [mul_sub, mul_comm (K _) (b w)] at hle
  change |circleAverage (fun x => K x * b x - b w • K x) 0 R| ≤ _ at hle
  rw [circleAverage_fun_sub (f₁ := fun x => K x * b x) (f₂ := fun x => b w • K x) ((hk.mul hb).circleIntegrable hR.le)
    (((continuousOn_const (c := b w)).smul hk).circleIntegrable hR.le), circleAverage_fun_smul,
    h1, smul_eq_mul, mul_one] at hle
  exact hle.trans_lt (by unfold e; linarith)

private def deficit (u : ℂ → EReal) (a : ℂ) (r M : ℝ) : ℝ≥0∞ :=
  (∫⁻ t in Ico (0 : ℝ) (2 * π), ((M : EReal) - u (circleMap a r t)).toENNReal) /
    ENNReal.ofReal (2 * π)

private lemma deficit_eq {a : ℂ} {r : ℝ} (hr : 0 < r) (M : ℝ)
    {g : ℂ → ℝ} (hg : ContinuousOn g (sphere a r)) (hle : ∀ z ∈ sphere a r, g z ≤ M) :
    (deficit (fun z => g z) a r M : EReal) = ↑(M - circleAverage g a r) := by
  let f := fun z => M - g z
  have hf : ContinuousOn f (sphere a r) := continuousOn_const.sub hg
  have hc : Continuous (fun t => f (circleMap a r t)) :=
    hf.comp_continuous (by fun_prop) (circleMap_mem_sphere a hr.le)
  have hp : 0 < 2 * π := by positivity
  have h0 : ∀ t, 0 ≤ f (circleMap a r t) := fun t => sub_nonneg.mpr
    (hle _ (circleMap_mem_sphere a hr.le t))
  have he : deficit (fun z => g z) a r M = ENNReal.ofReal (circleAverage f a r) := by
    rw [circleAverage_def, smul_eq_mul, ← div_eq_inv_mul, ENNReal.ofReal_div_of_pos hp,
      intervalIntegral.integral_of_le hp.le, ← Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ico_subset_Icc_self)
        (Eventually.of_forall h0)]
    rfl
  rw [he, EReal.coe_ennreal_ofReal, max_eq_left (circleAverage_nonneg_of_nonneg
    (fun x hx => sub_nonneg.mpr (hle x (by rwa [abs_of_pos hr] at hx))))]
  rw [circleAverage_fun_sub (continuousOn_const.circleIntegrable hr.le)
    (hg.circleIntegrable hr.le), circleAverage_const]

lemma extendedCircleMean_le {a : ℂ} {r : ℝ} (hr : 0 < r) {u : ℂ → EReal}
    {g : ℂ → ℝ} (hg : ContinuousOn g (sphere a r)) (hu : ∀ z ∈ sphere a r, u z ≤ g z) :
    extendedCircleMean u a r ≤ (↑(circleAverage g a r) : EReal) := by
  let M := (sSup ((fun t => u (circleMap a r t)) '' Ico (0 : ℝ) (2 * π))).toReal
  let f := fun z => min (g z) M
  have hf : ContinuousOn f (sphere a r) := hg.inf continuousOn_const
  have hd : deficit (fun z => f z) a r M ≤ deficit u a r M := by
    apply ENNReal.div_le_div_right
    apply lintegral_mono
    intro t
    let z := circleMap a r t
    change ((M : EReal) - (f z : EReal)).toENNReal ≤ _
    rcases le_total (g z) M with h|h
    · rw [show f z = g z from min_eq_left h]
      exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (hu z (circleMap_mem_sphere a hr.le t)))
    rw [show f z = M from min_eq_right h, EReal.toENNReal_of_nonpos (EReal.sub_nonpos.mpr le_rfl)]
    exact bot_le
  have he := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hd
  rw [deficit_eq hr M hf (fun _ _ => min_le_right _ _)] at he
  change (M : EReal) - (deficit u a r M : EReal) ≤ _
  refine (EReal.sub_le_sub le_rfl he).trans ?_
  rw [← EReal.coe_sub, sub_sub_cancel, EReal.coe_le_coe_iff]
  exact circleAverage_mono (hf.circleIntegrable hr.le) (hg.circleIntegrable hr.le)
    (fun _ _ => min_le_left _ _)

theorem harmonicComparison : Specs.harmonicComparison := by
  intro D u _ hu hs a R hR hd h hc hh hb w hw
  by_contra! hbad
  let q := fun z : ℂ => ‖z-a‖^2 - R^2
  have he : ∀ᶠ e in 𝓝[>] (0 : ℝ), (↑(h w - e * q w) : EReal) < u w := by
    have ht : Continuous (fun e : ℝ => (↑(h w - e * q w) : EReal)) :=
      continuous_coe_real_ereal.comp (by fun_prop)
    exact (ht.continuousWithinAt).eventually (gt_mem_nhds (by simpa using hbad))
  obtain ⟨e, he, he'⟩ := (he.and self_mem_nhdsWithin).exists
  change 0 < e at he'
  let p := fun z => h z - e * q z
  let v := fun z => u z - (p z : EReal)
  have hp : ContinuousOn p (closedBall a R) := hc.sub (by unfold q; fun_prop)
  have hv : UpperSemicontinuousOn v (closedBall a R) := by
    apply (hu.1.mono hd).add' (continuous_coe_real_ereal.comp_continuousOn hp).neg.upperSemicontinuousOn
    intro z _
    exact EReal.continuousAt_add (Or.inr (by simp)) (Or.inr (by simp))
  obtain ⟨x, hx, hm⟩ := hv.exists_isMaxOn ⟨w,hw⟩ (isCompact_closedBall a R)
  have hxv : 0 < v x := (EReal.sub_pos.mpr he).trans_le (hm hw)
  have hxi : x ∈ ball a R := by
    apply mem_ball.mpr
    apply (mem_closedBall.mp hx).lt_of_ne
    intro heq
    have hpx : p x = h x := by simp [p,q, ← dist_eq_norm,heq]
    exact hxv.not_ge (EReal.sub_nonpos.mpr (hpx.symm ▸ hb x (mem_sphere.mpr heq) : u x ≤ ↑(p x)))
  let m := (v x).toReal
  have hem : (m : EReal) = v x := EReal.coe_toReal
    (EReal.add_ne_top (hu.2 x (hd hx)) (by simp)) (bot_lt_of_lt hxv).ne'
  obtain ⟨r, hs', hr, hr'⟩ := ((hs x (hd hx)).and (Eventually.and self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr (mem_ball.mp hxi)))))).exists
  change 0 < r at hr
  change r < R - dist x a at hr'
  have hsub : closedBall x r ⊆ ball a R := by
    intro z hz
    exact mem_ball.mpr (by linarith [dist_triangle z x a, mem_closedBall.mp hz])
  let L := innerSL ℝ (x-a)
  let g := fun z => h z - e * (r^2 + 2 * L (z-a) - ‖x-a‖^2 - R^2) + m
  have hg : HarmonicOnNhd g (closedBall x |r|) := by
    rw [abs_of_pos hr]
    intro z hz
    have hl := ((show AnalyticAt ℂ (fun y => y - a) z by fun_prop).harmonicAt.comp_CLM L)
    exact ((hh z (hsub hz)).sub (((((harmonicAt_const (r^2)).add
      (hl.const_smul (c := (2 : ℝ)))).sub (harmonicAt_const (‖x-a‖^2))).sub
      (harmonicAt_const (R^2))).const_smul (c := e))).add (harmonicAt_const m)
  have hg' : ContinuousOn g (sphere x r) := by
    rw [abs_of_pos hr] at hg
    exact hg.continuousOn.mono sphere_subset_closedBall
  have hle : ∀ z ∈ sphere x r, u z ≤ ↑(g z) := by
    intro z hz
    have hnorm := norm_sub_sq_real (x-a) (z-a)
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm, dist_comm, mem_sphere.mp hz] at hnorm
    have heq : g z = m + p z := by
      change r^2 = ‖x-a‖^2 - 2 * L (z-a) + ‖z-a‖^2 at hnorm
      unfold g p q
      rw [hnorm]
      ring
    rw [heq, EReal.coe_add, hem]
    exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _))).mp (hm (ball_subset_closedBall (hsub (sphere_subset_closedBall hz))))
  have hux := hs'.trans (extendedCircleMean_le hr hg' hle)
  rw [hg.circleAverage_eq] at hux
  have hx' : u x = ↑(m + p x) := by rw [EReal.coe_add, hem]; exact EReal.sub_add_cancel.symm
  rw [hx', EReal.coe_le_coe_iff] at hux
  have hl : L (x-a) = ‖x-a‖^2 := real_inner_self_eq_norm_sq (x-a)
  unfold g p q at hux
  rw [hl] at hux
  nlinarith [mul_pos he' (sq_pos_of_pos hr)]

private lemma sphere_param {a z : ℂ} {r : ℝ} (hz : z ∈ sphere a r) :
    ∃ t ∈ Ico (0 : ℝ) (2 * π), circleMap a r t = z := by
  let t := (z-a).arg
  have ht : circleMap a r t = z := by
    rw [circleMap, ← mem_sphere.mp hz, dist_eq_norm, Complex.norm_mul_exp_arg_mul_I]
    abel
  rcases le_or_gt 0 t with h|h
  · exact ⟨t, ⟨h, by unfold t; linarith [Complex.arg_le_pi (z-a),pi_pos]⟩,ht⟩
  exact ⟨t + 2 * π, ⟨by unfold t; linarith [Complex.neg_pi_lt_arg (z-a),pi_pos],
    by linarith⟩, (periodic_circleMap a r t).trans ht⟩

private lemma approxCircle {a : ℂ} {r : ℝ} (hr : 0 < r) {u : ℂ → EReal}
    (hu : IsUpperSemicontinuousPotential (sphere a r) u) :
    ∃ g : ℕ → ℂ → ℝ, (∀ j, ContinuousOn (g j) (sphere a r)) ∧
      (∀ j z, z ∈ sphere a r → u z ≤ ↑(g j z)) ∧ Antitone g ∧
      ∀ z ∈ sphere a r, Tendsto (fun j => (g j z : EReal)) atTop (𝓝 (u z)) := by
  classical
  let S := sphere a r
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere a r)
  let : Nonempty S := ⟨⟨_,circleMap_mem_sphere a hr.le 0⟩⟩
  let b : S → WithBot ℝ := fun x => if u x = ⊥ then ⊥ else ↑(u x).toReal
  have hlt (x : S) (y : ℝ) : b x < ↑y ↔ u x < ↑y := by
    unfold b
    split
    · rename_i h
      simp [h]
    · rename_i h
      rw [WithBot.coe_lt_coe, ← EReal.coe_lt_coe_iff, EReal.coe_toReal (hu.2 _ x.2) h]
  have hh : UpperSemicontinuous (fun x : S => u x) :=
    upperSemicontinuousOn_univ_iff.mp (hu.1.comp continuous_subtype_val.continuousOn
      (fun x _ => x.2))
  have hb : UpperSemicontinuous b := by
    intro x y hy
    cases y with
    | bot => exact (not_lt_bot hy).elim
    | coe y =>
      filter_upwards [hh x _ ((hlt x y).mp hy)] with z hz
      exact (hlt z y).mpr hz
  obtain ⟨f,_,_,hc,hf,ha,ht⟩ := continuousMajorants b hb
  let g := fun j (z : ℂ) => if h : z ∈ S then f j ⟨z,h⟩ else 0
  have he (j) (z : S) : g j z = f j z := by simp [g,z.2]
  have hm (j) (z : ℂ) (hz : z ∈ S) : u z ≤ ↑(g j z) := by
    rw [show g j z = _ from he j ⟨z,hz⟩]
    have h := hf j ⟨z,hz⟩
    simp only [b] at h
    split at h
    · rename_i hh'
      exact hh' ▸ bot_le
    · rename_i hh'
      exact (EReal.le_coe_toReal (hu.2 z hz)).trans (EReal.coe_le_coe (WithBot.coe_le_coe.mp h))
  refine ⟨g, fun j => continuousOn_iff_continuous_domRestrict.mpr ?_,hm, ?_, ?_⟩
  · exact (hc j).congr (fun z => (he j z).symm)
  · intro i j hij z
    unfold g
    split
    · exact ha hij _
    exact le_rfl
  intro z hz
  apply tendsto_order.mpr
  refine ⟨fun y hy => Eventually.of_forall (fun j => hy.trans_le (hm j z hz)),?_⟩
  intro y hy
  by_cases h : y = ⊤
  · subst y
    exact Eventually.of_forall (fun j => EReal.coe_lt_top _)
  have hy' := EReal.coe_toReal h (bot_lt_of_lt hy).ne'
  have hby := (hlt ⟨z,hz⟩ y.toReal).mpr (by rwa [hy'])
  filter_upwards [(ht ⟨z,hz⟩).eventually (gt_mem_nhds hby)] with j hj
  rw [show g j z = _ from he j ⟨z,hz⟩, ← hy']
  exact EReal.coe_lt_coe (WithBot.coe_lt_coe.mp hj)

lemma le_extendedCircleMean {a : ℂ} {r : ℝ} (hr : 0 < r) {u : ℂ → EReal}
    (hu : IsUpperSemicontinuousPotential (sphere a r) u) {x : EReal}
    (hx : ∀ f : ℂ → ℝ, ContinuousOn f (sphere a r) →
      (∀ z ∈ sphere a r, u z ≤ ↑(f z)) → x ≤ ↑(circleAverage f a r)) :
    x ≤ extendedCircleMean u a r := by
  obtain ⟨g,hg,hub,ha,ht⟩ := approxCircle hr hu
  let B := sSup ((fun t => u (circleMap a r t)) '' Ico (0 : ℝ) (2 * π))
  let M := B.toReal
  obtain ⟨C,hC⟩ := (isCompact_sphere a r).exists_bound_of_continuousOn (hg 0)
  have hb : B ≤ ↑C := by
    apply sSup_le
    rintro _ ⟨t,_,rfl⟩
    have hs := circleMap_mem_sphere a hr.le t
    exact (hub 0 _ hs).trans (EReal.coe_le_coe ((le_abs_self _).trans (hC _ hs)))
  have hm (z) (hz : z ∈ sphere a r) : u z ≤ ↑M := by
    obtain ⟨t,h,tz⟩ := sphere_param hz
    exact le_trans (le_sSup (s := (fun t => u (circleMap a r t)) '' Ico (0 : ℝ) (2 * π))
      ⟨t,h,congrArg u tz⟩) (EReal.le_coe_toReal (hb.trans_lt (EReal.coe_lt_top _)).ne)
  let f := fun j z => min (g j z) M
  have hf (j) : ContinuousOn (f j) (sphere a r) := (hg j).inf continuousOn_const
  have hle (j) (z) (hz : z ∈ sphere a r) : u z ≤ ↑(f j z) := by
    unfold f
    rcases le_total (g j z) M with h|h
    · rw [min_eq_left h]; exact hub j z hz
    rw [min_eq_right h]; exact hm z hz
  let d := fun j t => ENNReal.ofReal (M - f j (circleMap a r t))
  have hmono : Monotone d := by
    intro i j hij t
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (min_le_min (ha hij _) le_rfl) _)
  have hmeas (j) : Measurable (d j) := by
    have hcont : Continuous (fun t => f j (circleMap a r t)) :=
      (hf j).comp_continuous (by fun_prop) (circleMap_mem_sphere a hr.le)
    exact (continuous_const.sub hcont).measurable.ennreal_ofReal
  have hlim (t : ℝ) : ((M : EReal) - u (circleMap a r t)).toENNReal = ⨆ j, d j t := by
    let z := circleMap a r t
    have hz := circleMap_mem_sphere a hr.le t
    have hft : Tendsto (fun j => (f j z : EReal)) atTop (𝓝 (u z)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ht z hz)
        (fun j => hle j z hz) (fun j => EReal.coe_le_coe (min_le_left _ _))
    have hsub : Tendsto (fun j => (M : EReal) - ↑(f j z)) atTop (𝓝 ((M : EReal) - u z)) :=
      (EReal.continuousAt_add (p := ((M : EReal), -u z)) (Or.inl (EReal.coe_ne_top _))
        (Or.inl (EReal.coe_ne_bot _))).tendsto.comp (tendsto_const_nhds.prodMk_nhds hft.neg)
    exact tendsto_nhds_unique (EReal.continuous_toENNReal.continuousAt.tendsto.comp hsub)
      (tendsto_atTop_iSup (show Monotone (fun j => d j t) from fun _ _ h => hmono h t))
  have he : deficit u a r M = ⨆ j, deficit (fun z => f j z) a r M := by
    unfold deficit
    simp_rw [hlim]
    rw [lintegral_iSup hmeas hmono, ENNReal.iSup_div]
    rfl
  have hc (j) : (↑(deficit (fun z => f j z) a r M) : EReal) ≤ ↑M - x := by
    rw [deficit_eq hr M (hf j) (fun _ _ => min_le_right _ _), EReal.coe_sub]
    exact EReal.sub_le_sub le_rfl (hx _ (hf j) (hle j))
  have h0 := (EReal.coe_ennreal_nonneg _).trans (hc 0)
  have hfin : (deficit u a r M : EReal) ≤ ↑M - x := by
    rw [he, ← EReal.coe_toENNReal h0, EReal.coe_ennreal_le_coe_ennreal_iff]
    apply iSup_le
    intro j
    simpa only [EReal.toENNReal_coe] using EReal.toENNReal_le_toENNReal (hc j)
  change x ≤ (M : EReal) - ↑(deficit u a r M)
  rw [EReal.le_sub_iff_add_le (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _)), add_comm]
  exact EReal.add_le_of_le_sub hfin

lemma harmonicExtension {a : ℂ} {R : ℝ} (hR : 0 < R)
    {f : ℂ → ℝ} (hf : ContinuousOn f (sphere a R)) :
    ∃ h : ℂ → ℝ, ContinuousOn h (closedBall a R) ∧ HarmonicOnNhd h (ball a R) ∧
      EqOn h f (sphere a R) := by
  classical
  let b := fun z => f (z + a)
  have hb : ContinuousOn b (sphere 0 R) := by
    apply hf.comp (by fun_prop : ContinuousOn (fun z => z + a) (sphere 0 R))
    intro z hz
    simpa [mem_sphere, dist_eq_norm] using hz
  let T := fun z : ℂ => z - a
  have hT : MapsTo T (ball a R) (ball 0 R) := by
    intro z hz
    simpa [T,mem_ball,dist_eq_norm] using hz
  let p := poissonIntegral R b ∘ T
  have hp : HarmonicOnNhd p (ball a R) := by
    apply (D12Complex.HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ isOpen_ball).mp
    exact D12Complex.HarmonicFoundation.harmonicOn_comp_holomorphic _ _ (poissonIntegral R b) T
      (poissonIntegral_harmonic R b hR hb) ⟨isOpen_ball,fun z _ => by unfold T; fun_prop⟩ hT
  let h := fun z => if z ∈ ball a R then p z else f z
  have hi : EqOn p h (ball a R) := fun z hz => (ite_eq_left hz).symm
  have hs : EqOn h f (sphere a R) := fun z hz => ite_eq_right (sphere_disjoint_ball.le_bot ⟨hz,·⟩)
  have hh : HarmonicOnNhd h (ball a R) := by
    intro z hz
    exact (harmonicAt_congr_nhds (hi.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))).mp (hp z hz)
  refine ⟨h,?_,hh,hs⟩
  intro z hz
  rw [← ball_union_sphere] at hz
  rcases hz with hz|hz
  · exact ((hh z hz).1.continuousAt).continuousWithinAt
  have hw : T z ∈ sphere (0 : ℂ) R := by simpa [T,mem_sphere,dist_eq_norm] using hz
  have ht : Tendsto T (𝓝[ball a R] z) (𝓝[ball 0 R] (T z)) :=
    (show Continuous T by unfold T; fun_prop).continuousWithinAt.tendsto_nhdsWithin hT
  have hlim : Tendsto (poissonIntegral R b) (𝓝[ball 0 R] (T z)) (𝓝 (b (T z))) :=
    poissonBoundary hR b hb _ hw
  rw [ContinuousWithinAt, ← ball_union_sphere, nhdsWithin_union, tendsto_sup]
  refine ⟨?_, (hf.congr hs) z hz⟩
  have heq : b (T z) = h z := by simp [hs hz,b,T]
  rw [heq] at hlim
  exact (hlim.comp ht).congr' (hi.eventuallyEq_of_mem self_mem_nhdsWithin)

private lemma compareAverage {D : Set ℂ} {u : ℂ → EReal} (ho : IsOpen D)
    (hu : IsUpperSemicontinuousPotential D u) (hs : SmallCircleSubmean D u)
    {a : ℂ} {R : ℝ} (hR : 0 < R) (hd : closedBall a R ⊆ D)
    {x : EReal} (hx : ∀ h : ℂ → ℝ, ContinuousOn h (closedBall a R) →
      HarmonicOnNhd h (ball a R) → (∀ z ∈ closedBall a R, u z ≤ ↑(h z)) → x ≤ ↑(h a)) :
    x ≤ extendedCircleMean u a R := by
  have hsd := sphere_subset_closedBall.trans hd
  apply le_extendedCircleMean hR ⟨hu.1.mono hsd, fun z hz => hu.2 z (hsd hz)⟩
  intro f hf huf
  obtain ⟨h,hc,hh,he⟩ := harmonicExtension hR hf
  have hm : HarmonicContOnCl h (ball a |R|) := by
    rw [abs_of_pos hR]
    exact ⟨hh, by rwa [closure_ball a hR.ne']⟩
  have hav : circleAverage f a R = h a :=
    (circleAverage_congr_sphere (by rw [abs_of_pos hR]; exact he.symm)).trans hm.circleAverage_eq
  rw [hav]
  exact hx h hc hh (harmonicComparison ho hu hs hR hd h hc hh
    (fun z hz => by rw [he hz]; exact huf z hz))

theorem subharmonic_of_small : Specs.subharmonic_of_small := by
  intro D u ho hu hs
  exact ⟨ho,hu,fun a _ r hr hd => compareAverage ho hu hs hr hd
    (fun _ _ _ h => h a (mem_closedBall_self hr.le))⟩

theorem circleMean_mono : Specs.circleMean_mono := by
  intro D u hu a r R hr hle hd
  rcases hle.eq_or_lt with h|h
  · exact h ▸ le_rfl
  have hs : SmallCircleSubmean D u := by
    intro z hz
    obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp hu.1 z hz
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with s hs hs'
    exact hu.2.2 z hz s hs ((closedBall_subset_ball hs').trans hsub)
  apply compareAverage hu.1 hu.2.1 hs (hr.trans h) hd
  intro g hc hg hub
  have hm : HarmonicOnNhd g (closedBall a |r|) := by
    rw [abs_of_pos hr]
    exact fun z hz => hg z (closedBall_subset_ball h hz)
  have hsub : sphere a r ⊆ closedBall a R :=
    sphere_subset_closedBall.trans (closedBall_subset_closedBall h.le)
  exact (extendedCircleMean_le hr (hc.mono hsub) (fun z hz => hub z (hsub hz))).trans_eq
    (congrArg Real.toEReal hm.circleAverage_eq)

end FourVolumes.AN05
