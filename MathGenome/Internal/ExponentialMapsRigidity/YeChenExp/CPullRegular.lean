import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPullRegular
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.ContinuousMapDense

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology ENNReal

namespace YeChenExp

open private component_nonconstant from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws

private theorem pullback_sub (f a b : ℂ → ℂ) (x : ℂ) :
    pullback f a x - pullback f b x = pullback f (a - b) x := by
  change a (f x) * _ - b (f x) * _ = (a (f x) - b (f x)) * _
  rw [sub_mul]

/-- Change-of-variables estimate on one compact source piece. The lower
derivative bound guarantees both integrability and a bound in the target norm. -/
private theorem pullback_chart_bound {U S T : Set ℂ} {f a : ℂ → ℂ} {d : ℝ}
    (hf : UnivalentOn U f) (hS : MeasurableSet S) (hSU : S ⊆ U)
    (hT : MeasurableSet T) (hm : MapsTo f U T)
    (hd : 0 < d) (hl : ∀ z ∈ U, d ≤ ‖deriv f z‖)
    (ha : IntegrableOn a T planeArea) :
    IntegrableOn (pullback f a) S planeArea ∧
    (∫ z in S, ‖pullback f a z‖ ∂planeArea) ≤
      (d ^ 2)⁻¹ * ∫ y in T, ‖a y‖ ∂planeArea := by
  have hn : ∀ z ∈ U, deriv f z ≠ 0 := fun z hz =>
    norm_pos_iff.mp (hd.trans_le (hl z hz))
  have hmeas := aemeasurable_pullback U T f a hf.1
    (component_nonconstant hf.1.1 hn) hT.nullMeasurableSet hm ha.aemeasurable
  have hb : ENNReal.ofReal (d ^ 2) * (∫⁻ z in S, ‖pullback f a z‖ₑ ∂planeArea) ≤
      ∫⁻ y in T, ‖a y‖ₑ ∂planeArea := by
    rw [← lintegral_const_mul'' _ (hmeas.mono_measure (Measure.restrict_mono hSU le_rfl)).enorm]
    calc
      _ ≤ ∫⁻ z in S, ENNReal.ofReal (‖deriv f z‖ ^ 2) * ‖a (f z)‖ₑ ∂planeArea := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hS] with z hz
        have he : ‖pullback f a z‖ = ‖a (f z)‖ := norm_pullback f a z (hn z (hSU hz))
        simp only [← ofReal_norm, he]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr; exact hl z (hSU hz))) le_rfl
      _ = ∫⁻ y in f '' S, ‖a y‖ₑ ∂planeArea :=
        (conformal_change U S f hf.1 hSU hS.nullMeasurableSet (hf.2.mono hSU) (fun y => ‖a y‖ₑ)).symm
      _ ≤ _ := lintegral_mono_set (image_subset_iff.mpr (hm.mono_left hSU))
  have hc : ENNReal.ofReal (d ^ 2) ≠ 0 := by positivity
  have hc' : ENNReal.ofReal (d ^ 2) ≠ ∞ := ENNReal.ofReal_ne_top
  have hab : (∫⁻ z in S, ‖pullback f a z‖ₑ ∂planeArea) ≤
      (ENNReal.ofReal (d ^ 2))⁻¹ * ∫⁻ y in T, ‖a y‖ₑ ∂planeArea := by
    calc
      _ = (ENNReal.ofReal (d ^ 2))⁻¹ *
          (ENNReal.ofReal (d ^ 2) * ∫⁻ z in S, ‖pullback f a z‖ₑ ∂planeArea) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hc hc', one_mul]
      _ ≤ _ := by gcongr
  have hfin : (ENNReal.ofReal (d ^ 2))⁻¹ * (∫⁻ y in T, ‖a y‖ₑ ∂planeArea) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hc)
      (hasFiniteIntegral_iff_enorm.mp ha.2).ne
  have hi : IntegrableOn (pullback f a) S planeArea :=
    ⟨(hmeas.mono_measure (Measure.restrict_mono hSU le_rfl)).aestronglyMeasurable,
      hasFiniteIntegral_iff_enorm.mpr (hab.trans_lt hfin.lt_top)⟩
  refine ⟨hi, ?_⟩
  have hreal := ENNReal.toReal_mono hfin hab
  rw [← ofReal_integral_norm_eq_lintegral_enorm hi,
    ← ofReal_integral_norm_eq_lintegral_enorm ha, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sq_nonneg d),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)] at hreal
  exact hreal

private def l1Dist (S : Set ℂ) (a b : ℂ → ℂ) : ℝ :=
  ∫ z in S, ‖a z - b z‖ ∂planeArea

private theorem l1Dist_nonneg (S : Set ℂ) (a b : ℂ → ℂ) : 0 ≤ l1Dist S a b :=
  integral_nonneg fun _ => norm_nonneg _

private theorem l1Dist_triangle {S : Set ℂ} {a b c : ℂ → ℂ}
    (ha : IntegrableOn a S planeArea) (hb : IntegrableOn b S planeArea)
    (hc : IntegrableOn c S planeArea) :
    l1Dist S a c ≤ l1Dist S a b + l1Dist S b c := by
  unfold l1Dist
  calc
    _ ≤ ∫ z in S, (‖a z - b z‖ + ‖b z - c z‖) ∂planeArea :=
      integral_mono (ha.sub hc).norm ((ha.sub hb).norm.add (hb.sub hc).norm)
        (fun z => by simpa only [dist_eq_norm, Pi.sub_apply] using dist_triangle (a z) (b z) (c z))
    _ = _ := integral_add (ha.sub hb).norm (hb.sub hc).norm

private theorem l1Dist_le_of_uniform {S : Set ℂ} {a b : ℂ → ℂ} {δ : ℝ}
    (hS : IsCompact S) (ha : IntegrableOn a S planeArea) (hb : IntegrableOn b S planeArea)
    (hδ : ∀ z ∈ S, ‖a z - b z‖ ≤ δ) :
    l1Dist S a b ≤ (planeArea S).toReal * δ := by
  have : IsFiniteMeasure (planeArea.restrict S) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hS.measure_lt_top (μ := planeArea)⟩
  unfold l1Dist
  calc
    _ ≤ ∫ _ in S, δ ∂planeArea := integral_mono_ae (ha.sub hb).norm (integrable_const δ)
      ((ae_restrict_mem hS.measurableSet).mono hδ)
    _ = _ := by rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul]

/-- Convergence on one compact piece contained in a common injectivity chart. -/
private theorem pullback_chart_convergence {ι : Type} {l : Filter ι}
    {U S T P : Set ℂ} {G ν : ι → ℂ → ℂ} {g μ : ℂ → ℂ} {d : ℝ}
    (hS : IsCompact S) (hSU : S ⊆ U) (hT : IsCompact T) (hP : IsCompact P)
    (hP0 : (0 : ℂ) ∉ P) (hd : 0 < d)
    (hg : UnivalentOn U g) (hm : MapsTo g U T) (hgp : MapsTo (deriv g) U P)
    (hl : ∀ z ∈ U, d ≤ ‖deriv g z‖)
    (hG : ∀ᶠ i in l, UnivalentOn U (G i) ∧ MapsTo (G i) U T ∧
      MapsTo (deriv (G i)) U P ∧ ∀ z ∈ U, d ≤ ‖deriv (G i) z‖)
    (hu : TendstoUniformlyOn G g l S)
    (hdu : TendstoUniformlyOn (fun i => deriv (G i)) (deriv g) l S)
    (hμ : IntegrableOn μ T planeArea) (hν : ∀ᶠ i in l, IntegrableOn (ν i) T planeArea)
    (hνμ : Tendsto (fun i => l1Dist T (ν i) μ) l (𝓝 0)) :
    IntegrableOn (pullback g μ) S planeArea ∧
      (∀ᶠ i in l, IntegrableOn (pullback (G i) (ν i)) S planeArea) ∧
      Tendsto (fun i => l1Dist S (pullback (G i) (ν i)) (pullback g μ)) l (𝓝 0) := by
  have bound {f a b : ℂ → ℂ} (hf : UnivalentOn U f) (hfT : MapsTo f U T)
      (hfd : ∀ z ∈ U, d ≤ ‖deriv f z‖)
      (ha : IntegrableOn a T planeArea) (hb : IntegrableOn b T planeArea) :
      l1Dist S (pullback f a) (pullback f b) ≤ (d ^ 2)⁻¹ * l1Dist T a b := by
    simpa only [l1Dist, pullback_sub, Pi.sub_apply] using
      (pullback_chart_bound hf hS.measurableSet hSU hT.measurableSet hfT hd hfd (ha.sub hb)).2
  have hgμ := (pullback_chart_bound hg hS.measurableSet hSU hT.measurableSet hm hd hl hμ).1
  refine ⟨hgμ, ?_, ?_⟩
  · filter_upwards [hG, hν] with i hi hνi
    exact (pullback_chart_bound hi.1 hS.measurableSet hSU hT.measurableSet hi.2.1 hd hi.2.2.2 hνi).1
  · rw [Metric.tendsto_nhds]
    intro ε hε
    let C : ℝ := (d ^ 2)⁻¹
    have hC : 0 < C := by dsimp [C]; positivity
    let η : ℝ := ε / (5 * C)
    have hη : 0 < η := by dsimp [η]; positivity
    have hCη : C * η = ε / 5 := by dsimp [η]; field_simp
    obtain ⟨a, ha, hai⟩ := hμ.exists_boundedContinuous_integral_sub_le hη
    have ha' : l1Dist T μ a ≤ η := ha
    have hasymm : l1Dist T a μ = l1Dist T μ a := by
      unfold l1Dist
      simp only [norm_sub_rev]
    let φ : ℂ × ℂ → ℂ := fun p => a p.1 * (starRingEnd ℂ p.2 / p.2)
    have hφ : ContinuousOn φ (T ×ˢ P) := by
      have hfst := a.continuous.comp (continuous_fst : Continuous (Prod.fst : ℂ × ℂ → ℂ))
      have hsnd := Complex.continuous_conj.comp (continuous_snd : Continuous (Prod.snd : ℂ × ℂ → ℂ))
      exact hfst.continuousOn.mul (hsnd.continuousOn.div continuous_snd.continuousOn
        (fun p hp hz => hP0 (hz ▸ hp.2)))
    have huProd : TendstoUniformlyOn (fun i z => (G i z, deriv (G i) z))
        (fun z => (g z, deriv g z)) l S := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro e he
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu e he,
        Metric.tendstoUniformlyOn_iff.mp hdu e he] with i hi hdi z hz
      exact max_lt (hi z hz) (hdi z hz)
    have hUa : TendstoUniformlyOn (fun i => pullback (G i) a) (pullback g a) l S :=
      UniformContinuousOn.comp_tendstoUniformlyOn_eventually (s := T ×ˢ P) (g := φ)
        (F := fun i z => (G i z, deriv (G i) z)) (f := fun z => (g z, deriv g z))
        (hG.mono fun i hi z hz => ⟨hi.2.1 (hSU hz), hi.2.2.1 (hSU hz)⟩)
        (fun z hz => ⟨hm (hSU hz), hgp (hSU hz)⟩)
        ((hT.prod hP).uniformContinuousOn_of_continuous hφ) huProd
    let δ : ℝ := (ε / 5) / ((planeArea S).toReal + 1)
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδS : (planeArea S).toReal * δ ≤ ε / 5 := by
      dsimp [δ]
      have hm0 : 0 ≤ (planeArea S).toReal := ENNReal.toReal_nonneg
      rw [← mul_div_assoc]
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have hsmall := (Metric.tendsto_nhds.mp hνμ) η hη
    have hUn := Metric.tendstoUniformlyOn_iff.mp hUa δ hδ
    have hga := (pullback_chart_bound hg hS.measurableSet hSU hT.measurableSet hm hd hl hai).1
    filter_upwards [hG, hν, hsmall, hUn] with i hi hνi hes hUi
    have hGi (b : ℂ → ℂ) (hb : IntegrableOn b T planeArea) :=
      (pullback_chart_bound hi.1 hS.measurableSet hSU hT.measurableSet hi.2.1 hd hi.2.2.2 hb).1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (l1Dist_nonneg ..)]
    have h1 := l1Dist_triangle (hGi _ hνi) (hGi _ hμ) hgμ
    have h2 := l1Dist_triangle (hGi _ hμ) (hGi _ hai) hgμ
    have h3 := l1Dist_triangle (hGi _ hai) hga hgμ
    have e1 := bound hi.1 hi.2.1 hi.2.2.2 hνi hμ
    have e2 := bound hi.1 hi.2.1 hi.2.2.2 hμ hai
    have e3 := l1Dist_le_of_uniform hS (hGi _ hai) hga
      (fun z hz => by simpa only [dist_eq_norm, norm_sub_rev] using (hUi z hz).le)
    have e4 := bound hg hm hl hai hμ
    rw [hasymm] at e4
    have hs : l1Dist T (ν i) μ ≤ η := by
      exact (le_abs_self _).trans (by simpa [Real.dist_eq] using hes.le)
    have top (x : ℝ) (hx : x ≤ η) : C * x ≤ ε / 5 :=
      (mul_le_mul_of_nonneg_left hx hC.le).trans_eq hCη
    linarith [e1.trans (top _ hs), e2.trans (top _ ha'), e3.trans hδS, e4.trans (top _ ha')]

private theorem exists_pullback_disk {ι : Type} {l : Filter ι} [l.NeBot]
    {O W : ι → Set ℂ} {D V : Set ℂ} {G ν : ι → ℂ → ℂ} {g μ : ℂ → ℂ}
    (hG : HolomorphicConvergesOn l O D G g)
    (hV : IsOpen V) (hm : MapsTo g D V)
    (hν : LocallyL1ConvergesOn l W V ν μ)
    (x : ℂ) (hx : x ∈ D) (hdx : deriv g x ≠ 0) :
    ∃ r > 0, let S := closedBall x r
      IntegrableOn (pullback g μ) S planeArea ∧
        (∀ᶠ i in l, IntegrableOn (pullback (G i) (ν i)) S planeArea) ∧
        Tendsto (fun i => l1Dist S (pullback (G i) (ν i)) (pullback g μ)) l (𝓝 0) := by
  obtain ⟨t, ht, htV⟩ := nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds (hm hx))
  let d := ‖deriv g x‖ / 4
  have hd : 0 < d := div_pos (norm_pos_iff.mpr hdx) (by norm_num)
  let T := closedBall (g x) t
  let P := closedBall (deriv g x) (2 * d)
  have hlow : ∀ w ∈ P, d ≤ ‖w‖ := by
    intro w hw
    have hw' : ‖w - deriv g x‖ ≤ 2 * d := by simpa [P, dist_eq_norm] using hw
    have htri := norm_sub_norm_le (deriv g x) w
    rw [norm_sub_rev] at htri
    dsimp [d] at *
    linarith
  have hgdiff : DifferentiableOn ℂ g D := fun z hz => (hG.1.2 z hz).differentiableWithinAt
  have hdcont := ((hgdiff.deriv hG.1.1).continuousOn x hx).continuousAt (hG.1.1.mem_nhds hx)
  have h1 : g ⁻¹' ball (g x) (t / 2) ∈ 𝓝 x :=
    (hG.1.2 x hx).continuousAt (ball_mem_nhds _ (half_pos ht))
  have h2 : deriv g ⁻¹' ball (deriv g x) d ∈ 𝓝 x :=
    hdcont (ball_mem_nhds _ hd)
  obtain ⟨R, hR, hRN⟩ := nhds_basis_ball.mem_iff.mp (inter_mem h1 h2)
  obtain ⟨r, s, hr, _, hsub, _, _, hgu, _, _, _, hEventually, _, _⟩ :=
    regularInverseGermConvergence l O D G g x (ball x R) hG hx hdx isOpen_ball (mem_ball_self hR)
  let U := ball x r
  have hK := hG.2.2 (isCompact_closedBall x r) (hsub.trans inter_subset_left)
  have hder : TendstoUniformlyOn (fun i => deriv (G i)) (deriv g) l (closedBall x r) := by
    simpa only [iteratedDeriv_one] using
      (iteratedDeriv_compactConvergesOn l O D G g hG 1
        (isCompact_closedBall x r) (hsub.trans inter_subset_left)).2
  have hnear {z : ℂ} (hz : z ∈ U) := hRN (hsub (ball_subset_closedBall hz)).2
  have hgT : MapsTo g U T := fun z hz =>
    mem_closedBall.mpr ((mem_ball.mp (hnear hz).1).le.trans (by linarith))
  have hgP : MapsTo (deriv g) U P := fun z hz =>
    mem_closedBall.mpr ((mem_ball.mp (hnear hz).2).le.trans (by linarith))
  have hcond : ∀ᶠ i in l, UnivalentOn U (G i) ∧ MapsTo (G i) U T ∧
      MapsTo (deriv (G i)) U P ∧ ∀ z ∈ U, d ≤ ‖deriv (G i) z‖ := by
    filter_upwards [hEventually, Metric.tendstoUniformlyOn_iff.mp hK.2 (t / 2) (half_pos ht),
      Metric.tendstoUniformlyOn_iff.mp hder d hd] with i hi hfi hdi
    have hiT : MapsTo (G i) U T := by
      intro z hz
      have ha := hfi z (ball_subset_closedBall hz)
      have hb := mem_ball.mp (hnear hz).1
      have hc := dist_triangle (G i z) (g z) (g x)
      rw [dist_comm] at ha
      exact mem_closedBall.mpr (by linarith)
    have hiP : MapsTo (deriv (G i)) U P := by
      intro z hz
      have ha := hdi z (ball_subset_closedBall hz)
      have hb := mem_ball.mp (hnear hz).2
      have hc := dist_triangle (deriv (G i) z) (deriv g z) (deriv g x)
      rw [dist_comm] at ha
      exact mem_closedBall.mpr (by linarith)
    exact ⟨hi.2.1, hiT, hiP, fun z hz => hlow _ (hiP hz)⟩
  have hS : closedBall x (r / 2) ⊆ U := fun z hz =>
    mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (half_lt_self hr))
  have hSS := hS.trans ball_subset_closedBall
  have hT := isCompact_closedBall (g x) t
  obtain ⟨hμ, hνi, hc⟩ := hν hT htV
  exact ⟨r / 2, half_pos hr, pullback_chart_convergence (isCompact_closedBall _ _) hS hT
    (isCompact_closedBall _ _) (fun h => hd.not_ge (by simpa only [norm_zero] using hlow 0 h)) hd hgu hgT hgP
    (fun z hz => hlow _ (hgP hz)) hcond (hK.2.mono hSS) (hder.mono hSS)
    hμ (hνi.mono fun _ hi => hi.2) hc⟩

open scoped BigOperators in
private theorem l1Dist_le_sum {α : Type} {K : Set ℂ} {S : α → Set ℂ} (t : Finset α)
    {a b : ℂ → ℂ} (hcover : K ⊆ ⋃ j ∈ t, S j)
    (ha : ∀ j ∈ t, IntegrableOn a (S j) planeArea)
    (hb : ∀ j ∈ t, IntegrableOn b (S j) planeArea) :
    l1Dist K a b ≤ ∑ j ∈ t, l1Dist (S j) a b := by
  classical
  have hI : IntegrableOn (a - b) K planeArea :=
    (integrableOn_finset_iUnion.mpr fun j hj => (ha j hj).sub (hb j hj)).mono_set hcover
  let w : ℂ → ℝ≥0∞ := fun z => ‖a z - b z‖ₑ
  have hsum (u : Finset α) : (∫⁻ z in ⋃ j ∈ u, S j, w z ∂planeArea) ≤
      ∑ j ∈ u, ∫⁻ z in S j, w z ∂planeArea := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert j u hj ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hj]
      exact (lintegral_union_le _ _ _).trans (add_le_add_right ih _)
  have hle := (lintegral_mono_set (f := w) (μ := planeArea) hcover).trans (hsum t)
  have hn (s : Set ℂ) : 0 ≤ l1Dist s a b := integral_nonneg fun _ => norm_nonneg _
  have he (s : Set ℂ) (hs : IntegrableOn (a - b) s planeArea) :
      (∫⁻ z in s, w z ∂planeArea) = ENNReal.ofReal (l1Dist s a b) :=
    (ofReal_integral_norm_eq_lintegral_enorm hs).symm
  apply (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun j _ => hn (S j))).mp
  rw [← he K hI, ENNReal.ofReal_sum_of_nonneg (fun j _ => hn (S j))]
  refine hle.trans_eq (Finset.sum_congr rfl fun j hj => ?_)
  exact he (S j) ((ha j hj).sub (hb j hj))

open scoped BigOperators in
theorem pullback_locallyL1_on_regular : Specs.YeChenExp.CPullRegular.pullback_locallyL1_on_regular_type := by
  classical
  intro ι l _ O W D V G g ν μ hG hV hm hν K hK hKD
  have H (x : K) := exists_pullback_disk hG hV hm hν x (hKD x.2).1 (hKD x.2).2
  choose r hr hc using H
  let S : K → Set ℂ := fun x => closedBall (x : ℂ) (r x)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K => ball (x : ℂ) (r x))
    (fun _ => isOpen_ball) (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr ⟨z, hz⟩)⟩)
  have hcover : K ⊆ ⋃ j ∈ t, S j := ht.trans (iUnion_mono fun _ =>
    iUnion_mono fun _ => ball_subset_closedBall)
  have hμK := (integrableOn_finset_iUnion.mpr fun j (_ : j ∈ t) => (hc j).1).mono_set hcover
  have hev : ∀ᶠ i in l, ∀ j ∈ t, IntegrableOn (pullback (G i) (ν i)) (S j) planeArea :=
    (eventually_all_finset t).2 fun j _ => (hc j).2.1
  refine ⟨hμK, ?_, ?_⟩
  · filter_upwards [(hG.2.2 hK (fun z hz => (hKD hz).1)).1, hev] with i hi hIi
    exact ⟨hi, (integrableOn_finset_iUnion.mpr hIi).mono_set hcover⟩
  · have hsum : Tendsto (fun i => ∑ j ∈ t, l1Dist (S j) (pullback (G i) (ν i)) (pullback g μ))
        l (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using
        (tendsto_finsetSum t fun j _ => (hc j).2.2)
    exact squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _)
      (hev.mono fun _ hi => l1Dist_le_sum t hcover hi fun j _ => (hc j).1) hsum

end YeChenExp
