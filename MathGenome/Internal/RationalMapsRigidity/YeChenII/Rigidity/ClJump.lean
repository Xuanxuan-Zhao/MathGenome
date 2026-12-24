import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClJump
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Annulus
import Mathlib.Analysis.Calculus.ParametricCircleIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.OpenMapping

noncomputable section

open Set Filter Metric MeasureTheory
open scoped Topology BigOperators ENNReal

namespace YeChenII

abbrev cauchyContour : ClJumpSpec.cauchyContour_type := ClJumpSpec.cauchyContour
abbrev cauchyContourSum : ClJumpSpec.cauchyContourSum_type := @ClJumpSpec.cauchyContourSum
abbrev jumpChart : ClJumpSpec.jumpChart_type := @ClJumpSpec.jumpChart
abbrev jumpCoefficient : ClJumpSpec.jumpCoefficient_type := @ClJumpSpec.jumpCoefficient
abbrev HasCauchyJump : ClJumpSpec.HasCauchyJump_type := @ClJumpSpec.HasCauchyJump

namespace CauchyJump

open ClRotationSpec (roundAnnulus)

private theorem closedCollar_mem {r R a b : ℝ} (ha : r < a) (hb : b < R) :
    closedBall (0 : ℂ) b \ ball 0 a ⊆ roundAnnulus r R := by
  intro z hz
  simp only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt] at hz
  exact ⟨ha.trans_le hz.2, hz.1.trans_lt hb⟩

private theorem circle_mem {r R s : ℝ} (ha : r < s) (hb : s < R) :
    sphere (0 : ℂ) s ⊆ roundAnnulus r R := by
  intro z hz
  have he := mem_sphere.mp hz
  rw [dist_zero_right] at he
  exact ⟨he ▸ ha, he ▸ hb⟩

private theorem equal_integrals {g : ℂ → ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 b \ ball 0 a)) :
    circleIntegral g 0 b = circleIntegral g 0 a := by
  refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    ha hab countable_empty hg.continuousOn ?_
  intro w hw
  exact (hg w ⟨ball_subset_closedBall hw.1.1, fun h => hw.1.2 (ball_subset_closedBall h)⟩).differentiableAt

private theorem analytic_dslope {A : Set ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f A)
    {a : ℂ} : AnalyticOnNhd ℂ (dslope f a) A := by
  intro z hz
  rcases eq_or_ne z a with rfl | hne
  · obtain ⟨p, hp⟩ := hf z hz
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · refine (((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hne)).mul
      ((hf z hz).sub (analyticAt_const (v := f a)))).congr ?_
    filter_upwards [(isOpen_ne (x := a)).mem_nhds hne] with w hw
    rw [dslope_of_ne _ hw, slope_def_module, smul_eq_mul]
    rfl

private theorem contour_diff {F g : ℂ → ℂ} {s : ℝ} (hs : 0 ≤ s)
    (hF : ContinuousOn F (sphere (0 : ℂ) s)) (hg : ContinuousOn g (sphere (0 : ℂ) s)) :
    AnalyticOnNhd ℂ (fun z => circleIntegral (fun w => g w / (F w - z)) 0 s)
      (F '' sphere 0 s)ᶜ := by
  let K := F '' sphere (0 : ℂ) s
  have hK : IsCompact K := (isCompact_sphere 0 s).image_of_continuousOn hF
  apply DifferentiableOn.analyticOnNhd _ hK.isClosed.isOpen_compl
  intro z hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl z hz
  have hn : ∀ w ∈ sphere (0 : ℂ) s, ∀ x ∈ ball z (ε / 2), ε / 2 ≤ ‖F w - x‖ := by
    intro w hw x hx
    have h₁ : ε ≤ dist (F w) z := le_of_not_gt (fun h => hball h ⟨w, hw, rfl⟩)
    have h₂ : dist x z < ε / 2 := hx
    have h₃ := dist_triangle (F w) x z
    simp only [dist_eq_norm] at h₁ h₂ h₃
    linarith
  have he : 0 < ε / 2 := by positivity
  have hne : ∀ w ∈ sphere (0 : ℂ) s, ∀ x ∈ ball z (ε / 2), F w - x ≠ 0 :=
    fun w hw x hx => norm_pos_iff.mp (he.trans_le (hn w hw x hx))
  have hc (x : ℂ) (hx : x ∈ ball z (ε / 2)) :
      ContinuousOn (fun w => g w / (F w - x)) (sphere (0 : ℂ) s) :=
    hg.div (hF.sub continuousOn_const) (fun w hw => hne w hw x hx)
  let D : ℂ → ℂ → ℂ := fun x w => g w / (F w - x)^2
  have hc' : ContinuousOn (D z) (sphere (0 : ℂ) s) :=
    hg.div ((hF.sub continuousOn_const).pow 2)
      (fun w hw => pow_ne_zero _ (hne w hw z (mem_ball_self he)))
  have hd : HasDerivAt (fun x => circleIntegral (fun w => g w / (F w - x)) 0 s)
      (circleIntegral (D z) 0 s) z := by
    refine (hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
      (F := fun x w => g w / (F w - x)) (F' := D)
      (bound := fun w => ‖g w‖ / (ε / 2)^2) (c := 0) (R := s)
      (ball_mem_nhds z he) ?_ (ContinuousOn.circleIntegrable hs (hc z (mem_ball_self he))) ?_ ?_ ?_ ?_).2
    · filter_upwards [ball_mem_nhds z he] with x hx
      simpa only [uIoc_of_le Real.two_pi_pos.le] using
        (ContinuousOn.circleIntegrable hs (hc x hx)).aestronglyMeasurable
    · simpa only [uIoc_of_le Real.two_pi_pos.le] using
        (ContinuousOn.circleIntegrable hs hc').aestronglyMeasurable
    · intro w hw x hx
      rw [abs_of_nonneg hs] at hw
      dsimp [D]
      rw [norm_div, norm_pow]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
        (pow_le_pow_left₀ he.le (hn w hw x hx) 2)
    · exact ContinuousOn.circleIntegrable hs (hg.norm.div_const _)
    · intro w hw x hx
      rw [abs_of_nonneg hs] at hw
      have hh := (hasDerivAt_const x (g w)).div
        ((hasDerivAt_id x).const_sub (F w)) (hne w hw x hx)
      exact hh.congr_deriv (by simp [D])
  exact hd.differentiableAt.differentiableWithinAt


private theorem contour_move {F Q : ℂ → ℂ} {a b : ℝ} {z : ℂ}
    (ha : 0 < a) (hab : a ≤ b)
    (hF : AnalyticOnNhd ℂ F (closedBall 0 b \ ball 0 a))
    (hQ : AnalyticOnNhd ℂ Q (F '' (closedBall 0 b \ ball 0 a)))
    (hz : z ∉ F '' (closedBall 0 b \ ball 0 a)) :
    cauchyContour F Q b z = cauchyContour F Q a z := by
  apply equal_integrals ha hab
  intro w hw
  exact (((hQ (F w) ⟨w, hw, rfl⟩).comp (hF w hw)).mul (hF w hw).deriv).div
    ((hF w hw).sub analyticAt_const) (sub_ne_zero.mpr (fun he => hz ⟨w, hw, he⟩))

private theorem contour_cross {F Q : ℂ → ℂ} {r R a b : ℝ} {u : ℂ}
    (ha : 0 < a) (hra : r < a) (hbR : b < R) (hua : a < ‖u‖) (hub : ‖u‖ < b)
    (hF : AnalyticOnNhd ℂ F (roundAnnulus r R))
    (hI : InjOn F (roundAnnulus r R))
    (hD : deriv F u ≠ 0)
    (hQ : AnalyticOnNhd ℂ Q (F '' roundAnnulus r R)) :
    cauchyContour F Q b (F u) - cauchyContour F Q a (F u) =
      (2 * (Real.pi : ℂ) * Complex.I) * Q (F u) := by
  let A := roundAnnulus r R
  have hu : u ∈ A := ⟨hra.trans hua, hub.trans hbR⟩
  -- Remove the simple pole in the parameter plane using analytic divided differences.
  let G : ℂ → ℂ := fun w => (Q (F w) * deriv F w) / dslope F u w
  have hden (w : ℂ) (hw : w ∈ A) : dslope F u w ≠ 0 := by
    rcases eq_or_ne w u with rfl | hne
    · rwa [dslope_same]
    · rw [dslope_of_ne _ hne, slope_def_module, smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hne))
        (sub_ne_zero.mpr fun h => hne (hI hw hu h))
  have hG : AnalyticOnNhd ℂ G A := fun w hw =>
    (((hQ (F w) ⟨w, hw, rfl⟩).comp (hF w hw)).mul (hF w hw).deriv).div
      (analytic_dslope hF w hw) (hden w hw)
  have hGu : G u = Q (F u) := by simp [G, dslope_same, hD]
  let E := dslope G u
  have hE : AnalyticOnNhd ℂ E A := analytic_dslope hG
  have heq (w : ℂ) (hw : w ∈ A) (hne : w ≠ u) :
      Q (F w) * deriv F w / (F w - F u) = E w + Q (F u) * (w - u)⁻¹ := by
    have hfne := sub_ne_zero.mpr (fun h => hne (hI hw hu h))
    dsimp only [E]
    rw [dslope_of_ne _ hne, slope_def_module, smul_eq_mul, hGu]
    dsimp only [G]
    rw [dslope_of_ne _ hne, slope_def_module, smul_eq_mul]
    field_simp
    ring
  have hcalc (t : ℝ) (ht : 0 ≤ t) (hrt : r < t) (htR : t < R) (hne : ‖u‖ ≠ t) :
      cauchyContour F Q t (F u) =
        circleIntegral E 0 t + Q (F u) * circleIntegral (fun w => (w - u)⁻¹) 0 t := by
    have hW (w : ℂ) (hw : w ∈ sphere (0 : ℂ) t) : w ≠ u := by
      rintro rfl
      exact hne (by simpa [dist_zero_right] using mem_sphere.mp hw)
    have hInt : CircleIntegrable (fun w => Q (F u) * (w - u)⁻¹) 0 t :=
      ContinuousOn.circleIntegrable ht (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).inv₀
        (fun w hw => sub_ne_zero.mpr (hW w hw))))
    unfold cauchyContour ClJumpSpec.cauchyContour
    change circleIntegral _ _ _ = _
    rw [circleIntegral.integral_congr ht (fun w hw => heq w (circle_mem hrt htR hw) (hW w hw)),
      circleIntegral.integral_add (ContinuousOn.circleIntegrable ht (hE.mono (circle_mem hrt htR)).continuousOn)
        hInt, circleIntegral.integral_const_mul]
  -- The positive outer circle has index one at u. The inner circle has index zero.
  have hout : circleIntegral (fun w : ℂ => (w - u)⁻¹) 0 b =
      2 * (Real.pi : ℂ) * Complex.I :=
    circleIntegral.integral_sub_inv_of_mem_ball (by simpa [dist_zero_right] using hub)
  have hin : circleIntegral (fun w : ℂ => (w - u)⁻¹) 0 a = 0 := by
    have hn (w : ℂ) (hw : w ∈ closedBall 0 a) : w - u ≠ 0 := by
      intro h
      have he := sub_eq_zero.mp h
      subst w
      exact (not_le_of_gt hua) (by simpa [dist_zero_right] using mem_closedBall.mp hw)
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable ha.le countable_empty
      ((continuousOn_id.sub continuousOn_const).inv₀ hn)
      (fun w hw => (differentiableAt_id.sub_const u).inv (hn w (ball_subset_closedBall hw.1)))
  have hab := hua.trans hub
  rw [hcalc b (ha.le.trans hab.le) (hra.trans hab) hbR hub.ne,
    hcalc a ha.le hra (hab.trans hbR) hua.ne', hout, hin,
    equal_integrals ha hab.le (hE.mono (closedCollar_mem hra hbR))]
  ring


private theorem open_image {F : ℂ → ℂ} {A V : Set ℂ} (hV : IsOpen V) (hVA : V ⊆ A)
    (hF : AnalyticOnNhd ℂ F A) (hD : ∀ w ∈ A, deriv F w ≠ 0) :
    IsOpen (F '' V) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w, hw, rfl⟩
  have hn : ¬ (∀ᶠ z in 𝓝 w, F z = F w) := by
    intro he
    have he' : F =ᶠ[𝓝 w] fun _ => F w := he
    exact hD w (hVA hw) (he'.deriv_eq.trans (deriv_const _ _))
  exact ((hF w (hVA hw)).eventually_constant_or_nhds_le_map_nhds.resolve_left hn)
    (image_mem_map (hV.mem_nhds hw))

private theorem annulus_open (a b : ℝ) : IsOpen (roundAnnulus a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

private theorem contour_analytic {F Q : ℂ → ℂ} {r R t : ℝ}
    (ht : 0 ≤ t) (hrt : r < t) (htR : t < R)
    (hF : AnalyticOnNhd ℂ F (roundAnnulus r R))
    (hQ : AnalyticOnNhd ℂ Q (F '' roundAnnulus r R)) :
    AnalyticOnNhd ℂ (cauchyContour F Q t) (F '' sphere 0 t)ᶜ := by
  apply contour_diff ht ((hF.mono (circle_mem hrt htR)).continuousOn)
  apply AnalyticOnNhd.continuousOn (𝕜 := ℂ)
  intro w hw
  exact ((hQ (F w) ⟨w, circle_mem hrt htR hw, rfl⟩).comp
    (hF w (circle_mem hrt htR hw))).mul (hF w (circle_mem hrt htR hw)).deriv

private theorem cauchy_jump {m : ℕ} {F Q : Fin m → ℂ → ℂ} {r R s : ℝ}
    (hr : 0 ≤ r) (hrs : r < s) (hsR : s < R)
    (hF : ∀ j, AnalyticOnNhd ℂ (F j) (roundAnnulus r R))
    (hI : ∀ j, InjOn (F j) (roundAnnulus r R))
    (hD : ∀ j w, w ∈ roundAnnulus r R → deriv (F j) w ≠ 0)
    (hQ : ∀ j, AnalyticOnNhd ℂ (Q j) (F j '' roundAnnulus r R))
    (hdisj : Pairwise fun j k => Disjoint (F j '' roundAnnulus r R) (F k '' roundAnnulus r R)) :
    HasCauchyJump F Q r R s := by
  classical
  let k : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  have hk : k ≠ 0 := by
    dsimp [k]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hs := hr.trans_lt hrs
  have hfixed (j : Fin m) := contour_analytic hs.le hrs hsR (hF j) (hQ j)
  refine ⟨?_, ?_⟩
  · have hsum : AnalyticOnNhd ℂ (fun z => ∑ j, cauchyContour (F j) (Q j) s z)
        (⋃ j, F j '' sphere (0 : ℂ) s)ᶜ := by
      apply Finset.analyticOnNhd_fun_sum
      intro j _
      exact (hfixed j).mono (compl_subset_compl.mpr (subset_iUnion (fun i => F i '' sphere (0 : ℂ) s) j))
    exact analyticOnNhd_const.mul hsum
  let C := ⋃ i, F i '' sphere (0 : ℂ) s
  have hC : IsClosed C := isClosed_iUnion_of_finite fun i =>
    ((isCompact_sphere 0 s).image_of_continuousOn
      ((hF i).mono (circle_mem hrs hsR)).continuousOn).isClosed
  intro j
  obtain ⟨a, hra, has⟩ := exists_between hrs
  obtain ⟨b, hsb, hbR⟩ := exists_between hsR
  have ha := hr.trans_lt hra
  let A := roundAnnulus r R
  let V := F j '' roundAnnulus a b
  have hva : roundAnnulus a b ⊆ A := fun _ h => ⟨hra.trans h.1, h.2.trans hbR⟩
  let T (t : ℝ) (z : ℂ) := cauchyContour (F j) (Q j) t z
  let rest (z : ℂ) := ∑ i ∈ Finset.univ.erase j, cauchyContour (F i) (Q i) s z
  -- Move the contour outward for the left germ and inward for the right germ.
  let L (z : ℂ) := k⁻¹ * (T b z + rest z)
  let H (z : ℂ) := k⁻¹ * (T a z + rest z)
  have hq (z : ℂ) : cauchyContourSum F Q s z = k⁻¹ * (T s z + rest z) := by
    change k⁻¹ * (∑ i, cauchyContour (F i) (Q i) s z) = _
    rw [add_comm (T s z), Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  have hrest : AnalyticOnNhd ℂ rest V := by
    apply Finset.analyticOnNhd_fun_sum
    intro i hi
    apply (hfixed i).mono
    intro z hz hzi
    exact Set.disjoint_left.mp (hdisj (Finset.mem_erase.mp hi).1.symm)
      (image_mono hva hz) (image_mono (circle_mem hrs hsR) hzi)
  have hav : V ⊆ (F j '' sphere (0 : ℂ) a)ᶜ := by
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    have huv := hI j (circle_mem hra (has.trans hsR) hv) (hva hu) he
    subst v
    exact hu.1.not_ge (le_of_eq (by simpa [dist_zero_right] using (mem_sphere.mp hv)))
  have hbv : V ⊆ (F j '' sphere (0 : ℂ) b)ᶜ := by
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    have huv := hI j (circle_mem (hrs.trans hsb) hbR hv) (hva hu) he
    subst v
    exact hu.2.not_ge (le_of_eq (by simpa [dist_zero_right] using (mem_sphere.mp hv).symm))
  have hL : AnalyticOnNhd ℂ L V := analyticOnNhd_const.mul
    (((contour_analytic (hs.trans hsb).le (hrs.trans hsb) hbR (hF j) (hQ j)).mono hbv).add hrest)
  have hH : AnalyticOnNhd ℂ H V := analyticOnNhd_const.mul
    (((contour_analytic ha.le hra (has.trans hsR) (hF j) (hQ j)).mono hav).add hrest)
  obtain ⟨a', haa', ha's⟩ := exists_between has
  obtain ⟨b', hsb', hb'b⟩ := exists_between hsb
  let K := F j '' (closedBall (0 : ℂ) b' \ ball 0 a')
  have hKV : K ⊆ V := image_mono (closedCollar_mem haa' hb'b)
  have hK : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) b').diff isOpen_ball |>.image_of_continuousOn
      ((hF j).mono (closedCollar_mem (hra.trans haa') (hb'b.trans hbR))).continuousOn
  let W := F j '' roundAnnulus a' b'
  have hWK : W ⊆ K := image_mono fun w hw => by
    simpa only [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, not_lt] using
      (show ‖w‖ ≤ b' ∧ a' ≤ ‖w‖ from ⟨hw.2.le, hw.1.le⟩)
  have hWV := hWK.trans hKV
  have hWo : IsOpen W := by
    apply open_image (annulus_open a' b') _ (hF j) (hD j)
    intro w hw
    change a' < ‖w‖ ∧ ‖w‖ < b' at hw
    exact ⟨(hra.trans haa').trans hw.1, hw.2.trans (hb'b.trans hbR)⟩
  have hWL : EqOn L (cauchyContourSum F Q s) (F j '' roundAnnulus a' s) := by
    rintro _ ⟨u, hu, rfl⟩
    have huA : u ∈ A := ⟨(hra.trans haa').trans hu.1, hu.2.trans hsR⟩
    let B := closedBall (0 : ℂ) b \ ball 0 s
    have hBA : B ⊆ A := closedCollar_mem hrs hbR
    have hn : F j u ∉ F j '' B := by
      rintro ⟨v, hv, hvu⟩
      have he := hI j (hBA hv) huA hvu
      subst v
      exact hv.2 (by simpa [dist_zero_right] using hu.2)
    have hm := contour_move hs hsb.le ((hF j).mono hBA) ((hQ j).mono (image_mono hBA)) hn
    change L (F j u) = cauchyContourSum F Q s (F j u)
    rw [hq]
    change k⁻¹ * (T b (F j u) + rest (F j u)) = _
    dsimp only [T]
    rw [hm]
  have hWH : EqOn H (cauchyContourSum F Q s) (F j '' roundAnnulus s b') := by
    rintro _ ⟨u, hu, rfl⟩
    have huA : u ∈ A := ⟨hrs.trans hu.1, hu.2.trans (hb'b.trans hbR)⟩
    let B := closedBall (0 : ℂ) s \ ball 0 a
    have hBA : B ⊆ A := closedCollar_mem hra hsR
    have hn : F j u ∉ F j '' B := by
      rintro ⟨v, hv, hvu⟩
      have he := hI j (hBA hv) huA hvu
      subst v
      exact hu.1.not_ge (by simpa [dist_zero_right] using mem_closedBall.mp hv.1)
    have hm := contour_move ha has.le ((hF j).mono hBA) ((hQ j).mono (image_mono hBA)) hn
    change H (F j u) = cauchyContourSum F Q s (F j u)
    rw [hq]
    change k⁻¹ * (T a (F j u) + rest (F j u)) = _
    dsimp only [T]
    rw [hm]
  obtain ⟨BL, hBL⟩ := hK.bddAbove_image ((hL.mono hKV).continuousOn.norm)
  obtain ⟨BH, hBH⟩ := hK.bddAbove_image ((hH.mono hKV).continuousOn.norm)
  have hbound (z : ℂ) (hz : z ∈ W) : ‖L z‖ ≤ max BL BH ∧ ‖H z‖ ≤ max BL BH :=
    ⟨(hBL ⟨z, hWK hz, rfl⟩).trans (le_max_left _ _),
     (hBH ⟨z, hWK hz, rfl⟩).trans (le_max_right _ _)⟩
  refine ⟨a', b', hra.trans haa', ha's, hsb', hb'b.trans hbR, hWo, hK.isBounded.subset hWK,
    L, H, hL.mono hWV, hH.mono hWV, hWL, hWH, ?_, ⟨max BL BH, hbound⟩, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    have huv : u ∈ roundAnnulus a b := ⟨haa'.trans hu.1, hu.2.trans hb'b⟩
    have he := contour_cross ha hra hbR huv.1 huv.2 (hF j) (hI j) (hD j u (hva huv)) (hQ j)
    change k⁻¹ * (T b (F j u) + rest (F j u)) -
      k⁻¹ * (T a (F j u) + rest (F j u)) = _
    rw [← mul_sub, add_sub_add_right_eq_sub]
    change k⁻¹ * (T b (F j u) - T a (F j u)) = _
    rw [he, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  · have hmeas : MeasurableSet (W \ C) := hWo.measurableSet.diff hC.measurableSet
    apply lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (max BL BH)) ?_)
    · rw [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((hK.isBounded.subset (sdiff_subset.trans hWK)).measure_lt_top (μ := volume))
    · refine (ae_restrict_iff' hmeas).mpr (Eventually.of_forall ?_)
      rintro z ⟨hzW, hzC⟩
      apply ENNReal.ofReal_le_ofReal
      obtain ⟨w, hw, rfl⟩ := hzW
      change ‖cauchyContourSum F Q s (F j w)‖ ≤ max BL BH
      have hne : ‖w‖ ≠ s := fun he => hzC <| mem_iUnion.mpr
        ⟨j, w, mem_sphere.mpr (by simpa [dist_zero_right] using he), rfl⟩
      rcases hne.lt_or_gt with hlt | hgt
      · rw [← hWL ⟨w, ⟨hw.1, hlt⟩, rfl⟩]
        exact (hbound _ ⟨w, hw, rfl⟩).1
      · rw [← hWH ⟨w, ⟨hgt, hw.2⟩, rfl⟩]
        exact (hbound _ ⟨w, hw, rfl⟩).2

open DiskSpec (S sphereFinite sphereInfty finiteChart)
open RatdefsSpec (Rat)
open D12Complex.Mobius
open GermSpec (Holomorphic Model)
open ClAnnulusdefsSpec
open private rat_nonconstant_on_sphere from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Annulus
open private analytic_germ from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem sphereFinite_holomorphic :
    Holomorphic (M := .plane) (N := .sphere) univ sphereFinite := by
  refine ⟨isOpen_univ, fun z _ => D12Complex.planeSphereHolomorphicAt_of_finite_germ ?_ ?_⟩
  · exact analytic_germ.mpr analyticAt_id
  · exact Eventually.of_forall OnePoint.coe_ne_infty

/-- The pole can be taken in the Julia set, off the critical set.
This places every transported annular chart in the chosen plane. -/
private theorem pole_exists {d : ℕ} (f : Rat d) (hd : 2 ≤ d) :
    ∃ p ∈ DynSpec.juliaSet f, p ∉ DegreeDefsSpec.criticalSet univ f.val := by
  by_contra! h
  have hcrit : IsDiscrete (DegreeDefsSpec.criticalSet univ f.val) :=
    (Germs.discrete_critical (M := .sphere) (N := .sphere) (rat_holomorphic f)
      (rat_nonconstant_on_sphere f)).1
  obtain ⟨x, hx⟩ := juliaSet_nonempty f hd
  have hacc := (juliaSet_perfect f hd).acc x hx
  have hbot := isDiscrete_iff_nhdsNE.mp (hcrit.mono h) x hx
  exact hacc.ne hbot

end CauchyJump

open private plane_chart_analytic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Annulus

open CauchyJump DiskSpec GermSpec D12Complex.Mobius in
theorem annulusCauchyJump : ClJumpSpec.annulusCauchyJump_type := by
  intro d m f U r R s φ ψ multiplier hd hchart hradius
  let A := ClRotationSpec.roundAnnulus r R
  let F₀ := ClAnnulusdefsSpec.annulusCycleChart (m := m) f φ
  let V := ClAnnulusdefsSpec.annulusCycleDomain (m := m) f φ r R
  let H₀ := ClAnnulusdefsSpec.annulusCycleInverse (m := m) f φ r R
  have hcycle := annulusCycle_conformal hchart
  obtain ⟨p, hpJ, hpcrit⟩ := pole_exists f hd
  obtain ⟨M, hM, hpM⟩ := exists_mobius_pole p
  let B := mobiusMap (inverseCoefficients M) ∘ sphereFinite
  have hMinv := mobiusMap_inverse M hM
  have hMInj := (mobiusMap_bijective M hM).1
  have hfinite {x : DiskSpec.S} (hx : x ≠ p) : mobiusMap M x ≠ DiskSpec.sphereInfty :=
    fun h => hx (hMInj (h.trans hpM.symm))
  have hV (j : Fin m) (x : DiskSpec.S) (hx : x ∈ V j) : mobiusMap M x ≠ DiskSpec.sphereInfty := by
    obtain ⟨y, hyF, hy⟩ := hchart.1.1
    have hyU : y ∈ U := hy ▸ mem_connectedComponentIn hyF
    have hxF : x ∈ DynSpec.fatouSet f := by
      change x ∈ ClAnnulusdefsSpec.annulusCycleDomain f φ r R j at hx
      rw [(hcycle.2 j).1 y hyU] at hx
      exact connectedComponentIn_subset _ _ hx
    exact hfinite (fun h => hpJ (h ▸ hxF))
  refine ⟨M, hM, fun x hx => hfinite (fun h => hpcrit (h ▸ hx)), hV, ?_⟩
  let F := jumpChart (m := m) f φ M
  let Q := jumpCoefficient (m := m) f φ r R M
  let H (j : Fin m) := H₀ j ∘ B
  have hG (j : Fin m) : Holomorphic (M := .plane) (N := .sphere) A
      (mobiusMap M ∘ F₀ j) :=
    Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      (hcycle.2 j).2.1 (mobiusMap_holomorphic M hM) (mapsTo_univ _ _)
  have hB : Holomorphic (M := .plane) (N := .sphere) univ B :=
    Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere) sphereFinite_holomorphic
      (mobiusMap_holomorphic _ (regular_inverseCoefficients M hM)) (mapsTo_univ _ _)
  have hFV (j : Fin m) : MapsTo (F₀ j) A (V j) := (hcycle.2 j).2.2.2.1
  have hBF (j : Fin m) {w : ℂ} (hw : w ∈ A) : B (F j w) = F₀ j w := by
    have hf : mobiusMap M (F₀ j w) ∈ DiskSpec.finiteChart.source := hV j _ (hFV j hw)
    change mobiusMap (inverseCoefficients M)
      (DiskSpec.finiteChart.symm (DiskSpec.finiteChart (mobiusMap M (F₀ j w)))) = _
    rw [DiskSpec.finiteChart.left_inv hf]
    exact hMinv.1 _
  have hleft (j : Fin m) : EqOn (H j ∘ F j) id A := by
    intro w hw
    change H₀ j (B (F j w)) = w
    rw [hBF j hw]
    exact (hcycle.2 j).2.2.2.2.2.1.1 hw
  have hF (j : Fin m) : AnalyticOnNhd ℂ (F j) A := by
    intro w hw
    exact plane_chart_analytic (hG j) hw (c := .finite) (hV j _ (hFV j hw))
  have hHA (j : Fin m) : AnalyticOnNhd ℂ (H j) (F j '' A) := by
    have hBmap : MapsTo B (F j '' A) (V j) := by
      rintro _ ⟨w, hw, rfl⟩
      rw [hBF j hw]
      exact hFV j hw
    have hopen : IsOpen (F j '' A) := by
      have heq : F j '' A = B ⁻¹' V j := by
        refine subset_antisymm hBmap ?_
        intro x hx
        obtain ⟨w, hw, he⟩ : ∃ w ∈ A, F₀ j w = B x := hx
        refine ⟨w, hw, ?_⟩
        change DiskSpec.finiteChart (mobiusMap M (F₀ j w)) = x
        rw [he]
        exact congrArg (fun y => DiskSpec.finiteChart y) (hMinv.2 (DiskSpec.sphereFinite x))
      rw [heq]
      exact (hcycle.2 j).2.2.1.1.preimage
        (continuous_iff_continuousAt.mpr fun z => (hB.2 z trivial).1)
    have hBH := Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .plane)
      ⟨hopen, fun z _ => hB.2 z trivial⟩ (hcycle.2 j).2.2.1 hBmap
    exact DifferentiableOn.analyticOnNhd (fun z hz => (hBH.2 z hz).differentiableWithinAt) hopen
  apply cauchy_jump hchart.2.1 hradius.1 hradius.2.1 hF
  · exact fun j => ((hleft j).injOn_iff.mpr (injOn_id _)).of_comp
  · intro j w hw
    have he := (hleft j).eventuallyEq_of_mem ((annulus_open r R).mem_nhds hw)
    have hder : deriv (H j) (F j w) * deriv (F j) w = 1 := by
      rw [← deriv_comp w (hHA j (F j w) ⟨w, hw, rfl⟩).differentiableAt
        (hF j w hw).differentiableAt, he.deriv_eq, deriv_id]
    exact fun hz => by simp [hz] at hder
  · intro j z hz
    have hz0 : H j z ≠ 0 := by
      obtain ⟨w, hw, rfl⟩ := hz
      rw [show H j (F j w) = w from hleft j hw]
      exact norm_pos_iff.mp (hchart.2.1.trans_lt hw.1)
    exact (((hHA j z hz).deriv).div (hHA j z hz) hz0).pow 2
  · intro j i hji
    apply Set.disjoint_left.mpr
    rintro z ⟨w, hw, rfl⟩ ⟨v, hv, h⟩
    have he : F₀ i v = F₀ j w := by rw [← hBF i hv, ← hBF j hw, h]
    exact Set.disjoint_left.mp (hcycle.1 hji) (hFV j hw) (he ▸ hFV i hv)

end YeChenII
