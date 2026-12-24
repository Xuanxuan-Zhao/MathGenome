import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.TermPetal
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtPetalExit
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseGood
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

open Filter Set Metric Function MeasureTheory Asymptotics
open scoped Topology ENNReal

noncomputable section

namespace YeChenII.TermPetal

open DiskSpec (sphereFinite planeArea sphericalArea UnivalentOn PlaneSphereUnivalentOn disk)
open RatdefsSpec (Rat ratIterate)
open DynSpec (fatouSet juliaSet IsPeriodic)
open PetalSpec (coordinate TangentReturn)
open CoefficientSpec
open FieldsSpec (NormalizedJuliaField)
open private petal_excludes_julia from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtPetalExit
open private scale scale_ne_zero coordinate_of_pow_eq_div norm_point_eq
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Petals
open private iterate_mem_of_preimage from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Julia

private theorem finite_fatou_open_dense {d l m : ℕ} {f : Rat d} {a c : ℂ} {T : ℂ → ℂ}
    (hd : 2 ≤ d) (hl : 0 < l) (hm : 0 < m) (hc : c ≠ 0) (hT : TangentReturn T m c)
    (hagree : ∀ᶠ z : ℂ in 𝓝 0, ratIterate f l (sphereFinite (a + z)) =
      sphereFinite (a + T z)) :
    IsOpen (sphereFinite ⁻¹' fatouSet f) ∧ Dense (sphereFinite ⁻¹' fatouSet f) := by
  obtain ⟨R, hR, hpetal⟩ := petal_excludes_julia hd hl hm hc hT hagree
  let w : ℂ := ↑(R + 1)
  have hw : w ≠ 0 := by
    dsimp [w]
    exact_mod_cast (show R + 1 ≠ 0 by linarith)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (scale m c / w) hm
  have hz' := hpetal z (by rw [coordinate_of_pow_eq_div (scale_ne_zero hm hc) hw hz]
                           simp [w])
  have hF : (fatouSet f).Nonempty := ⟨sphereFinite (a + z), by simpa [juliaSet] using hz'⟩
  have hopen : IsOpenMap sphereFinite := OnePoint.isOpenMap_coe
  exact ⟨(fatouSet_open f).preimage D12Complex.continuous_sphereFinite,
    (fatouSet_dense f hd hF).preimage hopen⟩

private theorem uniform_balls {F K : Set ℂ} (hF : IsOpen F) (hd : Dense F)
    (hK : IsCompact K) {r : ℝ} (hr : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ ∀ p ∈ K, ∃ q ∈ ball p r, ball q η ⊆ F ∩ ball p r := by
  have hex (p : K) : ∃ q : ℂ, ∃ η : ℝ, 0 < η ∧
      ball q η ⊆ F ∩ ball (p : ℂ) (r / 2) := by
    obtain ⟨q, hq, hqF⟩ := hd.inter_open_nonempty _ isOpen_ball
      (nonempty_ball.mpr (half_pos hr))
    obtain ⟨η, hη, hsub⟩ := isOpen_iff.mp (hF.inter isOpen_ball) q ⟨hqF, hq⟩
    exact ⟨q, η, hη, hsub⟩
  choose q η hη hsub using hex
  obtain ⟨I, hI⟩ := hK.elim_finite_subcover (fun p : K => ball (p : ℂ) (r / 2))
    (fun _ => isOpen_ball) (fun p hp => mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (half_pos hr)⟩)
  have hmin (J : Finset K) : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ J, t ≤ η i := by
    classical
    induction J using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | insert i J _ ih =>
      obtain ⟨t, ht, hbound⟩ := ih
      refine ⟨min t (η i), lt_min ht (hη i), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hbound j hj)
  obtain ⟨t, ht, htI⟩ := hmin I
  refine ⟨t, ht, fun p hp => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hI hp)
  obtain ⟨hiI, hpi⟩ := mem_iUnion.mp hi
  have hs : ball (q i) t ⊆ F ∩ ball p r := by
    intro z hz
    have hzi := hsub i (ball_subset_ball (htI i hiI) hz)
    refine ⟨hzi.1, mem_ball.mpr ?_⟩
    have h₁ := mem_ball.mp hzi.2
    have h₂ := mem_ball.mp hpi
    have h₃ := dist_triangle z (i : ℂ) p
    rw [dist_comm (i : ℂ) p] at h₃
    linarith
  exact ⟨q i, (hs (mem_ball_self ht)).2, hs⟩

private theorem fatou_disk_at_transverse_scale {d l m : ℕ} {f : Rat d} {a c : ℂ}
    {T : ℂ → ℂ} (hd : 2 ≤ d) (hl : 0 < l)
    (hfix : ratIterate f l (sphereFinite a) = sphereFinite a)
    (hmul : CyclesSpec.returnMultiplier f (sphereFinite a) l = 1)
    (hmin : ∀ k, 0 < k → k < l → ratIterate f k (sphereFinite a) = sphereFinite a →
      CyclesSpec.returnMultiplier f (sphereFinite a) k ≠ 1)
    (hm : 0 < m) (hc : c ≠ 0) (hT : TangentReturn T m c)
    (hagree : ∀ᶠ z : ℂ in 𝓝 0, ratIterate f l (sphereFinite (a + z)) =
      sphereFinite (a + T z)) :
    ∃ δ C b : ℝ, 0 < δ ∧ 0 < C ∧ 0 < b ∧
      ∀ y : ℂ, ‖y - a‖ < δ → sphereFinite y ∈ juliaSet f →
        ¬ IsPeriodic f (sphereFinite y) →
        ∃ v : ℂ, ball v (b * ‖y - a‖ ^ (m + 1)) ⊆
          (sphereFinite ⁻¹' fatouSet f) ∩ ball y (C * ‖y - a‖ ^ (m + 1)) := by
  obtain ⟨hF, hFd⟩ := finite_fatou_open_dense hd hl hm hc hT hagree
  obtain ⟨M, A, hM, hA, hex⟩ := RtPetalExit.first_exit f hd a l hl hfix hmul hmin
    T m c hm hc hT hagree
  obtain ⟨δ, b, B, r, hδ, _, hB, hr, hchart⟩ := hex M le_rfl
  let p : ℝ := -(1 / (m : ℝ))
  let K : ℝ := ‖scale m c‖ ^ (1 / (m : ℝ)) * (M - 2) ^ p
  obtain ⟨η, hη, hfat⟩ :=
    uniform_balls hF hFd (isCompact_closedBall a K) hr
  obtain ⟨L, hL, hdist⟩ := koebeTwoPoint (3 / 4) (by norm_num) (by norm_num)
  let s := min (1 / 4 : ℝ) (η / (2 * (L * (L * B))))
  have hL₀ : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hs₁ : s ≤ 1 / 4 := min_le_left _ _
  have hs₂ : (L * (L * B)) * s ≤ η / 2 := by
    have h := (min_le_right (1 / 4 : ℝ) (η / (2 * (L * (L * B)))))
    change s ≤ _ at h
    have h' := (le_div_iff₀ (show 0 < 2 * (L * (L * B)) by positivity)).mp h
    linarith only [show s * (2 * (L * (L * B))) = 2 * ((L * (L * B)) * s) by ring, h']
  refine ⟨δ, L * A + s / (4 * A), s / (4 * A), hδ, by positivity, by positivity, ?_⟩
  intro y hy hyJ hyN
  let z := y - a
  let ρ := ‖z‖ ^ (m + 1)
  let w (j : ℕ) := coordinate m c ((T^[j]) z)
  obtain ⟨n, Z, W, _, _, hnlo, _, _, hZ, hder, _, hP, _, hPupper, hcover, hag⟩ :=
    hchart y hy hyJ hyN
  let P (u : ℂ) := a + (T^[n]) (Z 0 (w 0 + u))
  change UnivalentOn (ball 0 1) P at hP
  change ‖deriv P 0‖ ≤ B at hPupper
  change ball (P 0) r ⊆ P '' ball 0 (1 / 2) at hcover
  have hP0 : P 0 = a + (T^[n]) z := by
    dsimp [P]
    rw [add_zero, (hZ 0 (Nat.zero_le _)).2.1, iterate_zero_apply]
  -- The exit annulus confines all image centers to a common compact set.
  have hcenter : P 0 ∈ closedBall a K := by
    rw [mem_closedBall, hP0, dist_eq_norm, add_sub_cancel_left]
    have hzₙ : (T^[n]) z ≠ 0 := by
      intro he
      change M - 2 ≤ ‖w n‖ at hnlo
      simp [w, he, coordinate, hm.ne'] at hnlo
      linarith
    rw [norm_point_eq hm hc hzₙ]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith) hnlo ?_)
      (Real.rpow_nonneg (norm_nonneg _) _)
    exact neg_nonpos.mpr (by positivity)
  obtain ⟨q, hq, hηq⟩ := hfat (P 0) hcenter
  obtain ⟨u, hu, huq⟩ := hcover hq
  have hu' : u ∈ closedBall (0 : ℂ) ((3 / 4 : ℝ) * 1) := by
    exact ball_subset_closedBall (ball_subset_ball (by norm_num) hu)
  have hsmall : ball u s ⊆ ball 0 (3 / 4) := by
    intro v hv
    have ht := dist_triangle v u (0 : ℂ)
    have hv' := mem_ball.mp hv
    have hu'' := mem_ball.mp hu
    exact mem_ball.mpr (by linarith)
  have hFatouP : MapsTo P (ball u s) (sphereFinite ⁻¹' fatouSet f) := by
    intro v hv
    apply fun h => (hηq h).1
    apply mem_ball.mpr
    rw [← huq, dist_eq_norm]
    have hdu := hdist P 0 1 zero_lt_one hP v
      (ball_subset_closedBall (ball_subset_ball (by norm_num) (hsmall hv))) u hu'
    have hub : ‖deriv P u‖ ≤ L * B :=
      (hdist P 0 1 zero_lt_one hP u hu' 0 (mem_closedBall_self (by norm_num))).2.1.trans
        (mul_le_mul_of_nonneg_left hPupper hL₀.le)
    calc
      ‖P v - P u‖ ≤ L * ‖deriv P u‖ * ‖v - u‖ := hdu.2.2.2
      _ ≤ (L * (L * B)) * ‖v - u‖ := by gcongr
      _ < η := by
        have hv₁ : ‖v - u‖ < s := by simpa only [mem_ball, dist_eq_norm] using hv
        exact (mul_lt_mul_of_pos_left hv₁ (by positivity)).trans_le (hs₂.trans (by linarith))
  -- Pull the disk back through the initial reciprocal-power coordinate.
  let Q (v : ℂ) := a + Z 0 (w 0 + v)
  have hQ0 : Q 0 = y := by
    dsimp [Q]
    rw [add_zero, (hZ 0 (Nat.zero_le _)).2.1, iterate_zero_apply]
    simp
  have harg (v : ℂ) (hv : v ∈ ball 0 1) : w 0 + v ∈ ball (w 0) 1 := by
    rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, ← mem_ball_zero_iff]
  have harg₂ (v : ℂ) (hv : v ∈ ball 0 1) : w 0 + v ∈ ball (w 0) 2 :=
    ball_subset_ball (by norm_num) (harg v hv)
  have hQder (v : ℂ) (hv : v ∈ ball 0 1) :
      HasDerivAt Q (deriv (Z 0) (w 0 + v)) v := by
    have h := ((hZ 0 (Nat.zero_le _)).1.1 _ (harg₂ v hv)).differentiableAt.hasDerivAt
    simpa [Q, Function.comp_def] using
      (h.comp v ((hasDerivAt_id v).const_add (w 0))).const_add a
  have hQ : UnivalentOn (ball 0 1) Q := by
    refine ⟨⟨isOpen_ball, fun v hv => (hQder v hv).differentiableAt⟩, ?_⟩
    intro v hv v' hv' he
    have he' := congrArg (coordinate m c) (add_left_cancel he)
    rw [(hZ 0 (Nat.zero_le _)).1.2 _ (harg₂ v hv),
      (hZ 0 (Nat.zero_le _)).1.2 _ (harg₂ v' hv')] at he'
    exact add_left_cancel he'
  have hbd (v : ℂ) (hv : v ∈ ball 0 1) :
      ρ / A ≤ ‖deriv Q v‖ ∧ ‖deriv Q v‖ ≤ A * ρ := by
    rw [(hQder v hv).deriv]
    exact (hder _ (harg v hv)).2
  have hsv : ball u s ⊆ ball 0 1 := hsmall.trans (ball_subset_ball (by norm_num))
  have hQs : UnivalentOn (ball u s) Q :=
    ⟨⟨isOpen_ball, fun v hv => (hQder v (hsv hv)).differentiableAt⟩, hQ.2.mono hsv⟩
  have hquarter : ball (Q u) (s / (4 * A) * ρ) ⊆ Q '' ball u s := by
    apply subset_trans (ball_subset_ball ?_) (quarter Q u s hs hQs)
    have h := (hbd u (hsv (mem_ball_self hs))).1
    calc
      s / (4 * A) * ρ = s * (ρ / A) / 4 := by ring
      _ ≤ s * ‖deriv Q u‖ / 4 := by gcongr
      _ = _ := by ring
  refine ⟨Q u, ?_⟩
  intro v hv
  refine ⟨?_, mem_ball.mpr ?_⟩
  · obtain ⟨t, ht, rfl⟩ := hquarter hv
    have h := hFatouP ht
    change sphereFinite (P t) ∈ fatouSet f at h
    have hEq : sphereFinite (P t) = ratIterate f (l * n) (sphereFinite (Q t)) :=
      hag t (hsv ht)
    rw [hEq] at h
    exact (iterate_mem_of_preimage (fatouSet_preimage f) (l * n) _).1 h
  · have hdQ := hdist Q 0 1 zero_lt_one hQ u hu' 0 (mem_closedBall_self (by norm_num))
    have hdistQ : dist (Q u) y ≤ L * A * ρ := by
      rw [← hQ0, dist_eq_norm]
      calc
        ‖Q u - Q 0‖ ≤ L * ‖deriv Q 0‖ * ‖u - 0‖ := hdQ.2.2.2
        _ ≤ L * (A * ρ) * 1 := by
          gcongr
          · exact (hbd 0 (mem_ball_self zero_lt_one)).2
          · simpa using (mem_ball_zero_iff.mp hu).le.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
        _ = _ := by ring
    have hv' := mem_ball.mp hv
    have ht := dist_triangle v (Q u) y
    change dist v (Q u) < s / (4 * A) * ρ at hv'
    change dist v y < (L * A + s / (4 * A)) * ρ
    rw [add_mul]
    linarith

open private deriv_holomorphic univalent_deriv_ne from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
open private univalent_nonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseGood

private theorem area_real_ball (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    planeArea.real (ball x r) = Real.pi * r ^ 2 := by
  change (volume (ball x r)).toReal = _
  rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr]
  simp [mul_comm]

private theorem good_centers_in_patch {d : ℕ} {f : Rat d} {hd : 2 ≤ d}
    {μ : SphereCoefficient univ} (hμ : NormalizedJuliaField hd f μ)
    {P : ℕ → ℂ → DiskSpec.S} {D : Set ℂ} (h0 : 0 ∈ D)
    (hpatch : SphereRegularPatch atTop (fun _ => univ) P μ D) :
    ∃ R : ℝ, 0 < R ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ u ∈ ball (0 : ℂ) (R / 2), P n u ∈ juliaSet f ∧
        ¬ IsPeriodic f (P n u) ∧
        ∀ r : ℝ, 0 < r → r ≤ R / 2 →
          ∀ v : ℂ, ∀ t : ℝ, 0 < t → ball v t ⊆ ball u r ∩ (P n ⁻¹' fatouSet f) →
            Real.pi * t ^ 2 ≤ ε n * Real.pi * r ^ 2 := by
  classical
  obtain ⟨_, hP, ν, hν, hlim⟩ := hpatch
  obtain ⟨V, g, e, hV0, hVD, hg, hνg⟩ := hν.2 0 h0
  obtain ⟨R, hR, hK⟩ := Metric.isOpen_iff.mp hg.1.1 0 hV0
  let S := ball (0 : ℂ) (R / 2)
  let K := closedBall (0 : ℂ) (R / 2)
  let ω := planeBeltramiPull g (fun _ => (e : ℂ))
  have hSV : S ⊆ V := (ball_subset_ball (half_le_self hR.le)).trans hK
  have hKV : K ⊆ V := (closedBall_subset_ball (half_lt_self hR)).trans hK
  have hνK : ν =ᵐ[planeArea.restrict K] ω :=
    ae_mono (Measure.restrict_mono hKV le_rfl) hνg
  obtain ⟨hνi, hPi, hE⟩ := hlim.2 K (isCompact_closedBall _ _) (hKV.trans hVD)
  have hωi : IntegrableOn ω K planeArea := hνi.congr hνK
  have hgR : UnivalentOn (ball 0 R) g :=
    ⟨⟨isOpen_ball, fun t ht => hg.1.2 t (hK ht)⟩, hg.2.mono hK⟩
  have hωS : ContinuousOn ω S := by
    have hd : ContinuousOn (deriv g) S := fun z hz =>
      ((deriv_holomorphic hg.1).2 z (hSV hz)).continuousAt.continuousWithinAt
    change ContinuousOn (fun z => (e : ℂ) * (star (deriv g z) / deriv g z)) S
    exact continuousOn_const.mul ((continuous_star.comp_continuousOn hd).div hd
      (fun z hz => univalent_deriv_ne hR hgR (ball_subset_ball (half_le_self hR.le) hz)))
  have hωnorm (z : ℂ) (hz : z ∈ K) : ‖ω z‖ = 1 := by
    have hn := univalent_deriv_ne hR
      (f := g) ⟨⟨isOpen_ball, fun t ht => hg.1.2 t (hK ht)⟩, hg.2.mono hK⟩
      ((closedBall_subset_ball (half_lt_self hR)) hz)
    change ‖(e : ℂ) * (star (deriv g z) / deriv g z)‖ = 1
    rw [norm_mul, norm_div, norm_star, div_self (norm_ne_zero_iff.mpr hn), mul_one]
    exact e.property
  have hSK : S ⊆ K := ball_subset_closedBall
  let err (n : ℕ) (z : ℂ) := ‖planeSphereBeltramiPull (P n) μ z - ω z‖
  have hInt : ∀ᶠ n in atTop, IntegrableOn (err n) K planeArea := by
    filter_upwards [hPi] with n hn
    exact (hn.sub hωi).norm
  have hlimK : Tendsto (fun n => ∫ z in K, err n z ∂planeArea) atTop (𝓝 0) :=
    hE.congr' (Eventually.of_forall fun n =>
      integral_congr_ae (hνK.mono (fun z hz => by simp [err, hz])))
  -- Strong convergence on the closed subdisk controls the smaller open disk.
  have hlimS : Tendsto (fun n => ∫ z in S, err n z ∂planeArea) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimK
      (.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    filter_upwards [hInt] with n hn
    exact setIntegral_mono_set hn (ae_of_all _ fun _ => norm_nonneg _) (Eventually.of_forall hSK)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hP.and hInt)
  let P' (n : ℕ) := P (n + N)
  have hp' (n : ℕ) : PlaneSphereUnivalentOn S (P' n) := by
    have h := (hN _ (Nat.le_add_left N n)).1.1
    exact ⟨⟨isOpen_ball, fun z _ => h.1.2 z (mem_univ _)⟩, h.2.mono (subset_univ _)⟩
  obtain ⟨ε, B, _, hε, _, hB, hgood, _⟩ :=
    centers_good hd f μ S P' ω isOpen_ball isBounded_ball hp' hωS
      (fun z hz => hωnorm z (hSK hz)) hμ
      (fun n => (hN _ (Nat.le_add_left N n)).2.mono_set hSK)
      (hlimS.comp (tendsto_add_atTop_nat N))
  let U := ball (0 : ℂ) (R / 4)
  have hUS : U ⊆ S := ball_subset_ball (by linarith)
  have hUpos : 0 < planeArea U :=
    isOpen_ball.measure_pos (volume : Measure ℂ) (nonempty_ball.mpr (by positivity))
  have hchosen : ∀ᶠ n in atTop, (U \ B n).Nonempty := by
    filter_upwards [hB.eventually (gt_mem_nhds hUpos)] with n hn
    by_contra! h
    exact hn.not_ge (measure_mono (Set.sdiff_eq_empty.mp h))
  have hFopen := fatouSet_open f
  have hae : ∀ᵐ z ∂sphericalArea, z ∈ fatouSet f → μ z = 0 :=
    (ae_restrict_iff' hFopen.measurableSet).mp hμ.1.2.2
  refine ⟨R / 2, half_pos hR, fun n => ε (n - N), hε.comp ?_, ?_⟩
  · exact tendsto_atTop_atTop.mpr (fun b => ⟨b + N, fun n hn => by omega⟩)
  · have hsub : Tendsto (fun n : ℕ => n - N) atTop atTop :=
      tendsto_atTop_atTop.mpr (fun b => ⟨b + N, fun n hn => by omega⟩)
    filter_upwards [hsub.eventually hchosen, eventually_ge_atTop N] with n hn hnN
    obtain ⟨u, hu⟩ := hn
    let k := n - N
    have he : k + N = n := Nat.sub_add_cancel hnN
    have hpEq : P' k = P n := congrArg P he
    have hg := hgood k u ⟨hUS hu.1, hu.2⟩
    rw [hpEq] at hg
    refine ⟨u, by rw [show R / 2 / 2 = R / 4 by ring]; exact hu.1, hg.2.1, hg.2.2.1, ?_⟩
    intro r hr hr' v t ht hvt
    have hrs : ball u r ⊆ S := by
      intro z hz
      have hzu := mem_ball.mp hz
      have hu0 := mem_ball.mp hu.1
      exact mem_ball.mpr (by linarith [dist_triangle z u (0 : ℂ)])
    have hzS : ball v t ⊆ S := fun z hz => hrs (hvt hz).1
    have hqmp := Null.pullback_area (M := .plane) (N := .sphere) (hp' k).1 (univalent_nonconstant isOpen_ball (hp' k).2)
      DiskSpec.sphereInfty
    have hzero := hqmp.tendsto_ae.eventually hae
    change ∀ᵐ z ∂planeArea.restrict S,
      S.piecewise (P' k) (fun _ => DiskSpec.sphereInfty) z ∈ fatouSet f →
        μ (S.piecewise (P' k) (fun _ => DiskSpec.sphereInfty) z) = 0 at hzero
    have hzerot := ae_mono (Measure.restrict_mono hzS le_rfl) hzero
    -- The error is one almost everywhere on the pulled-back Fatou disk.
    have hval : ∀ᵐ z ∂planeArea.restrict (ball v t), err n z = 1 := by
      filter_upwards [ae_restrict_mem (isOpen_ball : IsOpen (ball v t)).measurableSet, hzerot]
        with z hz hz₀
      rw [piecewise_eq_of_mem _ _ _ (hzS hz), hpEq] at hz₀
      change ‖μ (P n z) * planeSphereBeltramiFactor (P n) z - ω z‖ = 1
      rw [hz₀ (hvt hz).2, zero_mul, zero_sub, norm_neg, hωnorm z (hSK (hzS hz))]
    have hlower : (∫ z in ball v t, err n z ∂planeArea) = Real.pi * t ^ 2 := by
      rw [integral_congr_ae hval, setIntegral_const, smul_eq_mul, mul_one, area_real_ball v ht.le]
    calc
      Real.pi * t ^ 2 = ∫ z in ball v t, err n z ∂planeArea := hlower.symm
      _ ≤ ∫ z in ball u r ∩ S, err n z ∂planeArea := by
        exact setIntegral_mono_set ((hN n hnN).2.mono_set
          (inter_subset_right.trans hSK)) (ae_of_all _ fun _ => norm_nonneg _)
          (Eventually.of_forall fun z hz => ⟨(hvt hz).1, hzS hz⟩)
      _ ≤ ε k * Real.pi * r ^ 2 := hg.2.2.2 r hr

private theorem affine_disk_subset {d : ℕ} {f : Rat d} {x ell q u : ℂ} {C b ρ : ℝ}
    (he : ell ≠ 0) (hsub : ball q (b * ρ) ⊆
      (sphereFinite ⁻¹' fatouSet f) ∩ ball (x + ell * u) (C * ρ)) :
    ball ((q - x) / ell) (b * ρ / ‖ell‖) ⊆
      ball u (C * ρ / ‖ell‖) ∩ ((fun z => sphereFinite (x + ell * z)) ⁻¹' fatouSet f) := by
  intro t ht
  have hnorm : 0 < ‖ell‖ := norm_pos_iff.mpr he
  have heq : x + ell * ((q - x) / ell) = q := by field_simp; ring
  have h₁ : x + ell * t ∈ ball q (b * ρ) := by
    rw [mem_ball, dist_eq_norm, ← heq, add_sub_add_left_eq_sub, ← mul_sub, norm_mul]
    have h₂ := mem_ball.mp ht
    rw [dist_eq_norm] at h₂
    exact (lt_div_iff₀' hnorm).mp h₂
  have h₂ := hsub h₁
  refine ⟨?_, h₂.1⟩
  have h₃ := mem_ball.mp h₂.2
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, norm_mul] at h₃
  exact mem_ball.mpr (by rw [dist_eq_norm]; exact (lt_div_iff₀' hnorm).mpr h₃)

private theorem translated_power_small {x ell u : ℕ → ℂ} {a : ℂ} {p : ℕ} {R : ℝ}
    (hp : 1 < p) (hR : 0 ≤ R) (hu : ∀ n, ‖u n‖ ≤ R)
    (hℓ : Tendsto ell atTop (𝓝 0))
    (hx : (fun n => (x n - a) ^ p) =o[atTop] ell) :
    (fun n => (x n + ell n * u n - a) ^ p) =o[atTop] ell := by
  have hlo : (fun n => ell n ^ p) =o[atTop] ell :=
    (isLittleO_pow_id hp).comp_tendsto hℓ
  rw [isLittleO_iff] at hx hlo ⊢
  intro t ht
  let K := (1 + R) ^ p
  have hK : 0 < K := by dsimp [K]; positivity
  filter_upwards [hx (div_pos ht hK), hlo (div_pos ht hK)] with n hxn hln
  rw [norm_pow] at hxn hln ⊢
  have htriangle : ‖x n + ell n * u n - a‖ ≤ (1 + R) * max ‖x n - a‖ ‖ell n‖ := by
    rw [show x n + ell n * u n - a = (x n - a) + ell n * u n by ring, add_mul, one_mul]
    refine (norm_add_le _ _).trans (add_le_add (le_max_left _ _) ?_)
    rw [norm_mul, mul_comm R]
    exact mul_le_mul (le_max_right _ _) (hu n) (norm_nonneg _)
      ((norm_nonneg _).trans (le_max_right _ _))
  have hpow := pow_le_pow_left₀ (norm_nonneg _) htriangle p
  rw [mul_pow] at hpow
  refine hpow.trans ?_
  change K * (max ‖x n - a‖ ‖ell n‖) ^ p ≤ t * ‖ell n‖
  have hmax : (max ‖x n - a‖ ‖ell n‖) ^ p ≤ (t / K) * ‖ell n‖ := by
    rcases le_total ‖x n - a‖ ‖ell n‖ with h | h
    · rwa [max_eq_right h]
    · rwa [max_eq_left h]
  calc
    _ ≤ K * ((t / K) * ‖ell n‖) := mul_le_mul_of_nonneg_left hmax hK.le
    _ = _ := by field_simp

theorem transverse_scale : TermPetalSpec.transverse_scale_type := by
  classical
  intro d hd f μ hμ a l hl hfix hmul hmin T m c hm hc hT hagree x ell hx hell hℓ D hD hpatch
  obtain ⟨δ, C, b, hδ, hC, hb, hfat⟩ :=
    fatou_disk_at_transverse_scale hd hl hfix hmul hmin hm hc hT hagree
  obtain ⟨R, hR, ε, hε, hgood⟩ := good_centers_in_patch hμ hD hpatch
  by_contra hbig
  -- Select a subsequence on which the proposed bound fails by a diverging factor.
  have hfrequent (j : ℕ) : ∃ᶠ n in atTop,
      (j + 1 : ℝ) * ‖(x n - a) ^ (m + 1)‖ < ‖ell n‖ := by
    by_contra hn
    exact hbig (isBigO_iff.mpr ⟨(j + 1 : ℝ), by simpa [not_lt] using hn⟩)
  obtain ⟨N, hN, hNratio⟩ :=
    extraction_forall_of_frequently (fun j => (hfrequent j).and_eventually hgood)
  have hNt := hN.tendsto_atTop
  let e := ell ∘ N
  let X := x ∘ N
  have he : Tendsto e atTop (𝓝 0) := hℓ.comp hNt
  have hX : Tendsto X atTop (𝓝 a) := hx.comp hNt
  have hsmall : (fun n => (X n - a) ^ (m + 1)) =o[atTop] e := by
    rw [isLittleO_iff]
    intro t ht
    have hlarge : ∀ᶠ n : ℕ in atTop, 1 / t ≤ (n : ℝ) + 1 := by
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1 / t))]
        with n hn
      linarith
    filter_upwards [hlarge] with n hn
    have hn₀ : 0 < (n : ℝ) + 1 := by positivity
    have h₁ := (lt_div_iff₀' hn₀).mpr (hNratio n).1
    have h₂ : 1 / ((n : ℝ) + 1) ≤ t :=
      (div_le_iff₀ hn₀).mpr (by simpa [mul_comm] using (div_le_iff₀ ht).mp hn)
    refine h₁.le.trans ?_
    rw [div_eq_mul_inv, mul_comm ‖ell (N n)‖]
    exact mul_le_mul_of_nonneg_right (by simpa [one_div] using h₂) (norm_nonneg _)
  choose u hu huJ huN harea using fun n => (hNratio n).2
  let y (n : ℕ) := X n + e n * u n
  have huNorm (n : ℕ) : ‖u n‖ ≤ R := (mem_ball_zero_iff.mp (hu n)).le.trans (half_le_self hR.le)
  have hshiftO : (fun n => e n * u n) =O[atTop] e :=
    isBigO_iff.mpr ⟨R, .of_forall fun n => by
      rw [norm_mul, mul_comm R]; exact mul_le_mul_of_nonneg_left (huNorm n) (norm_nonneg _)⟩
  have hy : Tendsto y atTop (𝓝 a) := by
    simpa only [add_zero] using hX.add (hshiftO.trans_tendsto he)
  have hypot : (fun n => (y n - a) ^ (m + 1)) =o[atTop] e :=
    translated_power_small (by omega) hR.le huNorm he hsmall
  have hrsmall : ∀ᶠ n in atTop, C * ‖y n - a‖ ^ (m + 1) / ‖e n‖ ≤ R / 2 := by
    filter_upwards [isLittleO_iff.mp hypot (div_pos (half_pos hR) hC)] with n hn
    rw [norm_pow] at hn
    have hEn : 0 < ‖e n‖ := norm_pos_iff.mpr (hell (N n))
    apply (div_le_iff₀ hEn).mpr
    calc
      _ ≤ C * (R / 2 / C * ‖e n‖) := mul_le_mul_of_nonneg_left hn hC.le
      _ = _ := by field_simp
  have hεsmall : ∀ᶠ n in atTop, ε (N n) < (b / C) ^ 2 :=
    (hε.comp hNt).eventually (gt_mem_nhds (by positivity))
  have hyclose : ∀ᶠ n in atTop, ‖y n - a‖ < δ := by
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp hy) δ hδ
  obtain ⟨n, hnclose, hnsmall, hnε⟩ := (hyclose.and (hrsmall.and hεsmall)).exists
  have hneq : y n ≠ a := by
    intro h
    have hnP := huN n
    change ¬ IsPeriodic f (sphereFinite (y n)) at hnP
    rw [h] at hnP
    apply hnP
    let hper : ∃ j, 0 < j ∧ ratIterate f j (sphereFinite a) = sphereFinite a :=
      ⟨l, hl, hfix⟩
    exact ⟨Nat.find hper, (Nat.find_spec hper).1, (Nat.find_spec hper).2,
      fun j hj hj' hret => Nat.find_min hper hj' ⟨hj, hret⟩⟩
  let ρ : ℝ := ‖y n - a‖ ^ (m + 1)
  have hρ : 0 < ρ := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hneq)) _
  let r := C * ρ / ‖e n‖
  let t := b * ρ / ‖e n‖
  have hEn : 0 < ‖e n‖ := norm_pos_iff.mpr (hell (N n))
  have hr : 0 < r := by dsimp [r]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨v, hv⟩ := hfat (y n) hnclose (huJ n) (huN n)
  have hle := harea n r hr hnsmall ((v - X n) / e n) t ht
    (affine_disk_subset (hell (N n)) hv)
  have htEq : t = (b / C) * r := by dsimp [t, r]; field_simp
  rw [htEq, mul_pow] at hle
  have hlast : (b / C) ^ 2 ≤ ε (N n) := by
    apply (le_of_mul_le_mul_right _ (mul_pos Real.pi_pos (sq_pos_of_pos hr)))
    convert hle using 1 <;> ring
  exact hnε.not_ge hlast

end YeChenII.TermPetal
