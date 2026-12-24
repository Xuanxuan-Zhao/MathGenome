import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtInterp
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

noncomputable section

open Set Metric Filter
open scoped Topology NNReal ContDiff

namespace YeChenII

open RtInterpSpec

private theorem inverse_of_near_identity {f f' : ℂ → ℂ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hsmall : δ < 1 / 10)
    (hf : ∀ z ∈ ball (0 : ℂ) 90, HasDerivAt f (f' z) z)
    (hb : ∀ z ∈ ball (0 : ℂ) 90, ‖f' z - 1‖ ≤ δ) :
    ∃ g : ℂ → ℂ, g (f 0) = 0 ∧ ∀ z ∈ ball (f 0) 70,
      g z ∈ ball (0 : ℂ) 90 ∧ f (g z) = z ∧
      HasDerivAt g (f' (g z))⁻¹ z ∧ ‖g z - (z - f 0)‖ ≤ 90 * δ := by
  let c : ℝ≥0 := ⟨δ, hδ⟩
  let e := ContinuousLinearEquiv.refl ℂ ℂ
  let U := ball (0 : ℂ) 90
  have hA : ApproximatesLinearOn f (e : ℂ →L[ℂ] ℂ) U c := by
    intro x hx y hy
    have h := (convex_ball (0 : ℂ) 90).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z => f z - z) (f' := fun z => f' z - 1)
      (fun z hz => ((hf z hz).sub (hasDerivAt_id z)).hasDerivWithinAt) hb hy hx
    convert h using 2
    simp [e]
    all_goals first | rfl | ring
  have he : (‖(e.symm : ℂ →L[ℂ] ℂ)‖₊ : ℝ≥0) = 1 := by
    simp [e]
  have hc : Subsingleton ℂ ∨ c < ‖(e.symm : ℂ →L[ℂ] ℂ)‖₊⁻¹ := Or.inr <| by
    rw [he, inv_one]
    exact_mod_cast (show δ < 1 by linarith)
  let F := hA.toOpenPartialHomeomorph f U hc isOpen_ball
  have hsource : F.source = U := rfl
  have hzero : (0 : ℂ) ∈ U := by simp [U]
  have ht : ball (f 0) 70 ⊆ F.target := by
    apply Subset.trans _ (hA.closedBall_subset_target hc isOpen_ball
      (b := 0) (ε := 80) (by norm_num) (closedBall_subset_ball (by norm_num)))
    rw [he, inv_one]
    apply ball_subset_closedBall.trans (closedBall_subset_closedBall _)
    change (70 : ℝ) ≤ (1 - δ) * 80
    linarith
  refine ⟨F.symm, ?_, ?_⟩
  · exact F.left_inv (hsource ▸ hzero)
  intro z hz
  have hzt := ht hz
  have hg : F.symm z ∈ U := hsource ▸ F.map_target hzt
  have hfg : f (F.symm z) = z := F.right_inv hzt
  have hn : f' (F.symm z) ≠ 0 := by
    intro h
    have hb' := hb _ hg
    rw [h] at hb'
    simp at hb'
    linarith
  refine ⟨hg, hfg, F.hasDerivAt_symm hzt hn (hf _ hg), ?_⟩
  have h := hA (F.symm z) hg 0 hzero
  rw [hfg, sub_zero] at h
  rw [norm_sub_rev]
  exact h.trans (by
    change δ * ‖F.symm z‖ ≤ 90 * δ
    calc
      δ * ‖F.symm z‖ ≤ δ * 90 := mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hg).le hδ
      _ = 90 * δ := mul_comm _ _)

/-- The inverse of the reciprocal-velocity primitive in one normalized chart. -/
theorem normalizedComplexTimeSolution {V : ℂ → ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε < 1 / 20)
    (hV : DifferentiableOn ℂ V (ball 0 100))
    (hb : ∀ u ∈ ball (0 : ℂ) 100, ‖V u - 1‖ ≤ ε) :
    ∃ φ : ℂ → ℂ, φ 0 = 0 ∧ ∀ v ∈ ball (0 : ℂ) 70,
      φ v ∈ ball (0 : ℂ) 90 ∧ HasDerivAt φ (V (φ v)) v ∧
      ‖φ v - v‖ ≤ 180 * ε ∧ ‖deriv φ v - 1‖ ≤ ε := by
  have hnorm (u : ℂ) (hu : u ∈ ball (0 : ℂ) 100) : 1 - ε ≤ ‖V u‖ := by
    have ht := norm_add_le (V u) (1 - V u)
    rw [show V u + (1 - V u) = 1 by ring, norm_one, norm_sub_rev] at ht
    linarith [hb u hu]
  have hn (u : ℂ) (hu : u ∈ ball (0 : ℂ) 100) : V u ≠ 0 := by
    have hp : 0 < ‖V u‖ := by linarith [hnorm u hu]
    exact norm_pos_iff.mp hp
  have hinv : DifferentiableOn ℂ (fun z => (V z)⁻¹) (ball (0 : ℂ) 100) :=
    hV.inv hn
  obtain ⟨P, hP0, hP⟩ := hinv.isExactOn_ball.with_val_at 0 0
  have sub : ball (0 : ℂ) 90 ⊆ ball 0 100 := ball_subset_ball (by norm_num)
  have bound (u : ℂ) (hu : u ∈ ball (0 : ℂ) 90) : ‖(V u)⁻¹ - 1‖ ≤ 2 * ε := by
    rw [show (V u)⁻¹ - 1 = (1 - V u) / V u by field_simp [hn u (sub hu)],
      norm_div, norm_sub_rev, div_le_iff₀ (norm_pos_iff.mpr (hn u (sub hu)))]
    have hhalf : 1 / 2 ≤ ‖V u‖ := by linarith [hnorm u (sub hu)]
    nlinarith [hb u (sub hu)]
  obtain ⟨g, hg0, hg⟩ := inverse_of_near_identity (f := P) (f' := fun z => (V z)⁻¹)
    (show 0 ≤ 2 * ε by positivity) (show 2 * ε < 1 / 10 by linarith)
    (fun z hz => hP z (sub hz)) bound
  rw [hP0] at hg0 hg
  refine ⟨g, hg0, fun v hv => ?_⟩
  obtain ⟨hgv, _, hd, herr⟩ := hg v hv
  rw [inv_inv] at hd
  refine ⟨hgv, hd, ?_, ?_⟩
  · rw [sub_zero] at herr
    linarith
  · rw [hd.deriv]
    exact hb _ (sub hgv)


open RtCylDataSpec (CylinderReturn CylinderTrajectory)
open DiskSpec (finiteChart)

private theorem normalizedComplexTimeInChart {r : CylinderReturn} {T : CylinderTrajectory}
    {ε t : ℝ} (hε : 0 ≤ ε) (hsmall : ε < 1 / 20)
    (hV : NormalizedCylinderVelocity r T ε) (ht : t ∈ T.time.withEnds) :
    ∃ ψ : ℂ → ℂ, ψ (imaginaryTime t) = T.w t ∧
      ∀ z ∈ ball (imaginaryTime t) 70,
        HasDerivAt ψ (r.displacement (ψ z)) z ∧
        r.iterate r.k (ψ z) ∈ finiteChart.source ∧
        ‖normalizeAt r T t (ψ z) - (z - imaginaryTime t)‖ ≤ 180 * ε ∧
        ‖deriv ψ z / T.d r t - 1‖ ≤ ε := by
  obtain ⟨hd, hv, hb⟩ := hV t ht
  obtain ⟨φ, hφ0, hφ⟩ := normalizedComplexTimeSolution hε hsmall hv
    (fun u hu => (hb u (ball_subset_closedBall hu)).2.1)
  let ψ := fun z : ℂ => T.w t + T.d r t * φ (z - imaginaryTime t)
  refine ⟨ψ, by simp [ψ, hφ0], fun z hz => ?_⟩
  have hz' : z - imaginaryTime t ∈ ball (0 : ℂ) 70 := by
    rw [mem_ball_zero_iff, ← dist_eq_norm]
    exact hz
  obtain ⟨hφball, hφderiv, hφerr, _⟩ := hφ _ hz'
  have hVpoint := hb _ ((ball_subset_ball (by norm_num : (90 : ℝ) ≤ 100)
    hφball) |> ball_subset_closedBall)
  have hderiv := ((hφderiv.comp z ((hasDerivAt_id z).sub_const (imaginaryTime t)))
    ).const_mul (T.d r t) |>.const_add (T.w t)
  simp only [id_eq, mul_one, Function.comp_apply] at hderiv
  have heq : T.d r t * velocityAt r T t (φ (z - imaginaryTime t)) =
      r.displacement (ψ z) := by
    dsimp [velocityAt, ψ]
    field_simp
  rw [heq] at hderiv
  refine ⟨hderiv, hVpoint.1, ?_, ?_⟩
  · have hn : normalizeAt r T t (ψ z) = φ (z - imaginaryTime t) := by
      dsimp [normalizeAt, ψ]
      rw [add_sub_cancel_left]
      exact mul_div_cancel_left₀ _ hd
    rwa [hn]
  · rw [hderiv.deriv]
    exact hVpoint.2.1


private theorem hasDerivAt_imaginaryTime (t : ℝ) :
    HasDerivAt imaginaryTime Complex.I t := by
  have h := Complex.ofRealCLM.hasDerivAt.mul_const Complex.I (x := t)
  change HasDerivAt imaginaryTime (Complex.ofRealCLM 1 * Complex.I) t at h
  simpa using h

private theorem imagTime_dist (s t : ℝ) :
    dist (imaginaryTime s) (imaginaryTime t) = dist s t := by
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(s : ℂ) * Complex.I - (t : ℂ) * Complex.I‖ = ‖s - t‖
  rw [← sub_mul, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sub, Complex.norm_real]

private theorem convex_of_between {I : Set ℝ}
    (hI : ∀ a ∈ I, ∀ b ∈ I, Icc a b ⊆ I) : Convex ℝ I := by
  rw [convex_iff_ordConnected]
  exact ⟨fun _ ha _ hb => hI _ ha _ hb⟩

private theorem open_timeInterior (T : CylinderTrajectory) : IsOpen T.time.interior :=
  (isOpen_lt continuous_const continuous_coe_real_ereal).inter
    (isOpen_lt continuous_coe_real_ereal continuous_const)

private theorem convex_timeInterior (T : CylinderTrajectory) : Convex ℝ T.time.interior := by
  apply convex_of_between
  intro a ha b hb x hx
  exact ⟨ha.1.trans_le (EReal.coe_le_coe_iff.mpr hx.1),
    (EReal.coe_le_coe_iff.mpr hx.2).trans_lt hb.2⟩

private theorem displacement_eq_chart {r : CylinderReturn} {T : CylinderTrajectory}
    {ε s : ℝ} (hv : NormalizedCylinderVelocity r T ε) (hs : s ∈ T.time.withEnds)
    (z : ℂ) :
    r.displacement z = T.d r s * velocityAt r T s (normalizeAt r T s z) := by
  have hd := (hv s hs).1
  dsimp [velocityAt, normalizeAt]
  have h : T.w s + T.d r s * ((z - T.w s) / T.d r s) = z := by
    rw [mul_comm (T.d r s), div_mul_cancel₀ _ hd, add_sub_cancel]
  rw [h, mul_comm, div_mul_cancel₀ _ hd]

private theorem locallyLipschitz_cylinderVelocity {r : CylinderReturn} {T : CylinderTrajectory}
    {ε s : ℝ} (hv : NormalizedCylinderVelocity r T ε) (hs : s ∈ T.time.withEnds) :
    ∃ K : ℝ≥0, ∃ U : Set ℂ, U ∈ 𝓝 (T.w s) ∧
      LipschitzOnWith K (fun z => Complex.I * r.displacement z) U := by
  obtain ⟨hd, hana, hb⟩ := hv s hs
  let K : ℝ≥0 := ⟨max ε 0, le_max_right _ _⟩
  have hLip : LipschitzOnWith K (velocityAt r T s) (ball 0 100) :=
    (convex_ball _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (f' := deriv (velocityAt r T s)) (fun u hu => ((hana u hu).differentiableAt
        (isOpen_ball.mem_nhds hu)).hasDerivAt.hasDerivWithinAt)
      (fun u hu => by
        change ‖deriv (velocityAt r T s) u‖ ≤ max ε 0
        exact (hb u (ball_subset_closedBall hu)).2.2.trans (le_max_left _ _))
  let q := normalizeAt r T s
  have hq : Continuous q := by unfold q normalizeAt; fun_prop
  let U := q ⁻¹' ball (0 : ℂ) 100
  have hUw : T.w s ∈ U := by simp [U, q, normalizeAt]
  refine ⟨K, U, (isOpen_ball.preimage hq).mem_nhds hUw, ?_⟩
  rw [lipschitzOnWith_iff_norm_sub_le] at hLip ⊢
  intro x hx y hy
  rw [displacement_eq_chart hv hs x, displacement_eq_chart hv hs y,
    ← mul_sub, norm_mul, Complex.norm_I, one_mul, ← mul_sub, norm_mul]
  have hqxy : q x - q y = (x - y) / T.d r s := by
    dsimp [q, normalizeAt]
    ring
  have hh := hLip (x := q x) hx (y := q y) hy
  rw [hqxy, norm_div] at hh
  have hdpos := norm_pos_iff.mpr hd
  calc
    ‖T.d r s‖ * ‖velocityAt r T s (q x) - velocityAt r T s (q y)‖
        ≤ ‖T.d r s‖ * (K * (‖x - y‖ / ‖T.d r s‖)) :=
      mul_le_mul_of_nonneg_left hh hdpos.le
    _ = K * ‖x - y‖ := by field_simp

private theorem track_on_interior {r : CylinderReturn} {T : CylinderTrajectory}
    {ε t : ℝ} {ψ : ℂ → ℂ}
    (hODE : RtCylDataSpec.CylinderODE r T)
    (hv : NormalizedCylinderVelocity r T ε) (ht : t ∈ T.time.interior)
    (hψ0 : ψ (imaginaryTime t) = T.w t)
    (hψ : ∀ z ∈ ball (imaginaryTime t) 70, HasDerivAt ψ (r.displacement (ψ z)) z) :
    ∀ s ∈ T.time.interior, dist s t < 70 → ψ (imaginaryTime s) = T.w s := by
  let U := T.time.interior ∩ ball t 70
  let W := fun s => ψ (imaginaryTime s)
  have hopen : IsOpen U := (open_timeInterior T).inter isOpen_ball
  have hconn : IsPreconnected U := ((convex_timeInterior T).inter (convex_ball _ _)).isPreconnected
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hconn
  have hW (s : ℝ) (hs : s ∈ U) : HasDerivAt W (Complex.I * r.displacement (W s)) s := by
    have hin : imaginaryTime s ∈ ball (imaginaryTime t) 70 := by
      simpa only [mem_ball, imagTime_dist] using hs.2
    have h := (hψ _ hin).scomp s (hasDerivAt_imaginaryTime s)
    simpa only [W, Function.comp_def, smul_eq_mul] using h
  have hw (s : ℝ) (hs : s ∈ U) :
      HasDerivAt T.w (Complex.I * r.displacement (T.w s)) s :=
    (hODE.2.2 s hs.1).2
  have hCW : ContinuousOn W U := fun s hs => (hW s hs).continuousAt.continuousWithinAt
  have hCw : ContinuousOn T.w U := fun s hs => (hw s hs).continuousAt.continuousWithinAt
  let E : Set U := {s | W s = T.w s}
  have hclosed : IsClosed E :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hCW)
      (continuousOn_iff_continuous_domRestrict.mp hCw)
  have hE : IsOpen E := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have hsEq : W s = T.w s := hs
    have hsEnds : (s : ℝ) ∈ T.time.withEnds := ⟨s.2.1.1.le, s.2.1.2.le⟩
    obtain ⟨K, V, hsV, hLip⟩ := locallyLipschitz_cylinderVelocity hv hsEnds
    have hWs : ∀ᶠ x in 𝓝 (s : ℝ), W x ∈ V :=
      (hW s s.2).continuousAt (hsEq ▸ hsV)
    have hws : ∀ᶠ x in 𝓝 (s : ℝ), T.w x ∈ V :=
      (hw s s.2).continuousAt hsV
    have hUD : ∀ᶠ x in 𝓝 (s : ℝ), x ∈ U := hopen.mem_nhds s.2
    have e : W =ᶠ[𝓝 (s : ℝ)] T.w :=
      ODE_solution_unique_of_eventually
        (v := fun (_ : ℝ) z => Complex.I * r.displacement z) (s := fun _ => V)
        (Filter.Eventually.of_forall fun _ => hLip)
        (hUD.mp (hWs.mono fun x hx hxu => ⟨hW x hxu, hx⟩))
        (hUD.mp (hws.mono fun x hx hxu => ⟨hw x hxu, hx⟩)) hsEq
    exact continuous_subtype_val.continuousAt e
  have hnonempty : E.Nonempty := ⟨⟨t, ht, mem_ball_self (by norm_num)⟩, hψ0⟩
  have hall := IsClopen.eq_univ ⟨hclosed, hE⟩ hnonempty
  intro s hs hst
  have : (⟨s, hs, hst⟩ : U) ∈ E := hall ▸ mem_univ _
  exact this


private theorem glue_charts_on_interior {r : CylinderReturn} {T : CylinderTrajectory}
    {ε : ℝ} (hODE : RtCylDataSpec.CylinderODE r T)
    (hv : NormalizedCylinderVelocity r T ε)
    (ψ : ℝ → ℂ → ℂ)
    (hψ0 : ∀ t ∈ T.time.interior, ψ t (imaginaryTime t) = T.w t)
    (hψ : ∀ t ∈ T.time.interior, ∀ z ∈ ball (imaginaryTime t) 70,
      HasDerivAt (ψ t) (r.displacement (ψ t z)) z) :
    ∀ t ∈ T.time.interior, ∀ s ∈ T.time.interior,
      EqOn (ψ t) (ψ s) (ball (imaginaryTime t) 61 ∩ ball (imaginaryTime s) 61) := by
  intro t ht s hs z hz
  let U := ball (imaginaryTime t) 61 ∩ ball (imaginaryTime s) 61
  have ho : IsOpen U := isOpen_ball.inter isOpen_ball
  have hc : IsPreconnected U := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have ht' : DifferentiableOn ℂ (ψ t) U := fun v hv =>
    ((hψ t ht v (ball_subset_ball (by norm_num) hv.1)).differentiableAt).differentiableWithinAt
  have hs' : DifferentiableOn ℂ (ψ s) U := fun v hv =>
    ((hψ s hs v (ball_subset_ball (by norm_num) hv.2)).differentiableAt).differentiableWithinAt
  let m := (t + s) / 2
  have hm : m ∈ T.time.interior := by
    rcases le_total t s with h | h
    · exact (convex_iff_ordConnected.mp (convex_timeInterior T)).out ht hs
        (show m ∈ Icc t s by dsimp [m]; constructor <;> linarith)
    · exact (convex_iff_ordConnected.mp (convex_timeInterior T)).out hs ht
        (show m ∈ Icc s t by dsimp [m]; constructor <;> linarith)
  have hts : dist t s < 122 := by
    have h := dist_triangle (imaginaryTime t) z (imaginaryTime s)
    rw [imagTime_dist, dist_comm (imaginaryTime t) z] at h
    exact h.trans_lt (by linarith [mem_ball.mp hz.1, mem_ball.mp hz.2])
  have hmt : dist m t < 61 := by
    rw [Real.dist_eq, show m - t = (s - t) / 2 by dsimp [m]; ring, abs_div]
    rw [Real.dist_eq, abs_sub_comm t s] at hts
    norm_num
    linarith
  have hms : dist m s < 61 := by
    rw [Real.dist_eq, show m - s = (t - s) / 2 by dsimp [m]; ring, abs_div]
    rw [Real.dist_eq] at hts
    norm_num
    linarith
  have hmu : imaginaryTime m ∈ U := by
    exact ⟨by simpa [mem_ball, imagTime_dist] using hmt,
      by simpa [mem_ball, imagTime_dist] using hms⟩
  have hopen : IsOpen (T.time.interior ∩ ball t 70 ∩ ball s 70) :=
    ((open_timeInterior T).inter isOpen_ball).inter isOpen_ball
  have hm' : m ∈ T.time.interior ∩ ball t 70 ∩ ball s 70 :=
    ⟨⟨hm, lt_trans hmt (by norm_num)⟩, lt_trans hms (by norm_num)⟩
  have hEq : ∀ᶠ a in 𝓝 m, ψ t (imaginaryTime a) = ψ s (imaginaryTime a) :=
    Filter.eventually_mem_set.mpr (hopen.mem_nhds hm') |>.mono fun a ha =>
      (track_on_interior hODE hv ht (hψ0 t ht) (hψ t ht) a ha.1.1 ha.1.2).trans
        (track_on_interior hODE hv hs (hψ0 s hs) (hψ s hs) a ha.1.1 ha.2).symm
  have hClose : imaginaryTime m ∈ closure ({v | ψ t v = ψ s v} \ {imaginaryTime m}) := by
    obtain ⟨b, hb, hbb⟩ := eventually_nhds_iff_ball.mp hEq
    rw [Metric.mem_closure_iff]
    intro η hη
    let a := m + min b η / 2
    have hdist : dist a m = min b η / 2 := by
      rw [Real.dist_eq, show a - m = min b η / 2 by dsimp [a]; ring, abs_of_pos]
      positivity
    have ha : a ∈ ball m b := by
      rw [mem_ball, hdist]
      linarith [min_le_left b η]
    refine ⟨imaginaryTime a, ⟨hbb a ha, ?_⟩, ?_⟩
    · intro he
      have hz : dist (imaginaryTime a) (imaginaryTime m) = 0 := dist_eq_zero.mpr he
      rw [imagTime_dist, hdist] at hz
      have hp : 0 < min b η := lt_min hb hη
      linarith
    · rw [dist_comm, imagTime_dist, hdist]
      linarith [min_le_right b η]
  exact ht'.analyticOnNhd ho |>.eqOn_of_preconnected_of_mem_closure
    (hs'.analyticOnNhd ho) hc hmu hClose hz

private theorem times_mem_closure {T : CylinderTrajectory}
    (h0 : 0 ∈ T.time.interior) {t : ℝ} (ht : t ∈ T.time.withEnds) :
    t ∈ closure T.time.interior := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · apply closure_mono (t := T.time.interior) (s := Ioo t 0) _
      (by rw [closure_Ioo hneg.ne]; exact ⟨le_rfl, hneg.le⟩)
    intro x hx
    exact ⟨ht.1.trans_lt (EReal.coe_lt_coe_iff.mpr hx.1),
      (EReal.coe_lt_coe_iff.mpr hx.2).trans h0.2⟩
  · exact subset_closure h0
  · apply closure_mono (t := T.time.interior) (s := Ioo 0 t) _
      (by rw [closure_Ioo hpos.ne]; exact ⟨hpos.le, le_rfl⟩)
    intro x hx
    exact ⟨h0.1.trans (EReal.coe_lt_coe_iff.mpr hx.1),
      (EReal.coe_lt_coe_iff.mpr hx.2).trans_le ht.2⟩


private theorem tendsto_stoppedCurve {r : CylinderReturn} {T : CylinderTrajectory}
    {α τ : ℝ} (hODE : RtCylDataSpec.CylinderODE r T)
    (hEnds : RtCylDataSpec.CylinderStopEndpoints r α τ T)
    {t : ℝ} (ht : t ∈ T.time.withEnds) :
    Tendsto T.w (𝓝[T.time.interior] t) (𝓝 (T.w t)) := by
  by_cases hlo : T.time.lower = (t : EReal)
  · exact (hEnds .lower t hlo).1
  by_cases hhi : T.time.upper = (t : EReal)
  · exact (hEnds .upper t hhi).1
  have hi : t ∈ T.time.interior :=
    ⟨lt_of_le_of_ne ht.1 hlo, lt_of_le_of_ne ht.2 (Ne.symm hhi)⟩
  exact (hODE.2.2 t hi).2.continuousAt.continuousWithinAt

/-- The local holomorphic flows agree and extend the stopped curve, with
estimates in the units of every center including the finite endpoints. -/
theorem complexCylinderFlow : RtInterpSpec.complexCylinderFlow_type := by
  classical
  refine ⟨180, by norm_num, 1 / 20, by norm_num, ?_⟩
  intro r T α τ ε hε hsmall hstop hEnds hvel
  have hODE := hstop.1
  have hinc : T.time.interior ⊆ T.time.withEnds := fun _ ht => ⟨ht.1.le, ht.2.le⟩
  have hlocal := fun t (ht : t ∈ T.time.interior) =>
    normalizedComplexTimeInChart hε.le hsmall hvel (hinc ht)
  choose ψ hψ0 hψ using hlocal
  let D := fun t : T.time.interior => ball (imaginaryTime t) 61
  have agree (t s : T.time.interior) : EqOn (ψ t t.2) (ψ s s.2) (D t ∩ D s) := by
    let f (u : ℝ) : ℂ → ℂ := if hu : u ∈ T.time.interior then ψ u hu else 0
    have hfe (u : ℝ) (hu : u ∈ T.time.interior) : f u = ψ u hu := dite_eq_left hu
    have hbase (u : ℝ) (hu : u ∈ T.time.interior) : f u (imaginaryTime u) = T.w u := by rw [hfe u hu]; exact hψ0 _ _
    have hderiv (u : ℝ) (hu : u ∈ T.time.interior) v (hv : v ∈ ball (imaginaryTime u) 70) :
        HasDerivAt (f u) (r.displacement (f u v)) v := by rw [hfe u hu]; exact (hψ _ _ _ hv).1
    rw [← hfe _ t.2, ← hfe _ s.2]
    exact glue_charts_on_interior hODE hvel f hbase hderiv t t.2 s s.2
  let Ψ : ℂ → ℂ := fun z =>
    if h : ∃ t : T.time.interior, z ∈ D t then ψ h.choose h.choose.2 z else 0
  have hΨeq (t : T.time.interior) : EqOn Ψ (ψ t t.2) (D t) := by
    intro z hz
    have h : ∃ t : T.time.interior, z ∈ D t := ⟨t, hz⟩
    rw [show Ψ z = ψ h.choose h.choose.2 z from dite_eq_left h]
    exact agree h.choose t ⟨h.choose_spec, hz⟩
  have hEval (t : T.time.interior) (z : ℂ) (hz : z ∈ D t) :
      HasDerivAt Ψ (r.displacement (Ψ z)) z ∧
      r.iterate r.k (Ψ z) ∈ finiteChart.source ∧
      ‖normalizeAt r T t (Ψ z) - (z - imaginaryTime t)‖ ≤ 180 * ε ∧
      ‖deriv Ψ z / T.d r t - 1‖ ≤ ε := by
    have ee : Ψ =ᶠ[𝓝 z] ψ t t.2 :=
      (show ∀ᶠ v in 𝓝 z, v ∈ D t from isOpen_ball.mem_nhds hz).mono
        (fun _ hv => hΨeq t hv)
    obtain ⟨hd, hf, hv, hb⟩ := hψ t t.2 z (ball_subset_ball (by norm_num) hz)
    have hd' : HasDerivAt Ψ (r.displacement (ψ t t.2 z)) z := hd.congr_of_eventuallyEq ee
    have hdEq : deriv Ψ z = deriv (ψ t t.2) z := hd'.deriv.trans hd.deriv.symm
    rw [hdEq, hΨeq t hz]
    exact ⟨hd', hf, hv, hb⟩
  have hCover (t : ℝ) (ht : t ∈ T.time.withEnds) (z : ℂ)
      (hz : z ∈ ball (imaginaryTime t) 61) :
      ∀ᶠ s in 𝓝[T.time.interior] t, s ∈ T.time.interior ∧ z ∈ ball (imaginaryTime s) 61 := by
    have hcont : Continuous imaginaryTime := continuous_iff_continuousAt.mpr fun s => (hasDerivAt_imaginaryTime s).continuousAt
    have hOpen : IsOpen {s | dist z (imaginaryTime s) < 61} :=
      isOpen_lt (continuous_const.dist hcont) continuous_const
    exact eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds (hOpen.mem_nhds hz))
  have hΨ (z : ℂ) (hz : z ∈ complexTimeDomain T) :
      HasDerivAt Ψ (r.displacement (Ψ z)) z ∧
      r.iterate r.k (Ψ z) ∈ finiteChart.source := by
    simp only [complexTimeDomain, mem_iUnion] at hz
    obtain ⟨t, ht, hz⟩ := hz
    have : NeBot (𝓝[T.time.interior] t) :=
      mem_closure_iff_nhdsWithin_neBot.mp (times_mem_closure hODE.1 ht)
    obtain ⟨s, hs, hzs⟩ := (hCover t ht z hz).exists
    exact ⟨(hEval ⟨s, hs⟩ z hzs).1, (hEval ⟨s, hs⟩ z hzs).2.1⟩
  refine ⟨Ψ, hΨ, fun t ht => ?_⟩
  have htclosure := times_mem_closure hODE.1 ht
  have : NeBot (𝓝[T.time.interior] t) := mem_closure_iff_nhdsWithin_neBot.mp htclosure
  have hw := tendsto_stoppedCurve hODE hEnds ht
  have hi : Continuous imaginaryTime := continuous_iff_continuousAt.mpr fun s => (hasDerivAt_imaginaryTime s).continuousAt
  have hcenter (a : ℝ) (ha : a ∈ T.time.withEnds) :
      imaginaryTime a ∈ complexTimeDomain T :=
    mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, mem_ball_self (by norm_num)⟩⟩
  have htrack : Ψ (imaginaryTime t) = T.w t := by
    have h1 : Tendsto (Ψ ∘ imaginaryTime) (𝓝[T.time.interior] t)
        (𝓝 (Ψ (imaginaryTime t))) :=
      ((hΨ _ (hcenter t ht)).1.continuousAt.comp hi.continuousAt).continuousWithinAt
    have h2 : (Ψ ∘ imaginaryTime) =ᶠ[𝓝[T.time.interior] t] T.w :=
      eventually_mem_nhdsWithin.mono fun s hs =>
        (hΨeq ⟨s, hs⟩ (mem_ball_self (by norm_num))).trans (hψ0 s hs)
    exact tendsto_nhds_unique (h1.congr' h2) hw
  refine ⟨htrack, fun v hv => ?_⟩
  let z := imaginaryTime t + v
  have hz : z ∈ ball (imaginaryTime t) 61 := by
    rw [mem_ball, dist_eq_norm, show z - imaginaryTime t = v by dsimp [z]; ring]
    exact (mem_closedBall_zero_iff.mp hv).trans_lt (by norm_num)
  have hd := (hvel t ht).1
  have hf : ContinuousAt r.displacement (T.w t) := by
    have h0 : (0 : ℂ) ∈ ball 0 100 := by simp
    have hc := ((hvel t ht).2.1 0 h0).continuousWithinAt.continuousAt
      (isOpen_ball.mem_nhds h0)
    have hq : ContinuousAt (normalizeAt r T t) (T.w t) := by unfold normalizeAt; fun_prop
    have hv0 : normalizeAt r T t (T.w t) = 0 := by simp [normalizeAt]
    have hh := hc.comp_of_eq hq hv0
    have he : r.displacement = fun z => T.d r t * velocityAt r T t (normalizeAt r T t z) :=
      funext (displacement_eq_chart hvel ht)
    rw [he]
    exact continuousAt_const.mul hh
  have hdt : Tendsto (T.d r) (𝓝[T.time.interior] t) (𝓝 (T.d r t)) := hf.tendsto.comp hw
  have hvlimit := (((tendsto_const_nhds (x := Ψ z)).sub hw).div hdt hd).sub
    ((tendsto_const_nhds (x := z)).sub hi.continuousAt.continuousWithinAt)
  have hdlimit := ((tendsto_const_nhds (x := deriv Ψ z)).div hdt hd).sub
    (tendsto_const_nhds (x := (1 : ℂ)))
  have hval := le_of_tendsto hvlimit.norm <| (hCover t ht z hz).mono fun s ⟨hs, hzs⟩ =>
    (hEval ⟨s, hs⟩ z hzs).2.2.1
  have hder := le_of_tendsto hdlimit.norm <| (hCover t ht z hz).mono fun s ⟨hs, hzs⟩ =>
    (hEval ⟨s, hs⟩ z hzs).2.2.2
  have hzv : z - imaginaryTime t = v := by dsimp [z]; ring
  exact ⟨by simpa [normalizeAt, hzv] using hval, hder.trans (by linarith)⟩


/-- The normalized short return is the identity plus the normalized velocity. -/
def normalizedShortReturn (r : CylinderReturn) (T : CylinderTrajectory) (t : ℝ)
    (u : ℂ) : ℂ :=
  u + velocityAt r T t u

private theorem normalizedShortReturn_eq {r : CylinderReturn} {T : CylinderTrajectory}
    {t : ℝ} (hd : T.d r t ≠ 0) (u : ℂ) :
    normalizedShortReturn r T t u =
      normalizeAt r T t (r.finiteIterate r.k (T.w t + T.d r t * u)) := by
  dsimp [normalizedShortReturn, velocityAt, normalizeAt, CylinderReturn.displacement]
  field_simp
  ring

private theorem normalizedShortReturn_zero {r : CylinderReturn} {T : CylinderTrajectory}
    {t : ℝ} (hd : T.d r t ≠ 0) : normalizedShortReturn r T t 0 = 1 := by
  have hd' : r.displacement (T.w t) ≠ 0 := hd
  simp [normalizedShortReturn, velocityAt, RtCylDataSpec.CylinderTrajectory.d, hd']

private theorem normalizedShortReturn_deriv {r : CylinderReturn} {T : CylinderTrajectory}
    {t ε : ℝ} (hV : NormalizedCylinderVelocity r T ε)
    (ht : t ∈ T.time.withEnds) {u : ℂ} (hu : u ∈ ball (0 : ℂ) 100) :
    HasDerivAt (normalizedShortReturn r T t) (1 + deriv (velocityAt r T t) u) u :=
  (hasDerivAt_id u).add (((hV t ht).2.1 u hu).differentiableAt
    (isOpen_ball.mem_nhds hu)).hasDerivAt

/-- A single leftward step in stopped coordinates, with complex derivative and
position estimates on a disk large enough for the bounded sequence of steps. -/
theorem normalizedShortReturnInverse {r : CylinderReturn} {T : CylinderTrajectory}
    {ε t : ℝ} (hε : 0 ≤ ε) (hsmall : ε < 1 / 10)
    (hV : NormalizedCylinderVelocity r T ε) (ht : t ∈ T.time.withEnds) :
    ∃ B : ℂ → ℂ, B 1 = 0 ∧ ∀ z ∈ ball (1 : ℂ) 70,
      B z ∈ ball (0 : ℂ) 90 ∧ normalizedShortReturn r T t (B z) = z ∧
      DifferentiableAt ℂ B z ∧ ‖B z - (z - 1)‖ ≤ ε ∧ ‖deriv B z - 1‖ ≤ 2 * ε := by
  let f := normalizedShortReturn r T t
  let f' := fun u => 1 + deriv (velocityAt r T t) u
  have h0 : f 0 = 1 := normalizedShortReturn_zero (hV t ht).1
  have hv (u : ℂ) (hu : u ∈ ball (0 : ℂ) 90) := (hV t ht).2.2 u
    (ball_subset_closedBall (ball_subset_ball (by norm_num : (90 : ℝ) ≤ 100) hu))
  have hb (u : ℂ) (hu : u ∈ ball (0 : ℂ) 90) : ‖f' u - 1‖ ≤ ε := by
    simpa [f'] using (hv u hu).2.2
  obtain ⟨B, hB1, hB⟩ := inverse_of_near_identity (f := f) (f' := f') hε hsmall
    (fun u hu => normalizedShortReturn_deriv hV ht
      (ball_subset_ball (by norm_num : (90 : ℝ) ≤ 100) hu)) hb
  rw [h0] at hB1 hB
  refine ⟨B, hB1, fun z hz => ?_⟩
  obtain ⟨hBu, hright, hD, _⟩ := hB z hz
  refine ⟨hBu, hright, hD.differentiableAt, ?_, ?_⟩
  · have hpos : B z - (z - 1) = 1 - velocityAt r T t (B z) := by
      calc
        B z - (z - 1) = B z - (f (B z) - 1) := by rw [hright]
        _ = _ := by dsimp [f, normalizedShortReturn]; ring
    rw [hpos, norm_sub_rev]
    exact (hv _ hBu).2.1
  · have hL := norm_add_le (f' (B z)) (1 - f' (B z))
    rw [show f' (B z) + (1 - f' (B z)) = 1 by ring, norm_one, norm_sub_rev] at hL
    have hhalf : 1 / 2 ≤ ‖f' (B z)‖ := by linarith [hb _ hBu]
    have hpos : 0 < ‖f' (B z)‖ := by linarith
    rw [hD.deriv, show (f' (B z))⁻¹ - 1 = (1 - f' (B z)) / f' (B z) by
      field_simp [norm_pos_iff.mp hpos], norm_div, norm_sub_rev, div_le_iff₀ hpos]
    nlinarith [hb _ hBu]


set_option maxHeartbeats 1200000 in
/-- The two functions in an interpolation with a real cutoff can be estimated
before mixing, in the same coordinates. -/
theorem cutoffInterpolationEstimate {A B : ℂ → ℂ} {χ : ℝ → ℝ} {z a b : ℂ}
    {M ε : ℝ} (hε : 0 ≤ ε)
    (hχ : HasDerivAt χ (deriv χ z.re) z.re)
    (hM : ‖deriv χ z.re‖ ≤ M)
    (hχ0 : 0 ≤ χ z.re) (hχ1 : χ z.re ≤ 1)
    (hA : HasDerivAt A a z) (hB : HasDerivAt B b z)
    (hAv : ‖A z - z‖ ≤ ε) (hBv : ‖B z - z‖ ≤ ε)
    (ha : ‖a - 1‖ ≤ ε) (hb : ‖b - 1‖ ≤ ε) :
    let J := fun v : ℂ => A v + χ v.re • (B v - A v)
    ‖J z - z‖ ≤ ε ∧
      ‖fderiv ℝ J z - ContinuousLinearMap.id ℝ ℂ‖ ≤ (1 + 2 * M) * ε := by
  dsimp only
  let χz := χ z.re
  have hBAv : ‖B z - A z‖ ≤ 2 * ε := by
    rw [show B z - A z = (B z - z) - (A z - z) by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hm (x y : ℂ) (hx : ‖x‖ ≤ ε) (hy : ‖y‖ ≤ ε) :
      ‖(1 - χz) • x + χz • y‖ ≤ ε := by
    calc
      _ ≤ ‖(1 - χz) • x‖ + ‖χz • y‖ := norm_add_le _ _
      _ = (1 - χz) * ‖x‖ + χz * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hχ1),
          Real.norm_of_nonneg hχ0]
      _ ≤ (1 - χz) * ε + χz * ε :=
        add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hχ1))
          (mul_le_mul_of_nonneg_left hy hχ0)
      _ = ε := by ring
  constructor
  · have he : A z + χz • (B z - A z) - z = (1 - χz) • (A z - z) + χz • (B z - z) := by
      simp only [sub_smul, one_smul, smul_sub]
      abel
    rw [he]
    exact hm _ _ hAv hBv
  · let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ
    have hDχ : HasFDerivAt (fun v : ℂ => χ v.re)
        ((deriv χ z.re) • Complex.reCLM) z := by
      have eχ : ContinuousLinearMap.toSpanSingleton ℝ (deriv χ z.re) ∘SL Complex.reCLM =
          (deriv χ z.re) • Complex.reCLM := by
        ext1 u
        change u.re * deriv χ z.re = deriv χ z.re * u.re
        exact mul_comm _ _
      rw [← eχ]
      exact hχ.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt
    have hJ := hA.complexToReal_fderiv.add
      (hDχ.smul (hB.complexToReal_fderiv.sub hA.complexToReal_fderiv))
    change ‖fderiv ℝ (A + (fun v : ℂ => χ v.re) • (B - A)) z - L‖ ≤ _
    rw [hJ.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    have he : ((a • (1 : ℂ →L[ℝ] ℂ) +
          (χz • (b • (1 : ℂ →L[ℝ] ℂ) - a • (1 : ℂ →L[ℝ] ℂ)) +
            ((deriv χ z.re) • Complex.reCLM).smulRight (B z - A z))) - L) u =
          ((1 - χz) • (a - 1) + χz • (b - 1)) * u +
            (deriv χ z.re * u.re) • (B z - A z) := by
      simp [L, χz, Complex.real_smul]
      ring
    simp only [Pi.sub_apply]
    unfold χz at he
    rw [he]
    calc
      _ ≤ ‖((1 - χz) • (a - 1) + χz • (b - 1)) * u‖ +
          ‖(deriv χ z.re * u.re) • (B z - A z)‖ := norm_add_le _ _
      _ ≤ ε * ‖u‖ + (M * ‖u‖) * (2 * ε) := by
        rw [norm_mul, norm_smul, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (hm _ _ ha hb) (norm_nonneg _))
          (mul_le_mul (mul_le_mul hM (Complex.abs_re_le_norm u) (norm_nonneg _) hM0)
            hBAv (norm_nonneg _) (by positivity))
      _ = (1 + 2 * M) * ε * ‖u‖ := by ring


private theorem normalizedFlow_deriv {r : CylinderReturn} {T : CylinderTrajectory}
    {Ψ : ℂ → ℂ} {ε t : ℝ} (hΨ : ComplexCylinderFlow r T Ψ ε)
    (ht : t ∈ T.time.withEnds) {v : ℂ} (hv : v ∈ closedBall (0 : ℂ) 60) :
    HasDerivAt (fun z => normalizeAt r T t (Ψ (imaginaryTime t + z)))
      (deriv Ψ (imaginaryTime t + v) / T.d r t) v := by
  have htime : imaginaryTime t + v ∈ complexTimeDomain T := by
    apply mem_iUnion.mpr
    refine ⟨t, mem_iUnion.mpr ⟨ht, ?_⟩⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.mp hv).trans_lt (by norm_num)
  let hd := (hΨ.1 _ htime).1
  rw [hd.deriv]
  simpa [normalizeAt, Function.comp_def] using
    (((hd.comp v ((hasDerivAt_id v).const_add (imaginaryTime t))).sub_const
      (T.w t)).div_const (T.d r t))

set_option maxHeartbeats 1200000 in
/-- Estimates for the cutoff formula before extending by short returns. -/
theorem cylinderUnitInterpolationEstimate {r : CylinderReturn} {T : CylinderTrajectory}
    {Ψ : ℂ → ℂ} {χ : ℝ → ℝ} {ε t M : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε < 1)
    (hΨ : ComplexCylinderFlow r T Ψ ε)
    (hV : NormalizedCylinderVelocity r T ε) (ht : t ∈ T.time.withEnds)
    {v : ℂ} (hv : ‖v‖ ≤ 30)
    (hχ : HasDerivAt χ (deriv χ v.re) v.re) (hM : ‖deriv χ v.re‖ ≤ M)
    (hχ0 : 0 ≤ χ v.re) (hχ1 : χ v.re ≤ 1) :
    let A := fun u => normalizeAt r T t (Ψ (imaginaryTime t + u))
    let B := fun u => normalizedShortReturn r T t (A (u - 1))
    let J := fun u => A u + χ u.re • (B u - A u)
    ‖J v - v‖ ≤ 3 * ε ∧
      ‖fderiv ℝ J v - ContinuousLinearMap.id ℝ ℂ‖ ≤ (1 + 2 * M) * (3 * ε) := by
  dsimp only
  let A := fun u => normalizeAt r T t (Ψ (imaginaryTime t + u))
  let f := normalizedShortReturn r T t
  let B := fun u => f (A (u - 1))
  let a := fun u => deriv Ψ (imaginaryTime t + u) / T.d r t
  have hv60 : v ∈ closedBall (0 : ℂ) 60 :=
    mem_closedBall_zero_iff.mpr (hv.trans (by norm_num))
  have hv31 : ‖v - 1‖ ≤ 31 := (norm_sub_le _ _).trans (by simp; linarith)
  have hw60 : v - 1 ∈ closedBall (0 : ℂ) 60 :=
    mem_closedBall_zero_iff.mpr (hv31.trans (by norm_num))
  have hA := normalizedFlow_deriv hΨ ht hv60
  obtain ⟨hAv, hAd⟩ := (hΨ.2 t ht).2 v hv60
  obtain ⟨hAw, hAwd⟩ := (hΨ.2 t ht).2 (v - 1) hw60
  change ‖A (v - 1) - (v - 1)‖ ≤ ε at hAw
  have hb100 : A (v - 1) ∈ ball (0 : ℂ) 100 := by
    rw [mem_ball_zero_iff]
    have h := norm_add_le (A (v - 1) - (v - 1)) (v - 1)
    rw [sub_add_cancel] at h
    linarith
  let q := deriv (velocityAt r T t) (A (v - 1))
  have hG := normalizedShortReturn_deriv hV ht hb100
  have hB : HasDerivAt B ((1 + q) * a (v - 1)) v := by
    simpa [B, a, q, f, Function.comp_def] using hG.comp v
      ((normalizedFlow_deriv hΨ ht hw60).comp v ((hasDerivAt_id v).sub_const 1))
  have hVb := (hV t ht).2.2 (A (v - 1)) (ball_subset_closedBall hb100)
  have hBv : ‖B v - v‖ ≤ 3 * ε := by
    have hEq : B v - v = (A (v - 1) - (v - 1)) + (velocityAt r T t (A (v - 1)) - 1) := by
      dsimp [B, f, normalizedShortReturn]
      ring
    rw [hEq]
    exact (norm_add_le _ _).trans (by linarith [hVb.2.1])
  have hBd : ‖(1 + q) * a (v - 1) - 1‖ ≤ 3 * ε := by
    have hq : ‖q‖ ≤ ε := hVb.2.2
    have hEq : (1 + q) * a (v - 1) - 1 =
        (a (v - 1) - 1) + q + q * (a (v - 1) - 1) := by ring
    rw [hEq]
    have hp : ‖q * (a (v - 1) - 1)‖ ≤ ε := by
      rw [norm_mul]
      exact (mul_le_mul hq hAwd (norm_nonneg _) hε).trans
        (by nlinarith [mul_nonneg hε (sub_nonneg.mpr hsmall.le)])
    exact (norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl |>.trans (by linarith))
  have herr : ε ≤ 3 * ε := by linarith
  exact cutoffInterpolationEstimate (A := A) (B := B) (z := v) (a := a v)
    (b := (1 + q) * a (v - 1)) (ε := 3 * ε) (mul_nonneg (by norm_num) hε)
    hχ hM hχ0 hχ1 hA hB (hAv.trans herr) hBv (hAd.trans herr) hBd


private theorem normalizedShortReturn_injOn {r : CylinderReturn} {T : CylinderTrajectory}
    {ε t : ℝ} (hsmall : ε < 1)
    (hV : NormalizedCylinderVelocity r T ε) (ht : t ∈ T.time.withEnds) :
    InjOn (normalizedShortReturn r T t) (ball (0 : ℂ) 100) := by
  intro x hx y hy he
  let V := velocityAt r T t
  have hd (u : ℂ) (hu : u ∈ ball (0 : ℂ) 100) : HasDerivAt V (deriv V u) u :=
    (((hV t ht).2.1 u hu).differentiableAt (isOpen_ball.mem_nhds hu)).hasDerivAt
  have h := (convex_ball (0 : ℂ) 100).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hu => (hd u hu).hasDerivWithinAt)
    (fun u hu => (hV t ht).2.2 u (ball_subset_closedBall hu) |>.2.2) hy hx
  have eq : V x - V y = y - x := by
    change x + V x = y + V y at he
    linear_combination he
  rw [eq, norm_sub_rev y x] at h
  have hzero : ‖x - y‖ = 0 := by
    by_contra hn
    exact (not_lt_of_ge h) (mul_lt_of_lt_one_left (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)) hsmall)
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private theorem normalizedFlow_chart_transition {r : CylinderReturn} {T : CylinderTrajectory}
    {Ψ : ℂ → ℂ} {ε t s : ℝ}
    (hΨ : ComplexCylinderFlow r T Ψ ε) (ht : t ∈ T.time.withEnds)
    (hs : s ∈ T.time.withEnds) (h : dist s t ≤ 60) :
    ‖normalizeAt r T t (T.w s) - (imaginaryTime s - imaginaryTime t)‖ ≤ ε ∧
      ‖T.d r s / T.d r t - 1‖ ≤ ε := by
  let v := imaginaryTime s - imaginaryTime t
  have hv : v ∈ closedBall (0 : ℂ) 60 := by
    rw [mem_closedBall_zero_iff, ← dist_eq_norm, imagTime_dist]
    exact h
  have harg : imaginaryTime t + v = imaginaryTime s := by dsimp [v]; ring
  have hf := (hΨ.2 t ht).2 v hv
  rw [harg] at hf
  have htime : imaginaryTime s ∈ complexTimeDomain T :=
    mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨hs, mem_ball_self (by norm_num)⟩⟩
  have he := (hΨ.1 _ htime).1.deriv
  rw [(hΨ.2 s hs).1] at he
  exact ⟨by simpa only [(hΨ.2 s hs).1] using hf.1, by simpa only [he, RtCylDataSpec.CylinderTrajectory.d] using hf.2⟩


/-- Uniform estimates for a bounded number of holomorphic steps close to a
translation. The hypothesis on the starting point leaves space for every step. -/
theorem finiteTranslationSteps {g : ℂ → ℂ} {b : ℂ} {ε : ℝ}
    (hb : ‖b‖ ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (hg : ∀ x ∈ ball (0 : ℂ) 65, DifferentiableAt ℂ g x ∧
      ‖g x - (x + b)‖ ≤ ε ∧ ‖deriv g x - 1‖ ≤ 2 * ε)
    (n : ℕ) (x : ℂ) (hx : ‖x‖ + 2 * n < 65) :
    ‖(g^[n]) x‖ ≤ ‖x‖ + 2 * n ∧
      ‖(g^[n]) x - (x + n * b)‖ ≤ n * ε ∧
      DifferentiableAt ℂ (g^[n]) x ∧
      ‖deriv (g^[n]) x - 1‖ ≤ 2 * (3 : ℝ)^n * ε := by
  induction n with
  | zero => simp [hε]
  | succ n ih =>
    have hxc : ‖x‖ + 2 * n < 65 := by push_cast at hx; linarith
    obtain ⟨hy, hv, hd, hdε⟩ := ih hxc
    let y := (g^[n]) x
    have hym : y ∈ ball (0 : ℂ) 65 := mem_ball_zero_iff.mpr (hy.trans_lt hxc)
    obtain ⟨hgd, hgv, hge⟩ := hg _ hym
    have he : ‖g y‖ ≤ ‖y‖ + 2 := by
      have h1 := norm_add_le (g y - (y + b)) (y + b)
      rw [sub_add_cancel] at h1
      linarith [norm_add_le y b]
    have hdiff := (hgd.hasDerivAt.comp x hd.hasDerivAt)
    rw [Function.iterate_succ']
    refine ⟨?_, ?_, hdiff.differentiableAt, ?_⟩
    · change ‖g y‖ ≤ ‖x‖ + 2 * (↑(n + 1) : ℝ)
      change ‖y‖ ≤ ‖x‖ + 2 * ↑n at hy
      push_cast
      linarith
    · change ‖g y - (x + ↑(n + 1) * b)‖ ≤ ↑(n + 1) * ε
      have heq : g y - (x + ↑(n + 1) * b) =
          (g y - (y + b)) + (y - (x + ↑n * b)) := by push_cast; ring
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      push_cast
      linarith
    · rw [hdiff.deriv, pow_succ]
      have heq : deriv g y * deriv (g^[n]) x - 1 =
          deriv g y * (deriv (g^[n]) x - 1) + (deriv g y - 1) := by ring
      rw [heq]
      have hg2 : ‖deriv g y‖ ≤ 2 := by
        have h2 := norm_add_le (deriv g y - 1) 1
        simp only [sub_add_cancel, norm_one] at h2
        linarith
      have h3 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
      calc
        _ ≤ ‖deriv g y * (deriv (g^[n]) x - 1)‖ + ‖deriv g y - 1‖ := norm_add_le _ _
        _ ≤ 2 * (2 * 3 ^ n * ε) + 2 * ε := by
          rw [norm_mul]
          exact add_le_add (mul_le_mul hg2 hdε (norm_nonneg _) (by norm_num)) hge
        _ ≤ 2 * (3 ^ n * 3) * ε := by nlinarith [mul_nonneg (sub_nonneg.mpr h3) hε]


private theorem choose_interpolation_height {T : CylinderTrajectory}
    (h0 : 0 ∈ T.time.interior) {z : ℂ} (hz : z ∈ T.time.strip 16) :
    ∃ t ∈ T.time.withEnds, |z.im - t| < 16 := by
  by_cases hlo : T.time.lower ≤ (z.im : EReal)
  · by_cases hhi : (z.im : EReal) ≤ T.time.upper
    · exact ⟨z.im, ⟨hlo, hhi⟩, by norm_num⟩
    · have h1 : T.time.upper ≠ ⊤ := fun h => hhi (h ▸ le_top)
      have h2 : T.time.upper ≠ ⊥ := ne_bot_of_gt h0.2
      let t := T.time.upper.toReal
      have he : (t : EReal) = T.time.upper := EReal.coe_toReal h1 h2
      have hle : t ≤ z.im := EReal.coe_le_coe_iff.mp (he ▸ (lt_of_not_ge hhi).le)
      have hh : z.im - 16 < t := EReal.coe_lt_coe_iff.mp (he ▸ hz.2)
      exact ⟨t, ⟨by rw [he]; exact h0.1.le.trans h0.2.le, he.le⟩,
        by rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith⟩
  · have h1 : T.time.lower ≠ ⊤ := ne_top_of_lt h0.1
    have h2 : T.time.lower ≠ ⊥ := fun h => hlo (h ▸ bot_le)
    let t := T.time.lower.toReal
    have he : (t : EReal) = T.time.lower := EReal.coe_toReal h1 h2
    have hle : z.im ≤ t := EReal.coe_le_coe_iff.mp (he ▸ (lt_of_not_ge hlo).le)
    have hh : t < z.im + 16 := EReal.coe_lt_coe_iff.mp (he ▸ hz.1)
    exact ⟨t, ⟨he.ge, by rw [he]; exact h0.1.le.trans h0.2.le⟩,
      by rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith⟩

/-- A small real differential error controls both orientation and dilatation. -/
theorem planeDilatation_of_differential_error {F : ℂ → ℂ} {z : ℂ} {ε : ℝ}
    (hε : ε < 1 / 2) (h : ‖fderiv ℝ F z - ContinuousLinearMap.id ℝ ℂ‖ ≤ ε) :
    ‖QcSpec.planeDbar F z‖ < ‖QcSpec.planeDz F z‖ ∧
      ‖QcSpec.planeDbar F z / QcSpec.planeDz F z‖ ≤ 2 * ε := by
  let L := fderiv ℝ F z
  have hv (v : ℂ) : ‖L v - v‖ ≤ ε * ‖v‖ :=
    ((L - ContinuousLinearMap.id ℝ ℂ).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have h1 : ‖L 1 - 1‖ ≤ ε := by simpa using hv 1
  have hI : ‖Complex.I * (L Complex.I - Complex.I)‖ ≤ ε := by
    simpa [norm_mul] using hv Complex.I
  have hbar : ‖QcSpec.planeDbar F z‖ ≤ ε := by
    have he : L 1 + Complex.I * L Complex.I =
        (L 1 - 1) + Complex.I * (L Complex.I - Complex.I) := by
      have h := Complex.I_mul_I
      linear_combination h
    change ‖(L 1 + Complex.I * L Complex.I) / 2‖ ≤ ε
    rw [he, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith [norm_add_le (L 1 - 1) (Complex.I * (L Complex.I - Complex.I))]
  have hz1 : ‖QcSpec.planeDz F z - 1‖ ≤ ε := by
    have he : (L 1 - Complex.I * L Complex.I) / 2 - 1 =
        ((L 1 - 1) - Complex.I * (L Complex.I - Complex.I)) / 2 := by
      have h := Complex.I_mul_I
      linear_combination -h / 2
    change ‖(L 1 - Complex.I * L Complex.I) / 2 - 1‖ ≤ ε
    rw [he, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith [norm_sub_le (L 1 - 1) (Complex.I * (L Complex.I - Complex.I))]
  let D := QcSpec.planeDz F z
  have hDz : 1 - ε ≤ ‖D‖ := by
    have h := norm_add_le D (1 - D)
    rw [show D + (1 - D) = 1 by ring, norm_one, norm_sub_rev] at h
    change ‖D - 1‖ ≤ ε at hz1
    linarith
  have hpos : 0 < ‖D‖ := by linarith
  exact ⟨by linarith, by
    rw [norm_div, div_le_iff₀ hpos]
    have : 0 ≤ ε := (norm_nonneg _).trans hbar
    nlinarith [mul_nonneg this (show 0 ≤ 2 * ‖D‖ - 1 by linarith)]⟩


private def signedReturnSteps (f inv : ℂ → ℂ) (j : ℤ) : ℂ → ℂ :=
  if 0 ≤ j then f^[j.toNat] else inv^[(-j).toNat]

private theorem signedReturnSteps_at_zero (f inv : ℂ → ℂ) :
    signedReturnSteps f inv 0 = id := by simp [signedReturnSteps]

private theorem signedReturnSteps_value {f inv : ℂ → ℂ} {ε : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε ≤ 1 / 2)
    (hf : ∀ z ∈ ball (0 : ℂ) 65, DifferentiableAt ℂ f z ∧
      ‖f z - (z + 1)‖ ≤ ε ∧ ‖deriv f z - 1‖ ≤ 2 * ε)
    (hi : ∀ z ∈ ball (0 : ℂ) 65, DifferentiableAt ℂ inv z ∧
      ‖inv z - (z - 1)‖ ≤ ε ∧ ‖deriv inv z - 1‖ ≤ 2 * ε)
    (j : ℤ) (z : ℂ) (hz : ‖z‖ + 2 * j.natAbs < 65) :
    ‖signedReturnSteps f inv j z - (z + j)‖ ≤ j.natAbs * ε ∧
      DifferentiableAt ℂ (signedReturnSteps f inv j) z ∧
      ‖deriv (signedReturnSteps f inv j) z - 1‖ ≤ 2 * (3 : ℝ) ^ j.natAbs * ε := by
  by_cases hj : 0 ≤ j
  · have he : j.toNat = j.natAbs := by omega
    have hcast : (j.natAbs : ℂ) = (j : ℂ) := by
      rw [← Int.cast_natCast]
      exact congrArg (fun u : ℤ => (u : ℂ)) (show (j.natAbs : ℤ) = j by omega)
    obtain ⟨_, hval, hd, hder⟩ :=
      finiteTranslationSteps (b := 1) (by simp) hε hsmall hf j.natAbs z hz
    simp only [signedReturnSteps, ite_eq_left hj, he]
    simpa only [hcast, mul_one] using And.intro hval (And.intro hd hder)
  · have hn : 0 ≤ -j := neg_nonneg.mpr (le_of_not_ge hj)
    have he : (-j).toNat = j.natAbs := by omega
    have hcast : (j.natAbs : ℂ) = -(j : ℂ) := by
      rw [← Int.cast_natCast, ← Int.cast_neg]
      exact congrArg (fun u : ℤ => (u : ℂ)) (show (j.natAbs : ℤ) = -j by omega)
    have hi' : ∀ z ∈ ball (0 : ℂ) 65, DifferentiableAt ℂ inv z ∧
        ‖inv z - (z + -1)‖ ≤ ε ∧ ‖deriv inv z - 1‖ ≤ 2 * ε := by
      simpa only [← sub_eq_add_neg] using hi
    obtain ⟨_, hval, hd, hder⟩ :=
      finiteTranslationSteps (b := -1) (by simp) hε hsmall hi' j.natAbs z hz
    simp only [signedReturnSteps, ite_eq_right hj, he]
    simpa only [hcast, neg_mul, mul_neg, mul_one, neg_neg] using And.intro hval (And.intro hd hder)

private theorem signedReturnSteps_step {f inv : ℂ → ℂ} {z : ℂ} {j : ℤ}
    (h : j < 0 → f (inv ((inv^[(-j - 1).toNat]) z)) = (inv^[(-j - 1).toNat]) z) :
    f (signedReturnSteps f inv j z) = signedReturnSteps f inv (j + 1) z := by
  by_cases hj : 0 ≤ j
  · have h1 : 0 ≤ j + 1 := by omega
    have hn : (j + 1).toNat = j.toNat + 1 := by omega
    simp [signedReturnSteps, hj, h1, hn, Function.iterate_succ_apply']
  · have hm : (-j).toNat = (-j - 1).toNat + 1 := by omega
    by_cases h1 : 0 ≤ j + 1
    · have he : j = -1 := by omega
      subst j
      simpa [signedReturnSteps] using h (by norm_num)
    · have he : (-(j + 1)).toNat = (-j - 1).toNat := by omega
      simp only [signedReturnSteps, ite_eq_right hj, ite_eq_right h1, hm, he,
        Function.iterate_succ_apply']
      exact h (lt_of_not_ge hj)


private def normalizedInterpolationBase (r : CylinderReturn) (T : CylinderTrajectory)
    (Ψ : ℂ → ℂ) (χ : ℝ → ℝ) (t : ℝ) (v : ℂ) : ℂ :=
  let A := fun u => normalizeAt r T t (Ψ (imaginaryTime t + u))
  A v + χ v.re • (normalizedShortReturn r T t (A (v - 1)) - A v)

private theorem signedShortReturns {r : CylinderReturn} {T : CylinderTrajectory}
    {ε t : ℝ} (hε : 0 ≤ ε) (hsmall : ε < 1 / 10)
    (hV : NormalizedCylinderVelocity r T ε) (ht : t ∈ T.time.withEnds) :
    ∃ S : ℤ → ℂ → ℂ,
      S 0 = id ∧ ∀ (j : ℤ) (u : ℂ), ‖u‖ + 2 * j.natAbs < 63 →
        (‖S j u - (u + j)‖ ≤ j.natAbs * ε ∧
          DifferentiableAt ℂ (S j) u ∧
          ‖deriv (S j) u - 1‖ ≤ 2 * 3 ^ j.natAbs * ε) ∧
        normalizedShortReturn r T t (S j u) = S (j + 1) u := by
  let f := normalizedShortReturn r T t
  obtain ⟨inv, _, hI⟩ := normalizedShortReturnInverse hε hsmall hV ht
  have hG : ∀ z ∈ ball (0 : ℂ) 65, DifferentiableAt ℂ f z ∧
      ‖f z - (z + 1)‖ ≤ ε ∧ ‖deriv f z - 1‖ ≤ 2 * ε := by
    intro z hz
    have hh : z ∈ ball (0 : ℂ) 100 := ball_subset_ball (by norm_num) hz
    have hd := normalizedShortReturn_deriv hV ht hh
    have hb := (hV t ht).2.2 z (ball_subset_closedBall hh)
    refine ⟨hd.differentiableAt, ?_, ?_⟩
    · have he : f z - (z + 1) = velocityAt r T t z - 1 := by dsimp [f, normalizedShortReturn]; ring
      rw [he]
      exact hb.2.1
    · rw [hd.deriv, add_sub_cancel_left]
      exact hb.2.2.trans (by linarith)
  have hbin (z : ℂ) (hz : z ∈ ball (0 : ℂ) 65) : z ∈ ball (1 : ℂ) 70 := by
    rw [mem_ball, dist_eq_norm]
    have hh := mem_ball_zero_iff.mp hz
    linarith [norm_sub_le z 1, norm_one (α := ℂ)]
  have hGi : ∀ z ∈ ball (0 : ℂ) 65, DifferentiableAt ℂ inv z ∧
      ‖inv z - (z - 1)‖ ≤ ε ∧ ‖deriv inv z - 1‖ ≤ 2 * ε := by
    intro z hz
    exact (hI z (hbin z hz)).2.2
  refine ⟨signedReturnSteps f inv, signedReturnSteps_at_zero f inv, fun j u hu => ?_⟩
  have heps : ε ≤ 1 / 2 := by linarith
  refine ⟨signedReturnSteps_value hε heps hG hGi j u (hu.trans (by norm_num)), ?_⟩
  apply signedReturnSteps_step
  intro hj
  let n := (-j - 1).toNat
  have hn : n ≤ j.natAbs := by dsimp [n]; omega
  have hh : ‖u‖ + 2 * (n : ℝ) < 65 := by
    have hc : (n : ℝ) ≤ j.natAbs := by exact_mod_cast hn
    linarith
  have hGs : ∀ z ∈ ball (0 : ℂ) 65, DifferentiableAt ℂ inv z ∧
      ‖inv z - (z + -1)‖ ≤ ε ∧ ‖deriv inv z - 1‖ ≤ 2 * ε := by
    simpa only [← sub_eq_add_neg] using hGi
  have hk := (finiteTranslationSteps (b := -1) (by simp) hε heps hGs n u hh).1
  exact (hI _ (hbin _ (mem_ball_zero_iff.mpr (hk.trans_lt hh)))).2.1


private theorem integerOrbit_eq {X : Type*} {F : X → X} {U : Set X}
    {A B : ℤ → X} {a b m : ℤ} (ha : a ≤ m) (hb : m ≤ b)
    (hF : InjOn F U)
    (hA : ∀ n ∈ Icc a b, A n ∈ U) (hB : ∀ n ∈ Icc a b, B n ∈ U)
    (hFA : ∀ n ∈ Ico a b, F (A n) = A (n + 1))
    (hFB : ∀ n ∈ Ico a b, F (B n) = B (n + 1))
    (hm : A m = B m) : EqOn A B (Icc a b) := by
  have forward : ∀ n : ℕ, m + (n : ℤ) ≤ b → A (m + n) = B (m + n) := by
    intro n
    induction n with
    | zero => intro _; simpa using hm
    | succ n ih =>
      intro h
      have hn : m + (n : ℤ) ∈ Ico a b := ⟨by omega, by omega⟩
      have hE := congrArg F (ih (by omega))
      rw [hFA _ hn, hFB _ hn] at hE
      simpa only [Nat.cast_succ, add_assoc] using hE
  have backward : ∀ n : ℕ, a ≤ m - (n : ℤ) → A (m - n) = B (m - n) := by
    intro n
    induction n with
    | zero => intro _; simpa using hm
    | succ n ih =>
      intro hn
      have hI : m - ((n + 1 : ℕ) : ℤ) ∈ Ico a b := ⟨hn, by omega⟩
      apply hF (hA _ ⟨hn, hI.2.le⟩) (hB _ ⟨hn, hI.2.le⟩)
      rw [hFA _ hI, hFB _ hI]
      rw [show m - ((n + 1 : ℕ) : ℤ) + 1 = m - n by omega]
      exact ih (by omega)
  intro n hn
  by_cases h : m ≤ n
  · let k := (n - m).toNat
    have hk : m + (k : ℤ) = n := by dsimp [k]; omega
    exact hk ▸ forward k (hk ▸ hn.2)
  · let k := (m - n).toNat
    have hk : m - (k : ℤ) = n := by dsimp [k]; omega
    exact hk ▸ backward k (hk ▸ hn.1)

private def chartAt (T : CylinderTrajectory) (r : CylinderReturn) (t : ℝ) (v : ℂ) : ℂ :=
  T.w t + T.d r t * v

private theorem normalizeAt_chartAt {r : CylinderReturn} {T : CylinderTrajectory}
    {t : ℝ} (hd : T.d r t ≠ 0) (v : ℂ) :
    normalizeAt r T t (chartAt T r t v) = v := by
  simp [normalizeAt, chartAt, hd, mul_div_cancel_left₀]

private theorem chartAt_normalizeAt {r : CylinderReturn} {T : CylinderTrajectory}
    {t : ℝ} (hd : T.d r t ≠ 0) (z : ℂ) :
    chartAt T r t (normalizeAt r T t z) = z := by
  dsimp [normalizeAt, chartAt]
  rw [mul_comm (T.d r t), div_mul_cancel₀ _ hd, add_sub_cancel]

private theorem chartAt_return {r : CylinderReturn} {T : CylinderTrajectory}
    {t : ℝ} (hd : T.d r t ≠ 0) (v : ℂ) :
    chartAt T r t (normalizedShortReturn r T t v) =
      r.finiteIterate r.k (chartAt T r t v) := by
  rw [normalizedShortReturn_eq hd]
  exact chartAt_normalizeAt hd _

private theorem return_injOn_chart {r : CylinderReturn} {T : CylinderTrajectory}
    {t ε : ℝ} (hε : ε < 1) (hV : NormalizedCylinderVelocity r T ε)
    (ht : t ∈ T.time.withEnds) :
    InjOn (r.finiteIterate r.k) (normalizeAt r T t ⁻¹' ball (0 : ℂ) 100) := by
  have hd := (hV t ht).1
  intro z hz w hw heq
  have he : normalizedShortReturn r T t (normalizeAt r T t z) =
      normalizedShortReturn r T t (normalizeAt r T t w) := by
    have hg : ∀ p : ℂ, normalizedShortReturn r T t (normalizeAt r T t p) =
        normalizeAt r T t (r.finiteIterate r.k p) := by
      intro p
      rw [← chartAt_normalizeAt hd p] -- compare using the affine chart formula
      rw [normalizeAt_chartAt hd, normalizedShortReturn_eq hd]
      rfl
    rw [hg, hg, heq]
  rw [← chartAt_normalizeAt hd z, ← chartAt_normalizeAt hd w,
    normalizedShortReturn_injOn hε hV ht hz hw he]


private theorem nearIdentity_postcompose {B Q : ℂ → ℂ} {v q : ℂ} {A D ε : ℝ}
    (hsmall : D * ε ≤ 1)
    (hB : DifferentiableAt ℝ B v)
    (hQ : HasDerivAt Q q (B v))
    (hdB : ‖fderiv ℝ B v - ContinuousLinearMap.id ℝ ℂ‖ ≤ A * ε)
    (hdQ : ‖q - 1‖ ≤ D * ε) :
    ‖fderiv ℝ (Q ∘ B) v - ContinuousLinearMap.id ℝ ℂ‖ ≤ (2 * A + D) * ε := by
  let L : ℂ →L[ℝ] ℂ := fderiv ℝ B v
  let I : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ
  have hh := hQ.complexToReal_fderiv.comp v hB.hasFDerivAt
  have he : (q • (1 : ℂ →L[ℝ] ℂ)) ∘SL L - I = q • (L - I) + (q - 1) • I := by
    ext u
    simp [I, smul_eq_mul]
    ring
  rw [hh.fderiv, he]
  have hq : ‖q‖ ≤ 2 := by
    have h := norm_add_le (q - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at h
    linarith
  have hL : ‖L - I‖ ≤ A * ε := hdB
  calc
    _ ≤ ‖q • (L - I)‖ + ‖(q - 1) • I‖ := norm_add_le _ _
    _ = ‖q‖ * ‖L - I‖ + ‖q - 1‖ := by simp [I, norm_smul]
    _ ≤ 2 * (A * ε) + D * ε := by
      exact add_le_add (mul_le_mul hq hL (norm_nonneg _) (by norm_num)) hdQ
    _ = (2 * A + D) * ε := by ring

private theorem normalizedInterpolationBase_diff {r : CylinderReturn} {T : CylinderTrajectory}
    {Ψ : ℂ → ℂ} {χ : ℝ → ℝ} {ε t : ℝ}
    (_hε : 0 ≤ ε) (hsmall : ε < 1)
    (hΨ : ComplexCylinderFlow r T Ψ ε)
    (hV : NormalizedCylinderVelocity r T ε) (ht : t ∈ T.time.withEnds)
    (hχ : InterpolationCutoff χ) {v : ℂ} (hv : ‖v‖ < 30) :
    ContDiffAt ℝ ∞ (normalizedInterpolationBase r T Ψ χ t) v := by
  let A := fun u => normalizeAt r T t (Ψ (imaginaryTime t + u))
  have ha (u : ℂ) (hu : ‖u‖ < 60) : DifferentiableAt ℂ A u :=
    (normalizedFlow_deriv hΨ ht (mem_closedBall_zero_iff.mpr hu.le)).differentiableAt
  have hA : AnalyticAt ℂ A v :=
    DifferentiableOn.analyticAt (s := ball 0 60) (fun u hu =>
      (ha u (mem_ball_zero_iff.mp hu)).differentiableWithinAt) (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.mpr (hv.trans (by norm_num))))
  have hAv : A (v - 1) ∈ ball (0 : ℂ) 100 := by
    have h1 : ‖v - 1‖ ≤ 31 := (norm_sub_le _ _).trans (by simp; linarith)
    have h2 : v - 1 ∈ closedBall (0 : ℂ) 60 :=
      mem_closedBall_zero_iff.mpr (h1.trans (by norm_num))
    have hb := (hΨ.2 t ht).2 (v - 1) h2 |>.1
    change ‖A (v - 1) - (v - 1)‖ ≤ ε at hb
    have h := norm_add_le (A (v - 1) - (v - 1)) (v - 1)
    rw [sub_add_cancel] at h
    exact mem_ball_zero_iff.mpr (by linarith)
  let f := normalizedShortReturn r T t
  have han : AnalyticAt ℂ f (A (v - 1)) :=
    DifferentiableOn.analyticAt (s := ball 0 100) (fun _ hu =>
      (normalizedShortReturn_deriv hV ht hu).differentiableAt.differentiableWithinAt)
      (isOpen_ball.mem_nhds hAv)
  have hB : AnalyticAt ℂ (fun u => f (A (u - 1))) v := by
    have hao : AnalyticAt ℂ A (v - 1) :=
      DifferentiableOn.analyticAt (s := ball 0 60) (fun u hu =>
        (ha u (mem_ball_zero_iff.mp hu)).differentiableWithinAt)
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
          ((norm_sub_le _ _).trans_lt (by simp; linarith))))
    have hsub : AnalyticAt ℂ (fun u : ℂ => u - 1) v :=
      (analyticAt_id : AnalyticAt ℂ id v).sub analyticAt_const
    have hm : AnalyticAt ℂ (fun u => A (u - 1)) v := AnalyticAt.comp (f := fun u : ℂ => u - 1) (x := v) hao hsub
    exact AnalyticAt.comp (f := fun u : ℂ => A (u - 1)) (x := v) han hm
  have hχ' : ContDiffAt ℝ ∞ (fun u : ℂ => χ u.re) v :=
    hχ.1.contDiffAt.comp v Complex.reCLM.contDiff.contDiffAt
  exact hA.restrictScalars.contDiffAt.add
    (hχ'.smul (hB.restrictScalars.contDiffAt.sub hA.restrictScalars.contDiffAt))


private def interpolationPiece (_T : CylinderTrajectory) (t : ℝ) (j : ℤ) : Set ℂ :=
  {z | |z.im - t| < 16 ∧ (j : ℝ) - 1 / 4 < z.re ∧ z.re < (j : ℝ) + 5 / 4}

private theorem isOpen_interpolationPiece (T : CylinderTrajectory) (t : ℝ) (j : ℤ) :
    IsOpen (interpolationPiece T t j) :=
  (isOpen_lt ((Complex.continuous_im.sub continuous_const).abs) continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))

private theorem interpolationPiece_norm {T : CylinderTrajectory} {t : ℝ} {j : ℤ} {z : ℂ}
    (hz : z ∈ interpolationPiece T t j) :
    ‖z - imaginaryTime t - (j : ℂ)‖ < 18 := by
  have hre : |(z - imaginaryTime t - (j : ℂ)).re| < 5 / 4 := by
    rw [abs_lt]
    simp only [Complex.sub_re, imaginaryTime, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
      Complex.intCast_re]
    exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have him : |(z - imaginaryTime t - (j : ℂ)).im| < 16 := by
    simpa [imaginaryTime, Complex.mul_im] using hz.1
  exact (Complex.norm_le_abs_re_add_abs_im _).trans_lt (by linarith)

private theorem normalizedBase_value {r : CylinderReturn} {T : CylinderTrajectory}
    {Ψ : ℂ → ℂ} {χ : ℝ → ℝ} {ε t : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε < 1 / 10) (hV : NormalizedCylinderVelocity r T ε)
    (hΨ : ComplexCylinderFlow r T Ψ ε) (hχ : InterpolationCutoff χ)
    (ht : t ∈ T.time.withEnds) {v : ℂ} (hv : ‖v‖ < 18) :
    ‖normalizedInterpolationBase r T Ψ χ t v - v‖ ≤ 3 * ε ∧
      ‖normalizedInterpolationBase r T Ψ χ t v‖ < 19 := by
  have hχd : HasDerivAt χ (deriv χ v.re) v.re :=
    (hχ.1.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0) v.re).hasDerivAt
  have hv' : ‖v‖ ≤ 30 := by linarith
  have hfirst : ‖normalizedInterpolationBase r T Ψ χ t v - v‖ ≤ 3 * ε :=
    (cylinderUnitInterpolationEstimate hε (by linarith) hΨ hV ht hv' hχd le_rfl
      (hχ.2.1 v.re).1 (hχ.2.1 v.re).2).1
  have hn := norm_add_le (normalizedInterpolationBase r T Ψ χ t v - v) v
  rw [sub_add_cancel] at hn
  exact ⟨hfirst, by linarith⟩

private theorem normalizedBase_physical {r : CylinderReturn} {T : CylinderTrajectory}
    {Ψ : ℂ → ℂ} {χ : ℝ → ℝ} {t : ℝ}
    (hd : T.d r t ≠ 0) (v : ℂ) :
    chartAt T r t (normalizedInterpolationBase r T Ψ χ t v) =
      Ψ (imaginaryTime t + v) + (χ v.re : ℂ) *
        (r.finiteIterate r.k (Ψ (imaginaryTime t + v - 1)) - Ψ (imaginaryTime t + v)) := by
  let A := fun u => normalizeAt r T t (Ψ (imaginaryTime t + u))
  have h1 : chartAt T r t (A v) = Ψ (imaginaryTime t + v) := chartAt_normalizeAt hd _
  have h2 : chartAt T r t (normalizedShortReturn r T t (A (v - 1))) =
      r.finiteIterate r.k (Ψ (imaginaryTime t + v - 1)) := by
    rw [chartAt_return hd, show chartAt T r t (A (v - 1)) =
      Ψ (imaginaryTime t + (v - 1)) from chartAt_normalizeAt hd _]
    congr 2
    ring
  change chartAt T r t (A v + χ v.re • (normalizedShortReturn r T t (A (v - 1)) - A v)) = _
  rw [← h1, ← h2]
  simp only [chartAt, Complex.real_smul]
  ring


private theorem norm_chart_change {r : CylinderReturn} {T : CylinderTrajectory}
    {Ψ : ℂ → ℂ} {ε t s : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε < 1 / 10)
    (hΨ : ComplexCylinderFlow r T Ψ ε)
    (hV : NormalizedCylinderVelocity r T ε)
    (ht : t ∈ T.time.withEnds) (hs : s ∈ T.time.withEnds)
    (h : dist s t ≤ 32) {u : ℂ} (hu : ‖u‖ ≤ 40) :
    normalizeAt r T t (chartAt T r s u) ∈ ball (0 : ℂ) 100 := by
  obtain ⟨hpos, hscale⟩ := normalizedFlow_chart_transition hΨ ht hs
    (h.trans (by norm_num))
  have h1 : ‖normalizeAt r T t (T.w s)‖ ≤ 32 + ε := by
    have hN := norm_add_le (normalizeAt r T t (T.w s) -
      (imaginaryTime s - imaginaryTime t)) (imaginaryTime s - imaginaryTime t)
    rw [sub_add_cancel, show ‖imaginaryTime s - imaginaryTime t‖ = dist s t by rw [← dist_eq_norm, imagTime_dist]] at hN
    linarith
  have h2 : ‖T.d r s / T.d r t‖ ≤ 1 + ε := by
    have hN := norm_add_le (T.d r s / T.d r t - 1) 1
    rw [sub_add_cancel, norm_one] at hN
    linarith
  have he : normalizeAt r T t (chartAt T r s u) =
      normalizeAt r T t (T.w s) + (T.d r s / T.d r t) * u := by
    dsimp [chartAt, normalizeAt]
    field_simp [(hV t ht).1]
    ring
  rw [mem_ball_zero_iff, he]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_mul]
  have h3 := mul_le_mul h2 hu (norm_nonneg _) (show 0 ≤ 1 + ε by positivity)
  nlinarith

private theorem intCast_norm_le_eighteen {j : ℤ} (hj : j.natAbs ≤ 18) :
    ‖(j : ℂ)‖ ≤ 18 := by
  rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast hj

private theorem localOrbit_bounds {r : CylinderReturn} {T : CylinderTrajectory}
    {Ψ : ℂ → ℂ} {χ : ℝ → ℝ} {ε t : ℝ} (hε : 0 ≤ ε) (hsmall : ε < 1 / 10)
    (hV : NormalizedCylinderVelocity r T ε) (hΨ : ComplexCylinderFlow r T Ψ ε)
    (hχ : InterpolationCutoff χ) (ht : t ∈ T.time.withEnds)
    {S : ℤ → ℂ → ℂ}
    (hS : ∀ (j : ℤ) (u : ℂ), ‖u‖ + 2 * j.natAbs < 63 →
      (‖S j u - (u + j)‖ ≤ j.natAbs * ε ∧ DifferentiableAt ℂ (S j) u ∧
        ‖deriv (S j) u - 1‖ ≤ 2 * 3 ^ j.natAbs * ε) ∧
      normalizedShortReturn r T t (S j u) = S (j + 1) u)
    {v : ℂ} (hv : ‖v‖ < 18) {j : ℤ} (hj : j.natAbs ≤ 18) :
    let x := normalizedInterpolationBase r T Ψ χ t v
    ‖S j x‖ ≤ 40 ∧
      ‖S j x - (v + j)‖ ≤ 21 * ε ∧
      DifferentiableAt ℂ (S j) x ∧ ‖deriv (S j) x - 1‖ ≤ 2 * 3 ^ j.natAbs * ε ∧
      normalizedShortReturn r T t (S j x) = S (j + 1) x := by
  dsimp only
  let x := normalizedInterpolationBase r T Ψ χ t v
  have hx := normalizedBase_value hε hsmall hV hΨ hχ ht hv
  have hc : (j.natAbs : ℝ) ≤ 18 := by exact_mod_cast hj
  obtain ⟨⟨hpos, hdiff, hder⟩, hstep⟩ := hS j x (by linarith [hx.2])
  refine ⟨?_, ?_, hdiff, hder, hstep⟩
  · have hN := norm_add_le (S j x - (x + j)) (x + j)
    rw [sub_add_cancel] at hN
    have hM := norm_add_le x (j : ℂ)
    nlinarith [intCast_norm_le_eighteen hj, mul_le_mul_of_nonneg_right hc hε, hx.2]
  · rw [show S j x - (v + j) = (S j x - (x + j)) + (x - v) by ring]
    exact (norm_add_le _ _).trans (by linarith [mul_le_mul_of_nonneg_right hc hε, hx.1])


private structure InterpolationOrbit (r : CylinderReturn) (T : CylinderTrajectory)
    (Ψ : ℂ → ℂ) (χ : ℝ → ℝ) (ε M : ℝ) where
  run : T.time.withEnds → ℤ → ℂ → ℂ
  initial : ∀ (t : T.time.withEnds) (z : ℂ), run t 0 z =
    Ψ z + (χ z.re : ℂ) * (r.finiteIterate r.k (Ψ (z - 1)) - Ψ z)
  bound : ∀ (t : T.time.withEnds) (j : ℤ) (z : ℂ), j.natAbs ≤ 18 → ‖z - imaginaryTime t‖ < 18 →
    ‖normalizeAt r T t (run t j z)‖ ≤ 40
  finite : ∀ (t : T.time.withEnds) (j : ℤ) (z : ℂ), j.natAbs ≤ 18 → ‖z - imaginaryTime t‖ < 18 →
    r.iterate r.k (run t j z) ∈ finiteChart.source
  step : ∀ (t : T.time.withEnds) (j : ℤ) (z : ℂ), j.natAbs ≤ 18 → ‖z - imaginaryTime t‖ < 18 →
    r.finiteIterate r.k (run t j z) = run t (j + 1) z
  smooth : ∀ (t : T.time.withEnds) (j : ℤ) (z : ℂ), j.natAbs ≤ 18 → ‖z - imaginaryTime t‖ < 18 → ContDiffAt ℝ ∞ (run t j) z
  estimate : ∀ (t : T.time.withEnds) (j : ℤ) (v : ℂ), j.natAbs ≤ 18 → ‖v‖ < 18 →
    let Q := fun u => normalizeAt r T t (run t j (imaginaryTime t + u))
    ‖Q v - (v + j)‖ ≤ 21 * ε ∧
      ‖fderiv ℝ Q v - ContinuousLinearMap.id ℝ ℂ‖ ≤
        (6 * (1 + 2 * M) + 2 * 3 ^ (18 : ℕ)) * ε

set_option maxHeartbeats 650000 in
private theorem makeInterpolationOrbit {r : CylinderReturn} {T : CylinderTrajectory}
    {Ψ : ℂ → ℂ} {χ : ℝ → ℝ} {ε M : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε < 1 / 10) (hp : (2 * 3 ^ (18 : ℕ)) * ε ≤ 1)
    (hV : NormalizedCylinderVelocity r T ε) (hΨ : ComplexCylinderFlow r T Ψ ε)
    (hχ : InterpolationCutoff χ)
    (hM : ∀ x ∈ Icc (-18 : ℝ) 18, ‖deriv χ x‖ ≤ M) :
    Nonempty (InterpolationOrbit r T Ψ χ ε M) := by
  classical
  choose S hS0 hS using fun t : T.time.withEnds => signedShortReturns hε hsmall hV t.2
  let J0 := fun t : T.time.withEnds => normalizedInterpolationBase r T Ψ χ t
  let N := fun (t : T.time.withEnds) (j : ℤ) (u : ℂ) => S t j (J0 t u)
  let run := fun (t : T.time.withEnds) (j : ℤ) (z : ℂ) =>
    chartAt T r t (N t j (z - imaginaryTime t))
  have hd (t : T.time.withEnds) := (hV t t.2).1
  have hprop (t : T.time.withEnds) (j : ℤ) {v : ℂ} (hj : j.natAbs ≤ 18) (hv : ‖v‖ < 18) :=
    localOrbit_bounds hε hsmall hV hΨ hχ t.2 (hS t) hv hj
  have hBdiff (t : T.time.withEnds) (v : ℂ) (hv : ‖v‖ < 18) :
      ContDiffAt ℝ ∞ (J0 t) v := normalizedInterpolationBase_diff hε (by linarith) hΨ hV t.2 hχ
        (hv.trans (by norm_num))
  have hNeq (t : T.time.withEnds) (j : ℤ) :
      (fun u => normalizeAt r T t (run t j (imaginaryTime t + u))) = N t j := by
    funext u
    dsimp [run]
    rw [normalizeAt_chartAt (hd t), add_sub_cancel_left]
  refine ⟨⟨run, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t z
    have ha : imaginaryTime (t : ℝ) + (z - imaginaryTime t) = z := by ring
    have hr : (z - imaginaryTime (t : ℝ)).re = z.re := by simp [imaginaryTime, Complex.mul_re]
    simp only [run, N, hS0, id_eq, J0]
    rw [normalizedBase_physical (hd t), ha, hr]
  · intro t j z hj hz
    rw [show normalizeAt r T t (run t j z) = N t j (z - imaginaryTime t) from
      normalizeAt_chartAt (hd t) _]
    exact (hprop t j hj hz).1
  · intro t j z hj hz
    have hn := (hprop t j hj hz).1
    exact ((hV t t.2).2.2 _ (mem_closedBall_zero_iff.mpr (hn.trans (by norm_num)))).1
  · intro t j z hj hz
    rw [show run t j z = chartAt T r t (N t j (z - imaginaryTime t)) from rfl,
      ← chartAt_return (hd t), (hprop t j hj hz).2.2.2.2]
  · intro t j z hj hz
    let v := z - imaginaryTime t
    have hh : DifferentiableOn ℂ (S t j) (ball (0 : ℂ) 20) := by
      intro u hu
      have hnn : (j.natAbs : ℝ) ≤ 18 := by exact_mod_cast hj
      exact ((hS t j u (by linarith [mem_ball_zero_iff.mp hu])).1.2.1).differentiableWithinAt
    have hU : J0 t v ∈ ball (0 : ℂ) 20 := by
      exact mem_ball_zero_iff.mpr ((normalizedBase_value hε hsmall hV hΨ hχ t.2 hz).2.trans
        (by norm_num))
    have hA : AnalyticAt ℂ (S t j) (J0 t v) := hh.analyticAt (isOpen_ball.mem_nhds hU)
    have houter : ContDiffAt ℝ ∞ (S t j) (J0 t v) := hA.restrictScalars.contDiffAt
    have hadd : ContDiffAt ℝ ∞ (chartAt T r t) (N t j v) := by
      unfold chartAt
      fun_prop
    have htau : ContDiffAt ℝ ∞ (fun u : ℂ => u - imaginaryTime t) z := by fun_prop
    have hN : ContDiffAt ℝ ∞ (N t j) v := houter.comp v (hBdiff t v hz)
    have hhN : ContDiffAt ℝ ∞ (fun u => N t j (u - imaginaryTime t)) z :=
      ContDiffAt.comp z (g := N t j) (f := fun u : ℂ => u - imaginaryTime t) hN htau
    exact ContDiffAt.comp z (g := chartAt T r t)
      (f := fun u => N t j (u - imaginaryTime t)) hadd hhN
  · intro t j v hj hv
    rw [hNeq t j]
    obtain ⟨_, hpos, hdS, hder, _⟩ := hprop t j hj hv
    have hχd := (hχ.1.differentiable (by simp : (∞ : ℕ∞ω) ≠ 0) v.re).hasDerivAt
    have hm : v.re ∈ Icc (-18 : ℝ) 18 := by
      have h := abs_le.mp ((Complex.abs_re_le_norm v).trans hv.le)
      exact h
    have he : ‖fderiv ℝ (J0 t) v - ContinuousLinearMap.id ℝ ℂ‖ ≤ (1 + 2 * M) * (3 * ε) :=
      (cylinderUnitInterpolationEstimate hε (by linarith) hΨ hV t.2 (by linarith)
        hχd (hM _ hm) (hχ.2.1 _).1 (hχ.2.1 _).2).2
    have hpow : (3 : ℝ) ^ j.natAbs ≤ 3 ^ (18 : ℕ) := pow_le_pow_right₀ (by norm_num) hj
    have hder' : ‖deriv (S t j) (J0 t v) - 1‖ ≤ (2 * 3 ^ (18 : ℕ)) * ε :=
      hder.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) hε)
    have hB : DifferentiableAt ℝ (J0 t) v := (hBdiff t v hv).differentiableAt (by simp)
    have hd' := nearIdentity_postcompose (A := 3 * (1 + 2 * M)) hp hB hdS.hasDerivAt
      (by linarith) hder'
    refine ⟨hpos, ?_⟩
    have heq : (2 * (3 * (1 + 2 * M)) + 2 * 3 ^ (18 : ℕ)) =
        6 * (1 + 2 * M) + 2 * 3 ^ (18 : ℕ) := by ring
    rwa [heq] at hd'


private theorem cast_sub_re (z : ℂ) (j : ℤ) : (z - (j : ℂ)).re = z.re - (j : ℝ) := by simp

private theorem interpolationOrbit_agree {r : CylinderReturn} {T : CylinderTrajectory}
    {Ψ : ℂ → ℂ} {χ : ℝ → ℝ} {ε M : ℝ}
    (hε : 0 ≤ ε) (hsmall : ε < 1 / 10) (hV : NormalizedCylinderVelocity r T ε)
    (hΨ : ComplexCylinderFlow r T Ψ ε) (hχ : InterpolationCutoff χ)
    (O : InterpolationOrbit r T Ψ χ ε M)
    (t s : T.time.withEnds) (j k : ℤ) (hj : j ∈ Icc (-16 : ℤ) 16) (hk : k ∈ Icc (-16 : ℤ) 16)
    (hjk : j ≤ k) {z : ℂ} (hzj : z ∈ interpolationPiece T t j)
    (hzk : z ∈ interpolationPiece T s k) :
    O.run t j (z - j) = O.run s k (z - k) := by
  have hgap : k - j = 0 ∨ k - j = 1 := by
    have h : (k : ℝ) < (j : ℝ) + 2 := by linarith [hzj.2.2, hzk.2.1]
    have h' : k < j + 2 := by exact_mod_cast h
    omega
  have hdist : dist (s : ℝ) t ≤ 32 := by
    rw [Real.dist_eq]
    have hh := abs_sub_le (s : ℝ) z.im (t : ℝ)
    rw [abs_sub_comm (s : ℝ) z.im] at hh
    linarith [hzj.1, hzk.1]
  let A := fun n : ℤ => O.run t n (z - j)
  let B := fun n : ℤ => O.run s (n + (k - j)) (z - k)
  let U := normalizeAt r T t ⁻¹' ball (0 : ℂ) 100
  have hnj : ‖z - (j : ℂ) - imaginaryTime t‖ < 18 := by
    rw [sub_right_comm]; exact interpolationPiece_norm hzj
  have hnk : ‖z - (k : ℂ) - imaginaryTime s‖ < 18 := by
    rw [sub_right_comm]; exact interpolationPiece_norm hzk
  have hbounds1 (n : ℤ) (hn : n ∈ Icc (-16 : ℤ) 16) : n.natAbs ≤ 18 := by
    have := hn.1
    have := hn.2
    omega
  have hbounds2 (n : ℤ) (hn : n ∈ Icc (-16 : ℤ) 16) : (n + (k - j)).natAbs ≤ 18 := by
    have := hn.1
    have := hn.2
    omega
  have hA (n : ℤ) (hn : n ∈ Icc (-16 : ℤ) 16) : A n ∈ U :=
    mem_ball_zero_iff.mpr ((O.bound t n _ (hbounds1 n hn) hnj).trans_lt (by norm_num))
  have hB (n : ℤ) (hn : n ∈ Icc (-16 : ℤ) 16) : B n ∈ U := by
    have hq := O.bound s (n + (k - j)) _ (hbounds2 n hn) hnk
    have h := norm_chart_change hε hsmall hΨ hV t.2 s.2 hdist hq
    rwa [chartAt_normalizeAt (hV s s.2).1] at h
  have hFA (n : ℤ) (hn : n ∈ Ico (-16 : ℤ) 16) :
      r.finiteIterate r.k (A n) = A (n + 1) := O.step t _ _ (hbounds1 _ ⟨hn.1, hn.2.le⟩) hnj
  have hFB (n : ℤ) (hn : n ∈ Ico (-16 : ℤ) 16) :
      r.finiteIterate r.k (B n) = B (n + 1) := by
    have hh := O.step s _ _ (hbounds2 _ ⟨hn.1, hn.2.le⟩) hnk
    convert hh using 2
    omega
  have hAB : A 0 = B 0 := by
    rcases hgap with he | he
    · have : k = j := by omega
      subst k
      simp only [A, B, sub_self, add_zero, O.initial]
    · have hk1 : k = j + 1 := by omega
      have hlo : 3 / 4 ≤ (z - (j : ℂ)).re := by
        have hc : (k : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hk1
        rw [cast_sub_re]
        linarith [hzk.2.1]
      have hhi : (z - (k : ℂ)).re ≤ 1 / 4 := by
        have hc : (k : ℝ) = (j : ℝ) + 1 := by exact_mod_cast hk1
        rw [cast_sub_re]
        linarith [hzj.2.2]
      have harg : z - (j : ℂ) - 1 = z - (k : ℂ) := by rw [hk1, Int.cast_add]; push_cast; ring
      simp only [A, B, he, zero_add]
      have hs0 := O.step s 0 (z - k) (by norm_num) hnk
      rw [zero_add] at hs0
      rw [← hs0, O.initial, O.initial,
        hχ.2.2.2 _ hlo, hχ.2.2.1 _ hhi, Complex.ofReal_one, Complex.ofReal_zero, harg]
      ring_nf
  have e := integerOrbit_eq (a := -16) (b := 16) (m := 0) (by norm_num) (by norm_num)
    (return_injOn_chart (by linarith) hV t.2) hA hB hFA hFB hAB hj
  simpa [A, B] using e


private theorem interpolationFloor {z : ℂ} (hz₁ : -16 < z.re) (hz₂ : z.re < 17) :
    ⌊z.re⌋ ∈ Icc (-16 : ℤ) 16 ∧
      (⌊z.re⌋ : ℝ) ≤ z.re ∧ z.re < (⌊z.re⌋ : ℝ) + 1 := by
  have h1 := Int.floor_le z.re
  have h2 := Int.lt_floor_add_one z.re
  have hl : (-16 : ℝ) ≤ ↑⌊z.re⌋ := by
    by_contra! hh
    have h : ⌊z.re⌋ < -16 := by exact_mod_cast hh
    have h' : (↑⌊z.re⌋ : ℝ) ≤ -17 := by exact_mod_cast (show ⌊z.re⌋ ≤ -17 by omega)
    linarith
  have hu : (↑⌊z.re⌋ : ℝ) ≤ 16 := by
    by_contra! hh
    have h : 16 < ⌊z.re⌋ := by exact_mod_cast hh
    have h' : (17 : ℝ) ≤ (↑⌊z.re⌋ : ℝ) := by exact_mod_cast (show 17 ≤ ⌊z.re⌋ by omega)
    linarith
  exact ⟨⟨by exact_mod_cast hl, by exact_mod_cast hu⟩, h1, h2⟩

private theorem closedWindow_in_interpolationDomain {T : CylinderTrajectory}
    {t : ℝ} (ht : t ∈ T.time.withEnds) {v : ℂ} (hv : v ∈ closedBall (0 : ℂ) 14) :
    imaginaryTime t + v ∈ interpolationDomain T := by
  have h := mem_closedBall_zero_iff.mp hv
  have hr := abs_le.mp ((Complex.abs_re_le_norm v).trans h)
  have hi := abs_le.mp ((Complex.abs_im_le_norm v).trans h)
  have hre : (imaginaryTime t + v).re = v.re := by simp [imaginaryTime, Complex.mul_re]
  have him : (imaginaryTime t + v).im = t + v.im := by simp [imaginaryTime, Complex.mul_im]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [him]; exact ht.1.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  · rw [him]; exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le ht.2
  · rw [hre]; linarith
  · rw [hre]; linarith

private theorem normalized_dilatation {r : CylinderReturn} {T : CylinderTrajectory}
    {J : ℂ → ℂ} {t : ℝ} {z : ℂ} {ε : ℝ}
    (hd : T.d r t ≠ 0) (hε : ε < 1 / 2)
    (hJ : DifferentiableAt ℝ J z)
    (h : ‖fderiv ℝ (fun v => normalizeAt r T t (J (imaginaryTime t + v)))
        (z - imaginaryTime t) - ContinuousLinearMap.id ℝ ℂ‖ ≤ ε) :
    ‖QcSpec.planeDbar J z‖ < ‖QcSpec.planeDz J z‖ ∧
      ‖QcSpec.planeDbar J z / QcSpec.planeDz J z‖ ≤ 2 * ε := by
  let H := fun v => normalizeAt r T t (J (imaginaryTime t + v))
  let v := z - imaginaryTime t
  have hv : imaginaryTime t + v = z := by dsimp [v]; ring
  have hχD : HasFDerivAt (fun w : ℂ => imaginaryTime t + w) (1 : ℂ →L[ℝ] ℂ) v := by
    exact (hasFDerivAt_id (𝕜 := ℝ) v).const_add (imaginaryTime t)
  have hJ' : DifferentiableAt ℝ J (imaginaryTime t + v) := hv ▸ hJ
  have hH : DifferentiableAt ℝ H v := by
    unfold H normalizeAt
    have hc : DifferentiableAt ℝ (fun w => J (imaginaryTime t + w)) v :=
      hJ'.comp v hχD.differentiableAt
    simpa only [div_eq_mul_inv] using (hc.sub_const (T.w t)).mul_const (T.d r t)⁻¹
  have hshift : HasFDerivAt (fun w : ℂ => w - imaginaryTime t) (1 : ℂ →L[ℝ] ℂ) z := by
    exact (hasFDerivAt_id (𝕜 := ℝ) z).sub_const (imaginaryTime t)
  have hJdef : J = fun w => chartAt T r t (H (w - imaginaryTime t)) := by
    funext w
    change J w = chartAt T r t (normalizeAt r T t (J (imaginaryTime t + (w - imaginaryTime t))))
    rw [show imaginaryTime t + (w - imaginaryTime t) = w by ring, chartAt_normalizeAt hd]
  have hout : HasFDerivAt (chartAt T r t) (T.d r t • (1 : ℂ →L[ℝ] ℂ)) (H v) := by
    have hh := (hasDerivAt_const_mul (T.d r t) (x := H v)).const_add (T.w t)
    exact hh.complexToReal_fderiv
  have hout' := hout.comp z (hH.hasFDerivAt.comp z hshift)
  have hJD : fderiv ℝ J z = T.d r t • fderiv ℝ H v := by
    have hh : HasFDerivAt J
        ((T.d r t • (1 : ℂ →L[ℝ] ℂ)) ∘SL (fderiv ℝ H v ∘SL (1 : ℂ →L[ℝ] ℂ))) z := by
      rw [hJdef]
      exact hout'
    rw [hh.fderiv]
    ext u
    simp
  have hbar : QcSpec.planeDbar J z = T.d r t * QcSpec.planeDbar H v := by
    simp only [QcSpec.planeDbar, QcSpec.planePartial, QcSpec.wirtingerBar, hJD,
      smul_apply, smul_eq_mul]
    ring
  have hz' : QcSpec.planeDz J z = T.d r t * QcSpec.planeDz H v := by
    simp only [QcSpec.planeDz, QcSpec.planePartial, QcSpec.wirtingerZ, hJD,
      smul_apply, smul_eq_mul]
    ring
  obtain ⟨hor, hc⟩ := planeDilatation_of_differential_error hε h
  rw [hbar, hz', norm_mul, norm_mul, mul_div_mul_left _ _ hd]
  exact ⟨mul_lt_mul_of_pos_left hor (norm_pos_iff.mpr hd), hc⟩

private theorem planeDbar_of_complex_deriv {F : ℂ → ℂ} {a z : ℂ}
    (h : HasDerivAt F a z) : QcSpec.planeDbar F z = 0 := by
  simp only [QcSpec.planeDbar, QcSpec.planePartial, QcSpec.wirtingerBar,
    h.complexToReal_fderiv.fderiv, smul_apply,
    one_apply_eq_self, smul_eq_mul, mul_one]
  have he : a + Complex.I * (a * Complex.I) = 0 := by
    linear_combination a * Complex.I_mul_I
  rw [he, zero_div]


set_option maxHeartbeats 1200000 in
/-- The cutoff interpolation extends smoothly by the selected short-return
branches, with uniform normalized estimates on the stopped cylinder. -/
theorem cylinderInterpolation : RtInterpSpec.cylinderInterpolation_type := by
  classical
  intro χ hχ
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hχ.1.continuous_deriv (by simp)).continuousOn (s := Icc (-18 : ℝ) 18)
  let M := max M₀ 0
  have hM : ∀ x ∈ Icc (-18 : ℝ) 18, ‖deriv χ x‖ ≤ M :=
    fun x hx => (hM₀ x hx).trans (le_max_left _ _)
  have hMnonneg : 0 ≤ M := le_max_right _ _
  let D : ℝ := 2 * 3 ^ (18 : ℕ)
  let E : ℝ := 21 + 6 * (1 + 2 * M) + D
  have hD : 0 < D := by dsimp [D]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hED : D ≤ E := by dsimp [E]; linarith
  have hE21 : 21 ≤ E := by dsimp [E]; linarith
  have hEb : 6 * (1 + 2 * M) + D ≤ E := by dsimp [E]; linarith
  refine ⟨2 * E, by positivity, min (1 / 10) (1 / (4 * E)), by positivity, ?_⟩
  intro r T α τ ε hε hsmall hStop _ hV Ψ hΨ
  have hεsmall := hsmall.trans_le (min_le_left _ _)
  have hepsE : E * ε < 1 / 4 := by
    have h := (lt_div_iff₀ (show 0 < 4 * E by positivity)).mp
      (hsmall.trans_le (min_le_right _ _))
    nlinarith
  have hp : D * ε ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hED hε.le]
  obtain ⟨O⟩ := makeInterpolationOrbit hε.le hεsmall hp hV hΨ hχ hM
  let P := T.time.withEnds × Icc (-16 : ℤ) 16
  let U := fun p : P => interpolationPiece T p.1 p.2
  let f := fun (p : P) (z : ℂ) => O.run p.1 p.2 (z - (p.2 : ℤ))
  have hAgree (p q : P) : EqOn (f p) (f q) (U p ∩ U q) := by
    intro z hz
    rcases le_total (p.2 : ℤ) q.2 with h | h
    · exact interpolationOrbit_agree hε.le hεsmall hV hΨ hχ O p.1 q.1 p.2 q.2 p.2.2 q.2.2 h hz.1 hz.2
    · exact (interpolationOrbit_agree hε.le hεsmall hV hΨ hχ O q.1 p.1 q.2 p.2 q.2.2 p.2.2 h hz.2 hz.1).symm
  let J : ℂ → ℂ := fun z => if h : ∃ p, z ∈ U p then f h.choose z else 0
  have hJ (p : P) : EqOn J (f p) (U p) := by
    intro z hz
    have hx : ∃ q, z ∈ U q := ⟨p, hz⟩
    rw [show J z = f hx.choose z from dite_eq_left hx]
    exact hAgree hx.choose p ⟨hx.choose_spec, hz⟩
  have hJev (p : P) {z : ℂ} (hz : z ∈ U p) : J =ᶠ[𝓝 z] f p :=
    (show ∀ᶠ w in 𝓝 z, w ∈ U p from (isOpen_interpolationPiece T p.1 p.2).mem_nhds hz).mono
      (fun _ hw => hJ p hw)
  have hcover {z : ℂ} (hz : z ∈ interpolationDomain T) : ∃ p, z ∈ U p := by
    obtain ⟨t, ht, ht16⟩ := choose_interpolation_height hStop.1.1 hz.1
    obtain ⟨hj, hjl, hju⟩ := interpolationFloor hz.2.1 hz.2.2
    exact ⟨(⟨t, ht⟩, ⟨⌊z.re⌋, hj⟩), ht16, by linarith, by linarith⟩
  have habs (j : ↥(Icc (-16 : ℤ) 16)) : (j : ℤ).natAbs ≤ 18 := by
    have := j.2.1
    have := j.2.2
    omega
  have hJs (p : P) {z : ℂ} (hz : z ∈ U p) : ContDiffAt ℝ ∞ J z := by
    have h1 : ‖z - (p.2 : ℤ) - imaginaryTime p.1‖ < 18 := by
      rw [sub_right_comm]; exact interpolationPiece_norm hz
    have h2 := O.smooth p.1 p.2 (z - (p.2 : ℤ)) (habs p.2) h1
    have hsub : ContDiffAt ℝ ∞ (fun w : ℂ => w - (p.2 : ℤ)) z := by fun_prop
    exact (ContDiffAt.comp z (g := O.run p.1 p.2) (f := fun w : ℂ => w - (p.2 : ℤ))
      h2 hsub).congr_of_eventuallyEq (hJev p hz)
  have hZero (t : T.time.withEnds) {z : ℂ} (hz : z ∈ interpolationPiece T t 0) :
      J z = Ψ z + (χ z.re : ℂ) * (r.finiteIterate r.k (Ψ (z - 1)) - Ψ z) := by
    have hh := hJ (t, ⟨0, by norm_num⟩) hz
    simpa [f, O.initial] using hh
  have hNorm (p : P) {z : ℂ} (hz : z ∈ U p) :
      let v := z - imaginaryTime p.1
      let Q := fun w => normalizeAt r T p.1 (J (imaginaryTime p.1 + w))
      ‖Q v - v‖ ≤ E * ε ∧
        ‖fderiv ℝ Q v - ContinuousLinearMap.id ℝ ℂ‖ ≤ E * ε := by
    dsimp only
    let v := z - imaginaryTime p.1
    let u := v - (p.2 : ℤ)
    let Q := fun w => normalizeAt r T p.1 (J (imaginaryTime p.1 + w))
    let B := fun w => normalizeAt r T p.1 (O.run p.1 p.2 (imaginaryTime p.1 + w))
    have ha : imaginaryTime (p.1 : ℝ) + v = z := by dsimp [v]; ring
    have hbase : ∀ w : ℂ, imaginaryTime (p.1 : ℝ) + (w - (p.2 : ℤ)) =
        imaginaryTime (p.1 : ℝ) + w - (p.2 : ℤ) := by intro w; ring
    have heq : Q =ᶠ[𝓝 v] (fun w => B (w - (p.2 : ℤ))) := by
      have hcont : ContinuousAt (fun w => imaginaryTime (p.1 : ℝ) + w) v := continuousAt_const.add continuousAt_id
      have hh := hcont.tendsto.eventually (hJev p hz |>.filter_mono (le_of_eq (congrArg 𝓝 ha)))
      exact hh.mono fun w hw => by
        have he : J (imaginaryTime (p.1 : ℝ) + w) =
            O.run p.1 p.2 (imaginaryTime (p.1 : ℝ) + w - (p.2 : ℤ)) := hw
        simp only [Q, B, hbase, he]
    have hu : ‖u‖ < 18 := interpolationPiece_norm hz
    obtain ⟨hval, hder⟩ := O.estimate p.1 p.2 u (habs p.2) hu
    have hQv : Q v = B u := heq.eq_of_nhds
    have hvu : u + (p.2 : ℤ) = v := by dsimp [u]; ring
    have hB : DifferentiableAt ℝ B u := by
      have harg : ‖imaginaryTime (p.1 : ℝ) + u - imaginaryTime p.1‖ < 18 := by
        rw [add_sub_cancel_left]; exact hu
      have hdiff := (O.smooth p.1 p.2 _ (habs p.2) harg).differentiableAt
        (by simp : (∞ : ℕ∞ω) ≠ 0)
      have hcomp : DifferentiableAt ℝ (fun w => O.run p.1 p.2 (imaginaryTime p.1 + w)) u :=
        hdiff.comp u (by fun_prop)
      simpa only [B, normalizeAt, div_eq_mul_inv] using
        (hcomp.sub_const (T.w p.1)).mul_const (T.d r p.1)⁻¹
    have hshift : HasFDerivAt (fun w : ℂ => w - (p.2 : ℤ))
        (ContinuousLinearMap.id ℝ ℂ) v := (hasFDerivAt_id v).sub_const _
    have hderQ : fderiv ℝ Q v = fderiv ℝ B u := by
      have hD := (hB.hasFDerivAt.comp v hshift).congr_of_eventuallyEq heq
      simpa using hD.fderiv
    rw [hvu] at hval
    change ‖Q v - v‖ ≤ E * ε ∧ ‖fderiv ℝ Q v - ContinuousLinearMap.id ℝ ℂ‖ ≤ E * ε
    rw [hQv, hderQ]
    exact ⟨hval.trans (mul_le_mul_of_nonneg_right hE21 hε.le),
      hder.trans (mul_le_mul_of_nonneg_right hEb hε.le)⟩
  refine ⟨J, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨p, hpz⟩ := hcover hz
    exact (hJs p hpz).contDiffWithinAt
  · intro z hz hlo hhi
    obtain ⟨t, ht, ht16⟩ := choose_interpolation_height hStop.1.1 hz.1
    exact hZero ⟨t, ht⟩ ⟨ht16, by push_cast; linarith, by push_cast; linarith⟩
  · intro z hz hz1
    obtain ⟨t, ht, ht16⟩ := choose_interpolation_height hStop.1.1 hz.1
    let j := ⌊z.re⌋
    have ⟨hj, hjl, hju⟩ := interpolationFloor hz.2.1 hz.2.2
    have hbelow : z.re < 16 := by
      have hh : (z + 1).re < 17 := hz1.2.2
      simp only [Complex.add_re, Complex.one_re] at hh
      linarith
    have hj' : j + 1 ∈ Icc (-16 : ℤ) 16 := by
      have hu : j < 16 := by exact_mod_cast (hjl.trans_lt hbelow)
      exact ⟨by have := hj.1; omega, by omega⟩
    have hpz : z ∈ U (⟨t, ht⟩, ⟨j, hj⟩) := ⟨ht16, by linarith, by linarith⟩
    have hpz1 : z + 1 ∈ U (⟨t, ht⟩, ⟨j + 1, hj'⟩) := by
      refine ⟨by simpa using ht16, ?_, ?_⟩ <;>
        simp only [Int.cast_add, Int.cast_one, Complex.add_re, Complex.one_re] <;> linarith
    have hbase : z + 1 - ((j + 1 : ℤ) : ℂ) = z - (j : ℂ) := by push_cast; ring
    have harg : ‖z - (j : ℂ) - imaginaryTime t‖ < 18 := by
      rw [sub_right_comm]; exact interpolationPiece_norm hpz
    have hfin := O.finite ⟨t, ht⟩ j (z - (j : ℂ)) (habs ⟨j, hj⟩) harg
    have hstep := O.step ⟨t, ht⟩ j (z - (j : ℂ)) (habs ⟨j, hj⟩) harg
    rw [hJ _ hpz, hJ _ hpz1]
    change r.iterate r.k (O.run ⟨t, ht⟩ j (z - (j : ℂ))) =
      DiskSpec.sphereFinite (O.run ⟨t, ht⟩ (j + 1) (z + 1 - ((j + 1 : ℤ) : ℂ)))
    rw [hbase, ← hstep]
    exact (finiteChart.left_inv hfin).symm
  · intro z hz
    obtain ⟨p, hpz⟩ := hcover hz
    have hDiff := (hJs p hpz).differentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hDil := normalized_dilatation (hV p.1 p.1.2).1 (hepsE.trans (by norm_num)) hDiff (hNorm p hpz).2
    refine ⟨hDil.1, hDil.2.trans_eq (by ring), fun hzre => ?_⟩
    let t := p.1
    have hp0 : z ∈ interpolationPiece T t 0 := by
      exact ⟨hpz.1, by have := (abs_lt.mp hzre).1; norm_num; linarith,
        by have := (abs_lt.mp hzre).2; norm_num; linarith⟩
    have hOpen : IsOpen (interpolationPiece T t 0 ∩ {w : ℂ | |w.re| < 1 / 4}) :=
      (isOpen_interpolationPiece T t 0).inter (isOpen_lt Complex.continuous_re.abs continuous_const)
    have he : J =ᶠ[𝓝 z] Ψ :=
      (show ∀ᶠ w in 𝓝 z, w ∈ interpolationPiece T t 0 ∩ {w : ℂ | |w.re| < 1 / 4} from
        hOpen.mem_nhds ⟨hp0, hzre⟩).mono
        fun w ⟨hw, hwr⟩ => by rw [hZero t hw, hχ.2.2.1 _ (abs_lt.mp hwr).2.le]; simp
    have hzΨ : z ∈ complexTimeDomain T := by
      apply mem_iUnion.mpr
      refine ⟨t, mem_iUnion.mpr ⟨t.2, ?_⟩⟩
      rw [mem_ball, dist_eq_norm]
      have hh := interpolationPiece_norm hp0
      simp only [Int.cast_zero, sub_zero] at hh
      linarith
    exact ⟨he.eq_of_nhds, planeDbar_of_complex_deriv ((hΨ.1 _ hzΨ).1.congr_of_eventuallyEq he)⟩
  · intro t ht v hv
    let z := imaginaryTime t + v
    have hz := closedWindow_in_interpolationDomain ht hv
    obtain ⟨hj, hjl, hju⟩ := interpolationFloor hz.2.1 hz.2.2
    have hpz : z ∈ U (⟨t, ht⟩, ⟨⌊z.re⌋, hj⟩) := by
      refine ⟨?_, by linarith, by linarith⟩
      have hh := (Complex.abs_im_le_norm v).trans (mem_closedBall_zero_iff.mp hv)
      simpa [z, imaginaryTime, Complex.mul_im] using hh.trans_lt (by norm_num : (14 : ℝ) < 16)
    have h := hNorm _ hpz
    dsimp only at h
    rw [show z - imaginaryTime t = v by dsimp [z]; ring] at h
    have hh : E * ε ≤ 2 * E * ε := by nlinarith
    exact ⟨h.1.trans hh, h.2.trans hh⟩

end YeChenII
