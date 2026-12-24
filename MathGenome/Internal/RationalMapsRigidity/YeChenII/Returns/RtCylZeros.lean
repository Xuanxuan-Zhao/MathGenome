import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCylZeros
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.UniRadius
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BasePeriodic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Algebra.Ring.Periodic
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Set Metric Function
open scoped Topology

namespace YeChenII

open RtCylZerosSpec RtCylDataSpec RtTwoSpec
open private finite_iterate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.UniRadius
open private cycle_period_at exact_period_unique from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract

private theorem finiteChart_apply (z : ℂ) : finiteChart (sphereFinite z) = z := rfl

/-- Cauchy and the segment estimate give univalence on any fixed normalized disk. -/
private theorem partOne_on_disks {ι : Type*} {l : Filter ι}
    {r : ι → CylinderReturn} {C : ι → CylinderData}
    (h : CylinderPartOne l r C) (R : ℝ) (hR : 0 < R) :
    ∀ᶠ i in l, ∀ y ∈ (C i).heights.withEnds,
      R * ‖(C i).step (r i) y‖ ∈ iterateUnivalenceRadii (r i).affineMap.map
        (r i).h ((C i).center y) := by
  obtain ⟨hdom, herr⟩ := h.2.2.2.2.2.2.2.2.1 _ (isCompact_closedBall (0 : ℂ) (R + 2))
  filter_upwards [hdom, herr (1 / 2) (by norm_num)] with i hi he y hy
  let w := (C i).center y
  let d := (C i).step (r i) y
  let f := (r i).affineMap.map
  let n := (r i).h
  let A : ℂ → ℂ := fun u => w + d * u
  let F : ℂ → ℂ := (r i).finiteIterate n
  let Q : ℂ → ℂ := fun u => (F (A u) - w) / d
  have hd : d ≠ 0 := (hi y hy (mem_closedBall_self (by linarith : 0 ≤ R + 2))).1
  have hnd : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hA_norm (u : ℂ) : dist (A u) w = ‖d‖ * ‖u‖ := by
    rw [dist_eq_norm, show A u - w = d * u by dsimp [A]; ring, norm_mul]
  have hfin : MapsTo (ratIterate f n ∘ sphereFinite) (ball w ((R + 2) * ‖d‖))
      finiteChart.source := by
    intro v hv
    let u := (v - w) / d
    have huA : A u = v := by dsimp [A, u]; field_simp; ring
    have hu : u ∈ closedBall (0 : ℂ) (R + 2) := by
      rw [mem_closedBall_zero_iff]
      apply (mul_le_mul_iff_left₀ hnd).mp
      calc
        ‖u‖ * ‖d‖ = dist (A u) w := by rw [hA_norm, mul_comm]
        _ ≤ (R + 2) * ‖d‖ := by rw [huA]; exact (mem_ball.mp hv).le
    have hh := (hi y hy hu).2
    change (ratIterate f n ∘ sphereFinite) (A u) ∈ finiteChart.source at hh
    rwa [huA] at hh
  have hF : ∀ v ∈ ball w ((R + 2) * ‖d‖), DifferentiableAt ℂ F v :=
    (finite_iterate_holomorphic f n isOpen_ball hfin).2
  have hQ : DifferentiableOn ℂ (fun u => Q u - u) (ball 0 (R + 2)) := by
    intro u hu
    have hAu : A u ∈ ball w ((R + 2) * ‖d‖) := by
      rw [mem_ball, hA_norm]
      calc
        ‖d‖ * ‖u‖ < ‖d‖ * (R + 2) := mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hu) hnd
        _ = _ := mul_comm _ _
    have hAd : DifferentiableAt ℂ A u := by dsimp [A]; fun_prop
    exact ((((hF _ hAu).comp u hAd).sub_const w).div_const d |>.sub
      differentiableAt_id).differentiableWithinAt
  have hL : ∀ u ∈ ball (0 : ℂ) R, ‖deriv (fun u => Q u - u) u‖ ≤ 1 / 2 := by
    intro u hu
    have hs : closedBall u 1 ⊆ ball (0 : ℂ) (R + 2) := by
      intro v hv
      exact mem_ball.mpr (by
        have ha := dist_triangle v u (0 : ℂ)
        have hb := mem_closedBall.mp hv
        have hc := mem_ball.mp hu
        linarith)
    have hdiff := hQ.diffContOnCl_ball hs
    have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (f := fun u => Q u - u)
      (R := 1) (C := 1 / 2) (by norm_num) hdiff (fun v hv =>
        (he y hy v (ball_subset_closedBall (hs (sphere_subset_closedBall hv)))).le)
    simpa using hh
  have hQi : InjOn Q (ball (0 : ℂ) R) := by
    intro u hu v hv huv
    have hLip := Convex.norm_image_sub_le_of_norm_deriv_le
      (𝕜 := ℂ) (fun z hz => hQ.differentiableAt (isOpen_ball.mem_nhds
        (ball_subset_ball (by linarith) hz))) hL (convex_ball (0 : ℂ) R) hv hu
    rw [huv, show Q v - u - (Q v - v) = -(u - v) by ring, norm_neg] at hLip
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (u - v)]))
  have hsub : ball w (R * ‖d‖) ⊆ ball w ((R + 2) * ‖d‖) :=
    ball_subset_ball (by gcongr; linarith)
  refine ⟨mul_pos hR hnd, hfin.mono hsub Subset.rfl,
    finite_iterate_holomorphic f n isOpen_ball (hfin.mono hsub Subset.rfl), ?_⟩
  intro v hv v' hv' hvv
  have inv (z : ℂ) : A ((z - w) / d) = z := by dsimp [A]; field_simp; ring
  have inv_mem {z : ℂ} (hz : z ∈ ball w (R * ‖d‖)) :
      (z - w) / d ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]
    apply (mul_lt_mul_iff_left₀ hnd).mp
    calc
      _ = dist (A ((z - w) / d)) w := by rw [hA_norm, mul_comm]
      _ < R * ‖d‖ := by rw [inv]; exact mem_ball.mp hz
  have eqQ : Q ((v - w) / d) = Q ((v' - w) / d) := by
    change F v = F v' at hvv
    dsimp [Q]
    rw [inv, inv, hvv]
  simpa only [inv] using congrArg A (hQi (inv_mem hv) (inv_mem hv') eqQ)

private theorem graph_coordinate {C : CylinderData} {z : ℂ}
    (h₀ : 0 ≤ z.re - C.x₀ z.im) (h₁ : z.re - C.x₀ z.im < 1) :
    ‖z - C.graph z.im‖ < 1 := by
  have eq : z - C.graph z.im = ((z.re - C.x₀ z.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [RtCylDataSpec.CylinderData.graph]
  rwa [eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀]

private theorem interior_withEnds {C : CylinderData} {y : ℝ}
    (h : y ∈ C.heights.interior) : y ∈ C.heights.withEnds :=
  ⟨h.1.le, h.2.le⟩

private theorem zero_fixed {r : CylinderReturn} {C : CylinderData} {z : ℂ}
    (heq : CylinderLiftEquations r C) (hz : z.im ∈ C.heights.interior)
    (hΔ : C.Δ z = 0) (hz' : ‖z - C.graph z.im‖ < 1) :
    IsPeriodicPt r.affineMap.map.val r.h (sphereFinite (C.W z)) := by
  have hz4 : z ∈ ball (C.graph z.im) 4 := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have h := (heq.2 _ (interior_withEnds hz) z hz4).2.2.2.1
  change r.iterate r.h (C.W z) = sphereFinite (C.W z)
  simpa [RtCylDataSpec.CylinderData.lift, hΔ] using h

private theorem window_norm {r : CylinderReturn} {C : CylinderData}
    (hval : CylinderWindowValueBound r C 8 (1 / 2))
    {y : ℝ} (hy : y ∈ C.heights.withEnds) (hd : C.step r y ≠ 0)
    {v : ℂ} (hv : ‖v - C.graph y‖ ≤ 2) :
    ‖C.W v - C.center y‖ ≤ 3 * ‖C.step r y‖ := by
  let u := v - C.graph y
  have hu : u ∈ closedBall (0 : ℂ) 8 := by
    rw [mem_closedBall_zero_iff]
    change ‖v - C.graph y‖ ≤ 8
    linarith
  have h := hval y hy u hu
  have harg : C.graph y + u = v := by dsimp [u]; ring
  rw [harg] at h
  let b := C.W v - C.center y
  change ‖b / C.step r y - u‖ ≤ _ at h
  have h' := norm_add_le (b / C.step r y - u) u
  rw [sub_add_cancel, norm_div] at h'
  apply (div_le_iff₀ (norm_pos_iff.mpr hd)).mp
  linarith [show ‖u‖ ≤ 2 from hv]

/-- Compare two secants based at a fixed point using the same derivative. -/
private theorem secant_near_one {P : ℂ → ℂ} {v b w : ℂ} {ε : ℝ}
    (hvw : w ≠ v) (hvb : b ≠ v) (hP : P b = b) (hv : P v = v)
    (h₁ : ‖((P b - P v) / (b - v)) / deriv P v - 1‖ ≤ ε)
    (h₂ : ‖((P w - P v) / (w - v)) / deriv P v - 1‖ ≤ ε)
    (he₀ : 0 ≤ ε) (he : ε ≤ 1 / 4) :
    ‖P w - w‖ ≤ 4 * ε * ‖w - v‖ := by
  let D := deriv P v
  let s := (P w - P v) / (w - v)
  rw [hP, hv, div_self (sub_ne_zero.mpr hvb)] at h₁
  change ‖1 / D - 1‖ ≤ ε at h₁
  change ‖s / D - 1‖ ≤ ε at h₂
  have hD : D ≠ 0 := by
    intro h
    simp [h] at h₁
    linarith
  have err (a : ℂ) (ha : ‖a / D - 1‖ ≤ ε) : ‖a - D‖ ≤ ε * ‖D‖ := by
    have eq : (a / D - 1) * D = a - D := by field_simp
    rw [← eq, norm_mul]
    gcongr
  have e₁ := err 1 h₁
  have e₂ := err s h₂
  have hnormD : ‖D‖ ≤ 2 := by
    have h := norm_add_le (D - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_sub_rev D, norm_one] at h
    nlinarith [mul_le_mul_of_nonneg_right he (norm_nonneg D)]
  have hnormS : ‖s - 1‖ ≤ 4 * ε := by
    have h := norm_add_le (s - D) (D - 1)
    rw [show s - D + (D - 1) = s - 1 by ring, norm_sub_rev D] at h
    nlinarith [mul_le_mul_of_nonneg_left hnormD he₀]
  have eq : (s - 1) * (w - v) = P w - w := by
    dsimp [s]
    rw [hv]
    field_simp
    ring
  rw [← eq, norm_mul]
  gcongr

theorem cylinderZeroExactPeriod : cylinderZeroExactPeriod_type := by
  intro ι l r C h
  obtain ⟨K, hK, HK⟩ := koebeHalfDiskQuotients
  have hwindows := h.2.2.2.2.2.2.1 (1 / 2) (by norm_num)
  obtain ⟨δ, hδ, hmargin⟩ := h.2.2.2.2.2.2.2.2.2.2.1
  let ε := min (1 / 4 : ℝ) (δ / 24)
  have he : 0 < ε := lt_min (by norm_num) (by positivity)
  have he₁ : ε ≤ 1 / 4 := min_le_left _ _
  have he₂ : 24 * ε ≤ δ := by linarith [min_le_right (1 / 4 : ℝ) (δ / 24)]
  let R := 12 + 6 * K / ε
  have hR : 0 < R := by positivity
  have hR₂ : 6 ≤ R / 2 := by dsimp [R]; linarith [div_nonneg (by positivity : 0 ≤ 6 * K) he.le]
  have hRe : K * 6 ≤ ε * R := by
    dsimp [R]
    calc
      K * 6 = ε * (6 * K / ε) := by field_simp
      _ ≤ ε * (12 + 6 * K / ε) := by gcongr; linarith
  filter_upwards [partOne_on_disks h R hR, hwindows, hmargin, h.1] with i hi hval hm hdata
  intro z hz hΔ hz₀ hz₁
  let y := z.im
  let d := (C i).step (r i) y
  let w := (C i).center y
  let v := (C i).W z
  let b := (C i).W (z + 1)
  let f := (r i).affineMap.map
  let n := (r i).h
  have hy := interior_withEnds hz
  have hcoord := graph_coordinate hz₀ hz₁
  have hpos : 0 < n := lt_trans (r i).times.1 (r i).times.2
  obtain ⟨_, hgraph, hwin, _, _, heq⟩ := hdata
  have hgraph' : ∀ y ∈ (C i).heights.withEnds, (C i).center y =
      (C i).trajectory.w ((C i).timeAtHeight y) ∧
      (r i).iterate (r i).k ((C i).center y) ∈ finiteChart.source ∧
      (C i).step (r i) y ≠ 0 := by
    rcases hgraph with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hg⟩
    exact hg
  have hd : d ≠ 0 := (hgraph' y hy).2.2
  have hnd : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hz4 : z ∈ ball ((C i).graph y) 4 := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hcoord' : ‖z + 1 - (C i).graph y‖ ≤ 2 := by
    have hh := norm_add_le (z - (C i).graph y) (1 : ℂ)
    rw [norm_one, show z - (C i).graph y + 1 = z + 1 - (C i).graph y by ring] at hh
    linarith
  have htrans : (r i).iterate (r i).k v = sphereFinite b := (heq.1 y hy z hz4).2.2
  have hvb : b ≠ v := by
    have hballs : z ∈ closedBall ((C i).graph y) 8 := by
      rw [mem_closedBall, dist_eq_norm]
      linarith
    have hballs' : z + 1 ∈ closedBall ((C i).graph y) 8 := by
      rw [mem_closedBall, dist_eq_norm]
      linarith
    intro heq'
    have eq := (hwin.2 y hy).2 hballs' hballs heq'
    exact one_ne_zero (add_left_cancel (show z + 1 = z + 0 by simpa only [add_zero] using eq))
  have hvw : ‖v - w‖ ≤ 3 * ‖d‖ := window_norm hval hy hd (by linarith)
  have hbw : ‖b - w‖ ≤ 3 * ‖d‖ := window_norm hval hy hd hcoord'
  have hfix := zero_fixed heq hz hΔ hcoord
  apply (hfix.minimalPeriod_le hpos).antisymm
  by_contra! hproper
  let a := minimalPeriod f.val (sphereFinite v)
  have ha : 0 < a := hfix.minimalPeriod_pos hpos
  have hvfix : (r i).iterate a v = sphereFinite v := isPeriodicPt_minimalPeriod _ _
  -- The earlier iterate also fixes the next point in the short-return orbit.
  have hbfix : (r i).iterate a b = sphereFinite b := by
    change (f.val^[a]) (sphereFinite b) = sphereFinite b
    rw [← htrans]
    change (f.val^[a]) (f.val^[(r i).k] (sphereFinite v)) = _
    rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply]
    exact congrArg (f.val^[(r i).k]) hvfix
  let P : ℂ → ℂ := (r i).finiteIterate a
  have hvP : P v = v := by change finiteChart ((r i).iterate a v) = v; rw [hvfix, finiteChart_apply]
  have hbP : P b = b := by change finiteChart ((r i).iterate a b) = b; rw [hbfix, finiteChart_apply]
  have hmar : δ * ‖d‖ ≤ ‖P w - w‖ := (hm y hy a ha hproper).2
  have hwv : w ≠ v := by
    intro eq
    rw [eq, hvP, sub_self, norm_zero] at hmar
    exact (not_le_of_gt (mul_pos hδ hnd)) hmar
  have hpn : UnivalentOn (disk w (R * ‖d‖)) P :=
    (ratIterate_prefix_univalent f n (r i).affineMap.infinity_critical w _ (hi y hy)
      a hproper.le).2
  have half {x : ℂ} (hx : ‖x - w‖ ≤ 3 * ‖d‖) :
      x ∈ closedBall w ((R * ‖d‖) / 2) := by
    rw [mem_closedBall, dist_eq_norm, show R * ‖d‖ / 2 = (R / 2) * ‖d‖ by ring]
    exact hx.trans (mul_le_mul_of_nonneg_right (by linarith) hnd.le)
  have qbound {x : ℂ} (hx : ‖x - w‖ ≤ 3 * ‖d‖) (hne : x ≠ v) :
      ‖((P x - P v) / (x - v)) / deriv P v - 1‖ ≤ ε := by
    have hn := norm_sub_le (x - w) (v - w)
    rw [show (x - w) - (v - w) = x - v by ring] at hn
    have hh : ‖x - v‖ ≤ 6 * ‖d‖ := by linarith
    refine ((HK P w _ (mul_pos hR hnd) hpn x (half hx) v (half hvw)).2 hne).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (mul_pos hR hnd)]
    calc
      K * ‖x - v‖ ≤ (K * 6) * ‖d‖ := by rw [mul_assoc]; gcongr
      _ ≤ ε * (R * ‖d‖) := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hRe hnd.le
  have hsmall := secant_near_one hwv hvb hbP hvP (qbound hbw hvb)
    (qbound (by simp) hwv) he.le he₁
  have hsmall' : ‖P w - w‖ ≤ (δ / 2) * ‖d‖ := by
    have hdist : ‖w - v‖ ≤ 3 * ‖d‖ := by rwa [norm_sub_rev]
    calc
      _ ≤ 4 * ε * ‖w - v‖ := hsmall
      _ ≤ (4 * ε) * (3 * ‖d‖) := by gcongr
      _ = (12 * ε) * ‖d‖ := by ring
      _ ≤ (δ / 2) * ‖d‖ := by gcongr; linarith
  exact (not_le_of_gt (mul_lt_mul_of_pos_right (by linarith : δ / 2 < δ) hnd))
    (hmar.trans hsmall')

private theorem lift_multiplier {r : CylinderReturn} {C : CylinderData} {z : ℂ}
    (hwin : CylinderWindowsOn C 8) (hlift : CylinderLiftOnStrip C)
    (heq : CylinderLiftEquations r C) (hval : CylinderWindowValueBound r C 8 (1 / 2)) (hder : CylinderWindowDerivativeBound r C 8 (1 / 2))
    (hD : 8 * ‖C.step r z.im‖ ∈ iterateUnivalenceRadii r.affineMap.map r.h (C.center z.im))
    (hz : z.im ∈ C.heights.interior) (hΔ : C.Δ z = 0)
    (hcoord : ‖z - C.graph z.im‖ < 1) :
    deriv C.lift z = returnMultiplier r.affineMap.map (sphereFinite (C.W z)) r.h := by
  let y := z.im
  let v := C.W z
  let F : ℂ → ℂ := r.finiteIterate r.h 
  have hy := interior_withEnds hz
  have hz4 : z ∈ ball (C.graph y) 4 := by rw [mem_ball, dist_eq_norm]; linarith
  have hz8 : z ∈ closedBall (C.graph y) 8 := by rw [mem_closedBall, dist_eq_norm]; linarith
  have hLz : C.lift z = z := by simp [RtCylDataSpec.CylinderData.lift, hΔ]
  have hW := hwin.1.2 z ((hwin.2 y hy).1 hz8)
  have hL := hlift.1.2 z (heq.2 y hy z hz4).1
  have hder' := hder y hy (z - C.graph y) (by rw [mem_closedBall_zero_iff]; linarith)
  rw [show C.graph y + (z - C.graph y) = z by ring] at hder'
  have hWne : deriv C.W z ≠ 0 := by
    intro h
    simp [h] at hder'
    norm_num at hder'
  have hd : C.step r y ≠ 0 := by
    intro h
    rw [h, norm_zero, mul_zero] at hD
    exact (lt_irrefl (0 : ℝ)) hD.1
  have hvball : v ∈ disk (C.center y) (8 * ‖C.step r y‖) := by
    have hm := window_norm hval hy hd (v := z) (by linarith)
    change dist v (C.center y) < _
    rw [dist_eq_norm]
    exact hm.trans_lt (mul_lt_mul_of_pos_right (by norm_num) (norm_pos_iff.mpr hd))
  have hF := hD.2.2.1.2 v hvball
  change DifferentiableAt ℂ F v at hF
  have hcompF := hF.hasDerivAt.comp z hW.hasDerivAt
  have hWL : HasDerivAt C.W (deriv C.W z) (C.lift z) := by simpa only [hLz] using hW.hasDerivAt
  have hcompW := hWL.comp z hL.hasDerivAt
  have hev : F ∘ C.W =ᶠ[𝓝 z] C.W ∘ C.lift := by
    filter_upwards [isOpen_ball.mem_nhds hz4] with u hu
    exact (congrArg finiteChart (heq.2 y hy u hu).2.2.2.1).trans (finiteChart_apply _)
  have hcancel : deriv F v * deriv C.W z = deriv C.W z * deriv C.lift z :=
    hcompF.deriv.symm.trans ((hev.deriv_eq).trans hcompW.deriv)
  rw [mul_comm (deriv F v)] at hcancel
  have hfin : DegreeDefsSpec.degreeCoordinate (sphereFinite v) = .finite := by
    simp [DegreeDefsSpec.degreeCoordinate, show sphereFinite v ≠ DiskSpec.sphereInfty from
      OnePoint.coe_ne_infty v]
  change deriv C.lift z = CyclesSpec.returnMultiplierIn
    (D12Complex.sphereCoordinate (DegreeDefsSpec.degreeCoordinate (sphereFinite v)))
    r.affineMap.map (sphereFinite v) r.h
  rw [hfin]
  change deriv C.lift z = deriv F v
  exact (mul_left_cancel₀ hWne hcancel).symm

private theorem zero_representative {C : CylinderData}
    (hL : CylinderLiftOnStrip C) {z : ℂ} (hz : z.im ∈ C.heights.interior) :
    ∃ j : ℤ, let v := z + (j : ℂ)
      v.im = z.im ∧ 0 ≤ v.re - C.x₀ z.im ∧ v.re - C.x₀ z.im < 1 ∧
      C.Δ v = C.Δ z ∧ deriv C.lift v = deriv C.lift z := by
  classical
  let U := C.heights.strip 4
  let D : ℂ → ℂ := fun w => if w ∈ U then C.Δ w else 0
  have mem_add_int (w : ℂ) (j : ℤ) : w + (j : ℂ) ∈ U ↔ w ∈ U := by
    change C.heights.lower < (↑((w + (j : ℂ)).im + 4) : EReal) ∧
      (↑((w + (j : ℂ)).im - 4) : EReal) < C.heights.upper ↔ _
    simp [U, RtCylDataSpec.CylinderInterval.strip]
  have hp : Function.Periodic D (1 : ℂ) := by
    intro w
    have hm : w + (1 : ℂ) ∈ U ↔ w ∈ U := by simpa using mem_add_int w 1
    by_cases hw : w ∈ U
    · simp [D, hw, hm.mpr hw, hL.2.1 w hw]
    · simp [D, hw, mt hm.mp hw]
  let j : ℤ := -⌊z.re - C.x₀ z.im⌋
  let v := z + (j : ℂ)
  have hvi : v.im = z.im := by simp [v]
  have hvr : v.re - C.x₀ z.im = (z.re - C.x₀ z.im) - ⌊z.re - C.x₀ z.im⌋ := by
    simp only [v, j, Complex.add_re, Complex.neg_re, Complex.intCast_re, Int.cast_neg]; ring
  have htrans (w : ℂ) (hw : w ∈ U) : C.Δ (w + (j : ℂ)) = C.Δ w := by
    have hh := hp.zsmul j w
    rw [zsmul_one] at hh
    simpa [D, hw, (mem_add_int w j).mpr hw] using hh
  have hzU : z ∈ U := by
    change C.heights.lower < (↑(z.im + 4) : EReal) ∧ (↑(z.im - 4) : EReal) < C.heights.upper
    exact ⟨hz.1.trans (EReal.coe_lt_coe_iff.mpr (by linarith)),
      (EReal.coe_lt_coe_iff.mpr (by linarith)).trans hz.2⟩
  refine ⟨j, hvi, ?_, ?_, htrans z hzU, ?_⟩
  · rw [hvr]; linarith [Int.floor_le (z.re - C.x₀ z.im)]
  · rw [hvr]; linarith [Int.lt_floor_add_one (z.re - C.x₀ z.im)]
  have ev : (fun w : ℂ => C.lift (w + (j : ℂ)) - (j : ℂ)) =ᶠ[𝓝 z] C.lift := by
    filter_upwards [hL.1.1.mem_nhds hzU] with w hw
    change w + (j : ℂ) + C.Δ (w + (j : ℂ)) - (j : ℂ) = w + C.Δ w
    rw [htrans w hw]
    ring
  have hvU : v ∈ U := (mem_add_int z j).mpr hzU
  have hd := (hL.1.2 v hvU).hasDerivAt
  have hshift : HasDerivAt (fun w : ℂ => w + (j : ℂ)) 1 z := (hasDerivAt_id z).add_const _
  have hh := (hd.comp z hshift).sub_const (j : ℂ)
  change HasDerivAt (fun w : ℂ => C.lift (w + (j : ℂ)) - (j : ℂ))
    (deriv C.lift v * 1) z at hh
  simpa only [mul_one] using hh.deriv.symm.trans ev.deriv_eq

private theorem exactPeriod_of_minimal {d : ℕ} {f : Rat d} {x : S} {h : ℕ}
    (hp : minimalPeriod f.val x = h) (hh : 0 < h) : HasExactPeriod f x h := by
  subst h
  refine ⟨hh, isPeriodicPt_minimalPeriod _ _, fun a ha hlt hfix => ?_⟩
  exact (not_le_of_gt hlt) ((show IsPeriodicPt f.val a x from hfix).minimalPeriod_le ha)

private theorem exists_bad_period_bound (f : AffineReturnMap) :
    ∃ B : ℕ, ∀ (z : ℂ) (h : ℕ), B < h →
      minimalPeriod f.map.val (sphereFinite z) = h →
      returnMultiplier f.map (sphereFinite z) h ≠ 1 ∧
      1 ≤ ‖returnMultiplier f.map (sphereFinite z) h‖ := by
  let bad : Set (Cycle f.map) := {C | IsAttractingCycle C ∨ IsParabolicCycle C}
  let p : Cycle f.map → ℕ := fun C => C.property.choose_spec.choose
  have hfin : bad.Finite := attractingOrParabolicCycles_finite f.map f.degree_ge_two
  obtain ⟨B, hB⟩ := (hfin.image p).bddAbove
  refine ⟨B, ?_⟩
  intro z h hlt hp
  have hex := exactPeriod_of_minimal hp (by omega)
  let C := cycleOf f.map (sphereFinite z) ⟨h, hex⟩
  have hzC : sphereFinite z ∈ C.val := ⟨0, rfl⟩
  have hm : returnMultiplier f.map (sphereFinite z) h = cycleMultiplier C :=
    multiplier_cycle C hzC hex
  have ha : C.property.choose ∈ C.val :=
    (congrArg (fun s : Set S => C.property.choose ∈ s)
      C.property.choose_spec.choose_spec.2).mpr ⟨0, rfl⟩
  have hcp : HasExactPeriod f.map (sphereFinite z) (p C) :=
    cycle_period_at ha hzC C.property.choose_spec.choose_spec.1
  have hperiod : p C = h := exact_period_unique hcp hex
  have hn : C ∉ bad := by
    intro hb
    have hh := hB (mem_image_of_mem p hb)
    rw [hperiod] at hh
    exact (not_le_of_gt hlt) hh
  constructor
  · intro h1
    apply hn
    right
    exact ⟨1, by decide, by rw [pow_one, ← hm, h1]⟩
  · by_contra! hatt
    apply hn
    left
    simpa only [IsAttractingCycle, ← hm] using hatt

private theorem cylinder_zeros_of_period_bound {ι : Type*} {l : Filter ι}
    {r : ι → CylinderReturn} {C : ι → CylinderData}
    (h : CylinderPartOne l r C)
    (hbound : ∀ᶠ i in l, ∀ z : ℂ,
      minimalPeriod (r i).affineMap.map.val (sphereFinite z) = (r i).h →
      returnMultiplier (r i).affineMap.map (sphereFinite z) (r i).h ≠ 1 ∧
      1 ≤ ‖returnMultiplier (r i).affineMap.map (sphereFinite z) (r i).h‖) :
    ∀ᶠ i in l, CylinderZeros (r i) (C i) := by
  filter_upwards [cylinderZeroExactPeriod l r C h, hbound, h.1,
    h.2.2.2.2.2.2.1 (1 / 2) (by norm_num),
    h.2.2.2.2.2.2.2.1 (1 / 2) (by norm_num),
    partOne_on_disks h 8 (by norm_num)] with i hper hmult hdata hval hder hD
  obtain ⟨_, _, hwin, _, hlift, heq⟩ := hdata
  intro z hz hΔ
  obtain ⟨j, hjim, hjlo, hjhi, hjΔ, hjder⟩ := zero_representative hlift hz
  let v := z + (j : ℂ)
  have hv : v.im ∈ (C i).heights.interior := by simpa only [v, hjim] using hz
  have hvΔ : (C i).Δ v = 0 := hjΔ.trans hΔ
  have hlo : 0 ≤ v.re - (C i).x₀ v.im := by simpa only [v, hjim] using hjlo
  have hhi : v.re - (C i).x₀ v.im < 1 := by simpa only [v, hjim] using hjhi
  have hvper := hper v hv hvΔ hlo hhi
  have hμ := lift_multiplier hwin hlift heq hval hder (hD _ (interior_withEnds hv))
    hv hvΔ (graph_coordinate hlo hhi)
  obtain ⟨hne, habs⟩ := hmult ((C i).W v) hvper
  rw [← hμ, hjder] at hne habs
  exact ⟨hne, habs, j, hjlo, hjhi, hvper⟩

theorem cylinderZerosFixed : cylinderZerosFixed_type := by
  intro f u r C hf hh hone
  obtain ⟨B, hB⟩ := exists_bad_period_bound f
  apply cylinder_zeros_of_period_bound hone
  have hlarge := tendsto_atTop.mp hh (B + 1)
  filter_upwards [hlarge] with n hn
  have hh' : B < (r n).h := hn
  intro z hp
  revert hp
  rw [hf n]
  exact hB z _ hh'

theorem cylinderZerosSuccessive : cylinderZerosSuccessive_type := by
  intro f outer inner r C hf hh hone
  apply cylinder_zeros_of_period_bound hone
  apply eventually_curry_iff.mpr
  filter_upwards [hh.2] with l hl
  obtain ⟨B, hB⟩ := exists_bad_period_bound (f l)
  have hlarge := tendsto_atTop.mp hl (B + 1)
  filter_upwards [hlarge] with n hn
  have hh' : B < (r (l, n)).h := hn
  intro z hp
  revert hp
  rw [hf l n]
  exact hB z _ hh'

end YeChenII
