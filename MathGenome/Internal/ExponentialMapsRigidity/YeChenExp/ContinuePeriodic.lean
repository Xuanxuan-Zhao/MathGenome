import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.ContinuePeriodic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PeriodicRoots
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Planar
import Mathlib.Analysis.Convex.Contractible

noncomputable section

open Filter Function Metric Set D12Complex
open scoped Topology

namespace YeChenExp

private theorem periodicEquation_continuous (n : ℕ) :
    Continuous (fun p : ℂ × ℂ => periodicEquation p.1 n p.2) :=
  (iterate_jointly_holomorphic n).continuous.sub continuous_snd

private structure PeriodicBranch (U : Set ℂ) (n : ℕ) (c z : ℂ) where
  domain : Set ℂ
  values : Set ℂ
  toFun : ℂ → ℂ
  center_mem : c ∈ domain
  root_mem : z ∈ values
  domain_subset : domain ⊆ U
  values_open : IsOpen values
  holomorphic : HolomorphicOn domain toFun
  at_center : toFun c = z
  mapsTo : MapsTo toFun domain values
  root : ∀ d ∈ domain, periodicEquation d n (toFun d) = 0
  unique : ∀ d ∈ domain, ∀ w ∈ values, periodicEquation d n w = 0 → w = toFun d

private theorem localPeriodicBranch {U : Set ℂ} (hU : IsOpen U)
    (hzero : ∀ c ∈ U, c ≠ 0)
    (hrep : ∀ c ∈ U, ∀ (n : ℕ) (z : ℂ), PeriodicPoint c n z → Repelling c n z)
    {n : ℕ} (hn : 0 < n) {c z : ℂ} (hc : c ∈ U)
    (hz : periodicEquation c n z = 0) : Nonempty (PeriodicBranch U n c z) := by
  have hp : PeriodicPoint c n z := ⟨hn, sub_eq_zero.mp hz⟩
  have hm : multiplier c n z ≠ 1 := by
    have h : 1 < ‖multiplier c n z‖ := (hrep c hc n z hp).2
    intro he
    simp [he] at h
  obtain ⟨ε, ρ, hε, hρ, _, hg, hd, hb⟩ :=
    simplePeriodicRoot c z n (hzero c hc) hn hz hm
  refine ⟨⟨ball c ε ∩ U, ball z ρ, periodicRootMoment (fun _ w => w) n z ρ,
    ⟨mem_ball_self hε, hc⟩, mem_ball_self hρ, inter_subset_right, isOpen_ball,
    ⟨isOpen_ball.inter hU, fun d hd' => (hd d hd'.1).differentiableAt
      (isOpen_ball.mem_nhds hd'.1)⟩, hg, ?_, ?_, ?_⟩⟩
  · exact fun d hd' => (hb d hd'.1).2.1
  · exact fun d hd' => (hb d hd'.1).2.2.1
  · exact fun d hd' => (hb d hd'.1).2.2.2.2


/-- A periodic lift on a half-open interval has a finite cluster point at its right end. -/
private theorem periodicLift_hasCluster {c L z : ℝ → ℂ} {T : ℝ}
    (hT : 0 < T) (hc : Continuous c) (hL : Continuous L)
    (hexp : ∀ t, Complex.exp (L t) = c t) (hcn : ∀ t, c t ≠ 0)
    {n : ℕ} (hn : 0 < n) (hz : ContinuousOn z (Ico 0 T))
    (hroot : ∀ t ∈ Ico 0 T, periodicEquation (c t) n (z t) = 0) :
    ∃ p, MapClusterPt p (𝓝[<] T) z := by
  classical
  by_contra! hcluster
  have hlarge (R : ℝ) : ∀ᶠ t in 𝓝[<] T, R < ‖z t‖ := by
    by_contra h
    have hf : ∃ᶠ t in 𝓝[<] T, z t ∈ closedBall 0 R := by
      change ¬ (∀ᶠ t in 𝓝[<] T, z t ∉ closedBall 0 R)
      simpa only [mem_closedBall, dist_zero_right, not_le] using h
    obtain ⟨p, _, hp⟩ := (isCompact_closedBall (0 : ℂ) R).exists_mapClusterPt_of_frequently hf
    exact hcluster p hp
  let w (j : ℕ) (t : ℝ) : ℂ := (f (c t))^[j] (z t)
  have hwc (j : ℕ) : ContinuousOn (w j) (Ico 0 T) :=
    (iterate_jointly_holomorphic j).continuous.comp_continuousOn (hc.continuousOn.prodMk hz)
  have hstep (j : ℕ) (t : ℝ) : w (j + 1) t = c t * Complex.exp (w j t) :=
    Function.iterate_succ_apply' (f (c t)) j (z t)
  have hcycle (t : ℝ) (ht : t ∈ Ico 0 T) : w n t = w 0 t :=
    sub_eq_zero.mp (hroot t ht)
  have hdom : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T :=
    mem_of_superset (Ioo_mem_nhdsLT hT) fun _ ht => ⟨ht.1.le, ht.2⟩
  let B := ‖c T‖ + 1
  have hB : ∀ᶠ t in 𝓝[<] T, ‖c t‖ < B := by
    apply nhdsWithin_le_nhds
    exact hc.continuousAt.norm.eventually_mem (Iio_mem_nhds (by dsimp [B]; linarith))
  have hBp : 0 ≤ B := by dsimp [B]; positivity
  have hlarge' (k : ℕ) (hk : k ≤ n) (R : ℝ) :
      ∀ᶠ t in 𝓝[<] T, R < ‖w k t‖ := by
    induction hk using Nat.decreasingInduction generalizing R with
    | self =>
      filter_upwards [hdom, hlarge R] with t ht h
      rwa [hcycle t ht]
    | of_succ k hk ih =>
      filter_upwards [hB, ih (B * Real.exp R)] with t ht h
      by_contra! hle
      rw [hstep, norm_mul, Complex.norm_exp] at h
      have hle' := Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hle)
      exact (not_lt_of_ge (mul_le_mul ht.le hle' (Real.exp_pos _).le hBp)) h
  have hright (j : ℕ) (hj : j < n) : ∀ᶠ t in 𝓝[<] T, 0 < (w j t).re := by
    filter_upwards [hB, hlarge' (j + 1) hj B] with t ht h
    by_contra! hle
    rw [hstep, norm_mul, Complex.norm_exp] at h
    have he : Real.exp (w j t).re ≤ 1 := Real.exp_le_one_iff.mpr hle
    nlinarith [mul_le_mul_of_nonneg_left he (norm_nonneg (c t))]
  have hright' (j : ℕ) (hj : j ≤ n) : ∀ᶠ t in 𝓝[<] T, 0 < (w j t).re := by
    rcases hj.lt_or_eq with h | rfl
    · exact hright j h
    · filter_upwards [hdom, hright 0 hn] with t ht h
      simpa only [hcycle t ht] using h
  have hall : ∀ᶠ t in 𝓝[<] T, t ∈ Ico 0 T ∧
      (∀ j ∈ Finset.range (n + 1), 0 < (w j t).re ∧ 1 < ‖w j t‖) ∧
      ‖L t‖ < ‖L T‖ + 1 := by
    refine hdom.and ((Finset.eventually_all _).2 ?_ |>.and ?_)
    · intro j hj
      have h : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact (hright' j h).and (hlarge' j h 1)
    · apply nhdsWithin_le_nhds
      exact hL.continuousAt.norm.eventually_mem (Iio_mem_nhds (by linarith))
  obtain ⟨s, hs, htail⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hall
  obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.mpr (show s < T from hs)
  let P : ℂ := 2 * Real.pi * Complex.I
  have hP : P ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  let K (j : ℕ) (t : ℝ) := (w j t - Complex.log (w (j + 1) t) + L t) / P
  have hK (j : ℕ) (hj : j < n) (t : ℝ) (ht : t ∈ Ioo s T) :
      K j t = K j t₀ := by
    have hcont : ContinuousOn (K j) (Ioo s T) := by
      apply ContinuousOn.div_const
      refine ((hwc j |>.mono fun t ht => (htail ht).1).sub ?_).add hL.continuousOn
      apply ContinuousOn.clog (hwc (j + 1) |>.mono fun t ht => (htail ht).1)
      intro t ht
      exact Complex.mem_slitPlane_iff.mpr
        (Or.inl ((htail ht).2.1 (j + 1) (Finset.mem_range.mpr (by omega))).1)
    have hcast : MapsTo (K j) (Ioo s T) (range ((↑) : ℤ → ℂ)) := by
      intro t ht
      have hnext : w (j + 1) t ≠ 0 := by
        have hnrm := ((htail ht).2.1 (j + 1) (Finset.mem_range.mpr (by omega))).2
        intro he
        rw [he, norm_zero] at hnrm
        exact (not_lt_of_ge zero_le_one) hnrm
      have he : Complex.exp (w j t) = Complex.exp (Complex.log (w (j + 1) t) - L t) := by
        rw [Complex.exp_sub, hexp, Complex.exp_log hnext, hstep, mul_comm, mul_div_cancel_right₀ _ (hcn t)]
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
      refine ⟨k, ?_⟩
      dsimp [K]
      apply (eq_div_iff hP).2
      rw [hk]
      ring
    exact isPreconnected_Ioo.constant_of_mapsTo
      Complex.isClosedEmbedding_intCast.1.1.isDiscrete_range hcont hcast ht ht₀
  have hlog (u : ℂ) (hu : 1 < ‖u‖) :
      ‖Complex.log u‖ ≤ ‖u‖ / 2 + Real.log 2 + Real.pi := by
    have hu' : 0 < ‖u‖ := by linarith
    have h := Real.log_le_sub_one_of_pos (show 0 < ‖u‖ / 2 by positivity)
    rw [Real.log_div hu'.ne' (by norm_num)] at h
    have him : |(Complex.log u).im| ≤ Real.pi :=
      abs_le.mpr ⟨(Complex.neg_pi_lt_log_im u).le, Complex.log_im_le_pi u⟩
    calc
      ‖Complex.log u‖ ≤ |(Complex.log u).re| + |(Complex.log u).im| := by
        conv_lhs => rw [← Complex.re_add_im (Complex.log u)]
        simpa [norm_mul] using norm_add_le ((Complex.log u).re : ℂ)
          ((Complex.log u).im * Complex.I)
      _ ≤ ‖u‖ / 2 + Real.log 2 + Real.pi := by
        rw [Complex.log_re, abs_of_nonneg (Real.log_nonneg hu.le)]
        linarith
  let A := fun j : ℕ => Real.log 2 + Real.pi + (‖L T‖ + 1) + ‖K j t₀ * P‖
  obtain ⟨m, hm, hmaxA⟩ := Finset.exists_max_image (Finset.range n) A
    ⟨0, Finset.mem_range.mpr hn⟩
  obtain ⟨t, ht, hbig⟩ := ((show ∀ᶠ t in 𝓝[<] T, t ∈ Ioo s T from Ioo_mem_nhdsLT hs).and
    (hlarge (2 * A m))).exists
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range n) (fun j => ‖w j t‖)
    ⟨0, Finset.mem_range.mpr hn⟩
  have hj' := Finset.mem_range.mp hj
  have hnext : ‖w (j + 1) t‖ ≤ ‖w j t‖ := by
    by_cases hh : j + 1 < n
    · exact hmax _ (Finset.mem_range.mpr hh)
    · rw [show j + 1 = n by omega, hcycle t (htail ht).1]
      exact hmax 0 (Finset.mem_range.mpr hn)
  have heq : w j t = Complex.log (w (j + 1) t) - L t + K j t₀ * P := by
    have he := (div_eq_iff hP).mp (hK j hj' t ht)
    change w j t - Complex.log (w (j + 1) t) + L t = K j t₀ * P at he
    linear_combination he
  have hb : ‖w j t‖ ≤ ‖w (j + 1) t‖ / 2 + A j := by
    have ha := hlog (w (j + 1) t)
      ((htail ht).2.1 (j + 1) (Finset.mem_range.mpr (by omega))).2
    calc
      ‖w j t‖ ≤ ‖Complex.log (w (j + 1) t) - L t‖ + ‖K j t₀ * P‖ := by
        rw [heq]
        exact norm_add_le _ _
      _ ≤ ‖w (j + 1) t‖ / 2 + A j := by
        have hb := norm_sub_le (Complex.log (w (j + 1) t)) (L t)
        have hLbound := (htail ht).2.2
        dsimp [A]
        linarith
  have hzmax : ‖z t‖ ≤ ‖w j t‖ := hmax 0 (Finset.mem_range.mpr hn)
  linarith [hmaxA j hj]


private def HasLocalBranches (R : ℝ → ℂ → Prop) : Prop :=
  ∀ t p, R t p →
    ∃ (A W : Set _) (g : ℝ → ℂ), IsOpen A ∧ IsOpen W ∧ t ∈ A ∧ p ∈ W ∧
      ContinuousOn g A ∧ g t = p ∧
      (∀ s ∈ A, R s (g s)) ∧ ∀ s ∈ A, ∀ q ∈ W, R s q → q = g s

private theorem eqOn_of_localBranches {R : ℝ → ℂ → Prop} (hlocal : HasLocalBranches R)
    {S : Set ℝ} (hS : IsPreconnected S) {u v : ℝ → ℂ}
    (hu : ContinuousOn u S) (hv : ContinuousOn v S)
    (hru : ∀ t ∈ S, R t (u t)) (hrv : ∀ t ∈ S, R t (v t))
    {s : ℝ} (hs : s ∈ S) (he : u s = v s) : EqOn u v S := by
  let : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  let E : Set S := {t | u t = v t}
  have hu' : Continuous (fun t : S => u t) := continuousOn_iff_continuous_domRestrict.mp hu
  have hv' : Continuous (fun t : S => v t) := continuousOn_iff_continuous_domRestrict.mp hv
  have hE : IsClopen E := by
    refine ⟨isClosed_eq hu' hv', isOpen_iff_mem_nhds.mpr ?_⟩
    intro t ht
    obtain ⟨A, W, g, hA, hW, htA, htW, _, _, _, huniq⟩ :=
      hlocal t (u t) (hru t t.2)
    have htv : v t ∈ W := by rwa [show v t = u t from ht.symm]
    filter_upwards [continuous_subtype_val.continuousAt.eventually_mem (hA.mem_nhds htA),
      hu'.continuousAt.eventually_mem (hW.mem_nhds htW),
      hv'.continuousAt.eventually_mem (hW.mem_nhds htv)] with x hx hxu hxv
    exact (huniq x hx (u x) hxu (hru x x.2)).trans (huniq x hx (v x) hxv (hrv x x.2)).symm
  have hfull := hE.eq_univ ⟨⟨s, hs⟩, he⟩
  intro t ht
  show (⟨t, ht⟩ : S) ∈ E
  rw [hfull]
  trivial

/-- Glue the unique partial lifts on initial intervals and use a cluster point
to extend the lift at the supremum of their right endpoints. -/
private theorem extendRootLift {R : ℝ → ℂ → Prop} (hlocal : HasLocalBranches R)
    (hclosed : IsClosed {p : ℝ × ℂ | R p.1 p.2})
    (hcluster : ∀ (T : ℝ) (z : ℝ → ℂ), 0 < T → ContinuousOn z (Ico 0 T) →
      (∀ t ∈ Ico 0 T, R t (z t)) → ∃ p, MapClusterPt p (𝓝[<] T) z)
    {z₀ : ℂ} (hz₀ : R 0 z₀) :
    ∃ z : ℝ → ℂ, ContinuousOn z (Icc 0 1) ∧ z 0 = z₀ ∧ ∀ t ∈ Icc 0 1, R t (z t) := by
  classical
  let Lift (s : ℝ) (z : ℝ → ℂ) :=
    ContinuousOn z (Icc 0 s) ∧ z 0 = z₀ ∧ ∀ t ∈ Icc 0 s, R t (z t)
  let S : Set ℝ := {s | s ∈ Icc 0 1 ∧ ∃ z, Lift s z}
  have hSb : BddAbove S := ⟨1, fun _ hs => hs.1.2⟩
  have start : ∃ s ∈ S, 0 < s := by
    obtain ⟨A, W, g, hA, _, h0, _, hg, he, hr, _⟩ := hlocal 0 z₀ hz₀
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hA 0 h0
    let s := min (ε / 2) 1
    have hs : 0 < s := lt_min (by linarith) zero_lt_one
    have hAs : Icc 0 s ⊆ A := by
      intro x hx
      apply hsub
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
      have hx' := hx.2.trans (min_le_left (ε / 2) 1)
      linarith
    exact ⟨s, ⟨⟨hs.le, min_le_right _ _⟩, g, hg.mono hAs, he,
      fun x hx => hr x (hAs hx)⟩, hs⟩
  let T := sSup S
  have hT : 0 < T := by
    obtain ⟨s, hs, hp⟩ := start
    exact hp.trans_le (le_csSup hSb hs)
  have hSn : S.Nonempty := by obtain ⟨s, hs, _⟩ := start; exact ⟨s, hs⟩
  have hT1 : T ≤ 1 := csSup_le hSn
    (fun _ hs => hs.1.2)
  have cover (t : ℝ) (ht : t < T) : ∃ s ∈ S, t < s := exists_lt_of_lt_csSup hSn ht
  let zS (s : S) : ℝ → ℂ := s.2.2.choose
  have hS (s : S) : Lift s (zS s) := s.2.2.choose_spec
  have hagree (s s' : S) (t : ℝ) (ht : 0 ≤ t) (hts : t ≤ s) (hts' : t ≤ s') :
      zS s t = zS s' t := by
    have hsub : Icc 0 t ⊆ Icc 0 (s : ℝ) := fun x hx => ⟨hx.1, hx.2.trans hts⟩
    have hsub' : Icc 0 t ⊆ Icc 0 (s' : ℝ) := fun x hx => ⟨hx.1, hx.2.trans hts'⟩
    exact eqOn_of_localBranches hlocal isPreconnected_Icc ((hS s).1.mono hsub)
      ((hS s').1.mono hsub') (fun x hx => (hS s).2.2 x (hsub hx))
      (fun x hx => (hS s').2.2 x (hsub' hx)) (left_mem_Icc.mpr ht)
      ((hS s).2.1.trans (hS s').2.1.symm) ⟨ht, le_rfl⟩
  let z (t : ℝ) : ℂ := if ht : t < T then zS ⟨(cover t ht).choose,
    (cover t ht).choose_spec.1⟩ t else 0
  have hzS (s : S) (t : ℝ) (ht : t ∈ Ico 0 T) (hts : t ≤ s) : z t = zS s t := by
    rw [show z t = _ from dite_eq_left ht.2]
    exact hagree _ _ _ ht.1 (cover t ht.2).choose_spec.2.le hts
  have hz0 : z 0 = z₀ := by
    obtain ⟨s, hs, hp⟩ := start
    exact (hzS ⟨s, hs⟩ 0 ⟨le_rfl, hT⟩ hp.le).trans (hS ⟨s, hs⟩).2.1
  have hzroot (t : ℝ) (ht : t ∈ Ico 0 T) : R t (z t) := by
    obtain ⟨s, hs, hts⟩ := cover t ht.2
    rw [hzS ⟨s, hs⟩ t ht hts.le]
    exact (hS ⟨s, hs⟩).2.2 t ⟨ht.1, hts.le⟩
  have hzc : ContinuousOn z (Ico 0 T) := by
    intro t ht
    obtain ⟨s, hs, hts⟩ := cover t ht.2
    have he : z =ᶠ[𝓝[Ico 0 T] t] zS ⟨s, hs⟩ := by
      filter_upwards [eventually_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds hts)] with x hx hxs
      exact hzS ⟨s, hs⟩ x hx hxs.le
    have hsub : 𝓝[Ico 0 T] t ≤ 𝓝[Icc 0 s] t := by
      apply le_inf nhdsWithin_le_nhds
      rw [le_principal_iff]
      filter_upwards [eventually_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds hts)] with x hx hxs
      exact ⟨hx.1, hxs.le⟩
    have hcont : ContinuousWithinAt (zS ⟨s, hs⟩) (Ico 0 T) t :=
      ((hS ⟨s, hs⟩).1 t ⟨ht.1, hts.le⟩).mono_left hsub
    exact hcont.congr_of_eventuallyEq he (hzS ⟨s, hs⟩ t ht hts.le)
  obtain ⟨p, hp⟩ := hcluster T z hT hzc hzroot
  have hpair : MapClusterPt (T, p) (𝓝[<] T) (fun t => (t, z t)) := by
    rw [mapClusterPt_iff_frequently]
    intro U hU
    obtain ⟨A, hA, B, hB, hsub⟩ := mem_nhds_prod_iff.mp hU
    exact ((hp.frequently hB).and_eventually (nhdsWithin_le_nhds hA)).mono
      fun t ht => hsub ⟨ht.2, ht.1⟩
  have hR : R T p := hclosed.mem_of_mapClusterPt hpair
    ((show ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T from Ioo_mem_nhdsLT hT).mono
      fun t ht => hzroot t ⟨ht.1.le, ht.2⟩)
  obtain ⟨A, W, g, hA, hW, hTA, hpW, hg, _, hrg, huniq⟩ := hlocal T p hR
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hA T hTA
  let b := min (T + ε / 2) 1
  have hTb : T ≤ b := le_min (by linarith) hT1
  have htube : ∃ t, t ∈ Ioo 0 T ∧ t ∈ ball T ε ∧ z t ∈ W :=
    ((hp.frequently (hW.mem_nhds hpW)).and_eventually
      ((show ∀ᶠ t in 𝓝[<] T, t ∈ Ioo 0 T from Ioo_mem_nhdsLT hT).and
        (nhdsWithin_le_nhds (ball_mem_nhds T hε)))).mono
      (fun _ h => ⟨h.2.1, h.2.2, h.1⟩) |>.exists
  obtain ⟨s, hs, hsA, hsW⟩ := htube
  have hsB : s ≤ b := hs.2.le.trans hTb
  have hsAb : Icc s b ⊆ A := by
    intro t ht
    apply hsub
    rw [mem_ball, Real.dist_eq] at hsA ⊢
    rw [abs_lt] at hsA ⊢
    have htb := ht.2.trans (min_le_left (T + ε / 2) 1)
    constructor <;> linarith [ht.1]
  have he : z s = g s := huniq s (hsub hsA) (z s) hsW (hzroot s ⟨hs.1.le, hs.2⟩)
  let y (t : ℝ) := if t ≤ s then z t else g t
  have hleft : EqOn y z (Icc 0 s) := fun t ht => ite_eq_left ht.2
  have hright : EqOn y g (Icc s b) := by
    intro t ht
    by_cases h : t ≤ s
    · obtain rfl := le_antisymm h ht.1
      exact (ite_eq_left le_rfl).trans he
    · exact ite_eq_right h
  have hy : Lift b y := by
    refine ⟨?_, (hleft (left_mem_Icc.mpr hs.1.le)).trans hz0, ?_⟩
    · rw [← Icc_union_Icc_eq_Icc hs.1.le hsB]
      exact ((hzc.mono (fun t ht => ⟨ht.1, ht.2.trans_lt hs.2⟩)).congr hleft)
        |>.union_of_isClosed ((hg.mono hsAb).congr hright) isClosed_Icc isClosed_Icc
    · rw [← Icc_union_Icc_eq_Icc hs.1.le hsB]
      rintro t (ht | ht)
      · rw [hleft ht]
        exact hzroot t ⟨ht.1, ht.2.trans_lt hs.2⟩
      · rw [hright ht]
        exact hrg t (hsAb ht)
  have hbS : b ∈ S := ⟨⟨hT.le.trans hTb, min_le_right _ _⟩, y, hy⟩
  have hbT := le_csSup hSb hbS
  have hb1 : b = 1 := by
    rcases min_choice (T + ε / 2) 1 with he | he
    · change b = T + ε / 2 at he
      linarith
    · exact he
  exact ⟨y, by simpa only [Lift, hb1] using hy⟩


private def PeriodicBranch.germ {U : Set ℂ} {n : ℕ} {c z : ℂ}
    (b : PeriodicBranch U n c z) : HolomorphicGerm c :=
  HolomorphicGerm.ofFunction b.toFun b.holomorphic b.center_mem

private theorem PeriodicBranch.germ_at {U : Set ℂ} {n : ℕ} {c z d w : ℂ}
    (b : PeriodicBranch U n c z) (e : PeriodicBranch U n d w)
    (hd : d ∈ b.domain) (hw : w = b.toFun d) :
    e.germ.val = (b.toFun : Germ (𝓝 d) ℂ) := by
  apply Germ.coe_eq.mpr
  have hW : e.toFun d ∈ b.values := by
    rw [e.at_center, hw]
    exact b.mapsTo hd
  filter_upwards [b.holomorphic.1.mem_nhds hd, e.holomorphic.1.mem_nhds e.center_mem,
    (e.holomorphic.2 d e.center_mem).continuousAt.eventually_mem (b.values_open.mem_nhds hW)]
      with v hv hv' hval
  exact b.unique v hv (e.toFun v) hval (e.root v hv')

theorem continuePeriodicRoot : Specs.YeChenExp.ContinuePeriodic.continuePeriodicRoot_type := by
  classical
  intro a r hr hclosure hrep c₀ z₀ n hc₀ hn hz₀
  let U := ball a r
  have hU : IsOpen U := isOpen_ball
  have hne : ∀ c ∈ U, c ≠ 0 := fun c hc => fun hz => (hclosure (subset_closure hc)) hz
  have hconv : Convex ℝ U := convex_ball a r
  have hnonempty : U.Nonempty := ⟨a, mem_ball_self hr⟩
  have hdomain : IsDomain U := ⟨hnonempty, hU, hconv.isPreconnected⟩
  let : ContractibleSpace U := hconv.contractibleSpace hnonempty
  obtain ⟨L, hL, hLexp⟩ :=
    exists_holomorphicLog U hdomain inferInstance id ⟨hU, fun _ _ => differentiableAt_id⟩ hne
  let b₀ := Classical.choice (localPeriodicBranch hU hne hrep hn hc₀ hz₀)
  refine ⟨b₀.germ, b₀.at_center, ?_⟩
  intro γ hγ₀ hγ hγU
  subst c₀
  let c (t : ℝ) := γ (projIcc 0 1 zero_le_one t)
  have hc : Continuous c := hγ.comp continuous_projIcc
  have hcU (t : ℝ) : c t ∈ U := hγU _
  have hL' : Continuous (L ∘ c) :=
    (show ContinuousOn L U from fun x hx => (hL.2 x hx).continuousAt.continuousWithinAt)
      |>.comp_continuous hc (fun t => hcU t)
  have ht (t : unitInterval) : c t = γ t := congrArg γ (projIcc_val _ t)
  let R (t : ℝ) (z : ℂ) := periodicEquation (c t) n z = 0
  have hlocal : HasLocalBranches R := by
    intro t z hz
    let b := Classical.choice (localPeriodicBranch hU hne hrep hn (hcU t) hz)
    refine ⟨c ⁻¹' b.domain, b.values, b.toFun ∘ c, b.holomorphic.1.preimage hc,
      b.values_open, b.center_mem, b.root_mem, ?_, b.at_center, ?_, ?_⟩
    · exact (fun x hx => (b.holomorphic.2 (c x) hx).continuousAt.comp_continuousWithinAt
        hc.continuousAt.continuousWithinAt)
    · intro s hs
      exact b.root (c s) hs
    · intro s hs w hw hroot
      exact b.unique (c s) hs w hw hroot
  have hclosed : IsClosed {p : ℝ × ℂ | R p.1 p.2} :=
    isClosed_eq ((periodicEquation_continuous n).comp
      ((hc.comp continuous_fst).prodMk continuous_snd)) continuous_const
  have hzero : R 0 z₀ := by
    change periodicEquation (c ((0 : unitInterval) : ℝ)) n z₀ = 0
    rw [ht]
    exact hz₀
  obtain ⟨z, hzc, hzstart, hzr⟩ := extendRootLift hlocal hclosed
    (fun T w hT hw hwR => periodicLift_hasCluster hT hc hL'
      (fun t => hLexp (c t) (hcU t)) (fun t => hne (c t) (hcU t)) hn hw hwR) hzero
  let v (t : unitInterval) := z t
  have hv : Continuous v := continuousOn_iff_continuous_domRestrict.mp hzc
  have hvr (t : unitInterval) : periodicEquation (γ t) n (v t) = 0 := by
    rw [← ht t]
    exact hzr t t.2
  let b (t : unitInterval) : PeriodicBranch U n (γ t) (v t) :=
    Classical.choice (localPeriodicBranch hU hne hrep hn (hγU t) (hvr t))
  let Φ : GermFamily γ := fun t => (b t).germ
  refine ⟨Φ, ⟨hdomain, hγ, hγU, ?_, ?_⟩, ?_⟩
  · apply Subtype.ext
    exact b₀.germ_at (b 0) b₀.center_mem (hzstart.trans b₀.at_center.symm)
  · intro s
    let I : Set unitInterval := γ ⁻¹' (b s).domain ∩ v ⁻¹' (b s).values
    refine ⟨(b s).domain, (b s).toFun, I,
      ((b s).holomorphic.1.preimage hγ).inter ((b s).values_open.preimage hv),
      ⟨(b s).center_mem, (b s).root_mem⟩, (b s).holomorphic, ?_⟩
    intro t ht'
    exact ⟨ht'.1, (b s).germ_at (b t) ht'.1
      ((b s).unique (γ t) ht'.1 (v t) ht'.2 (hvr t))⟩
  · intro t
    refine ⟨(b t).toFun, rfl, ?_⟩
    have hmem : ∀ᶠ d in 𝓝 (γ t), d ∈ (b t).domain :=
      (b t).holomorphic.1.mem_nhds (b t).center_mem
    exact hmem.mono (b t).root

end YeChenExp
