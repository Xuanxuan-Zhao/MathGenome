import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MChartShrink
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MLogDeriv
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PeriodicDensity
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JuliaLaws
import Mathlib.Dynamics.PeriodicPts.Defs

open D12Complex Filter Function Metric Set
open scoped Topology

namespace YeChenExp

private theorem periodic_orbit_avoids_zero_disk {c z : ℂ} (hc : c ≠ 0)
    {p : ℕ} (hp : PeriodicPoint c p z) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, (f c)^[k] z ∉ ball 0 a := by
  let orbit := cycle c p z
  have hclosed : IsClosed orbit := (finite_range _).isClosed
  have hout : (0 : ℂ) ∈ orbitᶜ := by
    rintro ⟨j, hj⟩
    have hpos : 0 < j.val + p := by have := hp.1; omega
    have hf := iterate_ne_zero hc hpos z
    rw [iterate_add_apply, hp.2] at hf
    exact hf hj
  obtain ⟨a, ha, haSub⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl 0 hout
  have hper : IsPeriodicPt (f c) p z := hp.2
  exact ⟨a, ha, fun k hk => haSub hk
    ⟨⟨k % p, Nat.mod_lt _ hp.1⟩, hper.iterate_mod_apply _⟩⟩

private theorem julia_disk_not_all_iterates_injective {c x : ℂ} (hc : c ≠ 0)
    (hx : x ∈ YeChenExp.J c) {r : ℝ} (hr : 0 < r) :
    ¬ ∀ k : ℕ, 0 < k → InjOn (f c)^[k] (ball x r) := by
  intro hinj
  let U := ball x (r / 2)
  have hhalf : 0 < r / 2 := by positivity
  have hU : IsDomain U := ⟨⟨x, mem_ball_self hhalf⟩, isOpen_ball, isPreconnected_ball⟩
  let F : Set (ℂ → ℂ) := range fun k : ℕ => (f c)^[k]
  have hhol : ∀ g ∈ F, HolomorphicOn U g := by
    rintro _ ⟨k, rfl⟩
    exact ⟨isOpen_ball, fun z _ => (hasDerivAt_iterate c k z).differentiableAt⟩
  have hn : NormalOn U F := (normal_iff_sphericalDeriv_bounded U F hU hhol).2 (by
    intro K _ hKU
    refine ⟨max 1 (8 / r), ?_⟩
    rintro _ ⟨k, rfl⟩ z hz
    cases k with
    | zero =>
      apply le_trans _ (le_max_left _ _)
      change ‖deriv id z‖ / (1 + ‖z‖ ^ 2) ≤ 1
      rw [deriv_id, norm_one, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ‖z‖]
    | succ k =>
      let g := (f c)^[k + 1]
      have hsub : ball z (r / 2) ⊆ ball x r :=
        ball_subset_ball' (by have := mem_ball.mp (hKU hz); linarith)
      have hgu : UnivalentOn (ball z (r / 2)) g :=
        ⟨⟨isOpen_ball, fun w _ => (hasDerivAt_iterate c (k + 1) w).differentiableAt⟩,
          (hinj (k + 1) (Nat.succ_pos k)).mono hsub⟩
      have hq := quarter g z (r / 2) hhalf hgu
      have ho : (0 : ℂ) ∉ ball (g z) (r / 2 * ‖deriv g z‖ / 4) := by
        intro hzero
        obtain ⟨w, _, hw⟩ := hq hzero
        exact iterate_ne_zero hc (Nat.succ_pos k) w hw
      have hs : r / 2 * ‖deriv g z‖ / 4 ≤ ‖g z‖ := by
        simpa [mem_ball, dist_zero_left, not_lt] using ho
      apply le_trans _ (le_max_right _ _)
      change ‖deriv g z‖ / (1 + ‖g z‖ ^ 2) ≤ 8 / r
      rw [div_le_div_iff₀ (by positivity) hr]
      nlinarith [sq_nonneg (‖g z‖ - 1 / 2)])
  have hn' : SphericalCompleteness.SphericallyNormal (disk x (r / 2)) (iterateFamily c) := by
    change SphericalCompleteness.SphericallyNormal U
      (range ((fun g : ℂ → ℂ => sphereFinite ∘ g) ∘ fun k : ℕ => (f c)^[k]))
    rw [range_comp]
    exact hn
  exact hx ⟨x, r / 2, mem_ball_self hhalf, hn'⟩

theorem chart_deriv_tendsto_zero : Specs.YeChenExp.MChartShrink.chart_deriv_tendsto_zero_type := by
  intro l hl c v V Vn J vn m hc hV hv hexh hJ hvn hx hbounded hlocal
  obtain ⟨W, hW, hvW, hcase⟩ := hlocal
  obtain ⟨R, hR⟩ := hbounded
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp (hV.2.1.inter hW) v ⟨hv, hvW⟩
  let K := closedBall v (δ / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKsub : K ⊆ V ∩ W := (closedBall_subset_ball (by linarith)).trans hδsub
  let x := fun n => J n (vn n)
  let γ := fun n => deriv (J n) (vn n)
  change Tendsto γ l (𝓝 0)
  by_contra h
  rw [Metric.tendsto_nhds] at h
  push Not at h
  obtain ⟨ε, hε, hbig⟩ := h
  -- Restrict to indices where the derivative stays above the positive threshold.
  let L := l ⊓ 𝓟 {n | ε ≤ ‖γ n‖}
  have : L.NeBot := frequently_iff_neBot.mp (by simpa [dist_zero_right] using hbig)
  have hLl : L ≤ l := inf_le_left
  have hLbig : ∀ᶠ n in L, ε ≤ ‖γ n‖ := le_principal_iff.mp inf_le_right
  have hcompact : IsCompact (closedBall (0 : ℂ) R ∩ YeChenExp.J c) :=
    (isCompact_closedBall _ _).inter_right (julia_isClosed c)
  have hxmem : ∀ᶠ n in L, x n ∈ closedBall (0 : ℂ) R ∩ YeChenExp.J c := by
    filter_upwards [hR.filter_mono hLl, hx.filter_mono hLl] with n hb hj
    exact ⟨by simpa [dist_zero_right] using hb, hj⟩
  obtain ⟨x₀, hx₀, hcluster⟩ := hcompact.exists_mapClusterPt (f := L) (u := x) (le_principal_iff.mpr hxmem)
  let s : ℝ := δ / 4
  let r : ℝ := s * ε / 8
  have hs : 0 < s := by dsimp [s]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hclose : ∃ᶠ n in L, x n ∈ ball x₀ r :=
    hcluster.frequently (ball_mem_nhds _ hr)
  have hvnear : ∀ᶠ n in L, vn n ∈ ball v s := by
    have hvnear' : ∀ᶠ n in l, vn n ∈ ball v s := hvn (ball_mem_nhds v hs)
    exact hvnear'.filter_mono hLl
  have hcharts : ∀ᶠ n in L, UnivalentOn (Vn n) (J n) ∧ K ⊆ Vn n :=
    ((hJ.and (hexh K hK (fun _ hz => (hKsub hz).1))).filter_mono hLl)
  have himage : ∃ᶠ n in L, ball x₀ r ⊆ J n '' K := by
    refine (hclose.and_eventually (hvnear.and (hLbig.and hcharts))).mono ?_
    rintro n ⟨hnx, hnv, hng, hjn, hkn⟩
    have hd : ball (vn n) s ⊆ K := by
      apply ball_subset_closedBall.trans
      apply closedBall_subset_closedBall'
      have hnvs := mem_ball.mp hnv
      change s + dist (vn n) v ≤ δ / 2
      dsimp [s] at hnvs ⊢
      linarith
    have huniv : UnivalentOn (ball (vn n) s) (J n) :=
      ⟨⟨isOpen_ball, fun z hz => hjn.1.2 z (hkn (hd hz))⟩, hjn.2.mono (hd.trans hkn)⟩
    refine (ball_subset_ball' ?_).trans ((quarter (J n) (vn n) s hs huniv).trans (image_mono hd))
    change r + dist x₀ (x n) ≤ s * ‖γ n‖ / 4
    have hdist := mem_ball.mp hnx
    rw [dist_comm] at hdist
    dsimp [r] at *
    nlinarith [mul_le_mul_of_nonneg_left hng hs.le]
  rcases hcase with hzero | ⟨htime, hiter⟩
  · obtain ⟨z, hz, p, hp⟩ := periodic_point_in_julia_disk hc x₀ r
      ⟨x₀, mem_ball_self hr, hx₀.2⟩
    obtain ⟨a, ha, havoid⟩ := periodic_orbit_avoids_zero_disk hc hp
    have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact hW).mp hzero
      K (fun _ hz => (hKsub hz).2) hK
    have hsmall := ((Metric.tendstoUniformlyOn_iff.mp hu) a ha).filter_mono hLl
    obtain ⟨n, hnimage, hn⟩ := (himage.and_eventually hsmall).exists
    obtain ⟨w, hw, hwz⟩ := hnimage hz
    apply havoid (m n)
    rw [← hwz]
    have hdist : dist 0 ((f c)^[m n] (J n w)) < a := hn w hw
    exact mem_ball.mpr (by rwa [dist_comm])
  · apply julia_disk_not_all_iterates_injective hc hx₀.2 hr
    intro k hk
    obtain ⟨n, hsub, hn, hin⟩ := (himage.and_eventually
      (((tendsto_atTop.mp htime k).and hiter).filter_mono hLl)).exists
    intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := hsub ha
    obtain ⟨w, hw, rfl⟩ := hsub hb
    have heq : ((f c)^[m n] ∘ J n) u = ((f c)^[m n] ∘ J n) w := by
      change (f c)^[m n] (J n u) = (f c)^[m n] (J n w)
      rw [← Nat.sub_add_cancel hn, iterate_add_apply, iterate_add_apply, hab]
    rw [hin.2 (hKsub hu).2 (hKsub hw).2 heq]

end YeChenExp
