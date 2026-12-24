import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JuliaLaws
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.AttractingBasin
import Mathlib.Analysis.Complex.LocallyUniformLimit

open Filter Function Metric Set
open scoped Topology

namespace YeChenExp

def cycleBasin (c : ℂ) (k : ℕ) (p : ℂ) : Set ℂ :=
  {x | AttractedToCycle c k p x}

private theorem continuous_iterate (c : ℂ) (n : ℕ) : Continuous (f c)^[n] :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_iterate c n x).continuousAt

private theorem exists_contracting_disk {c : ℂ} {k : ℕ} {p : ℂ}
    (hp : Attracting c k p) :
    ∃ r q : ℝ, 0 < r ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ x ∈ disk p r, dist ((f c)^[k] x) p ≤ q * dist x p := by
  obtain ⟨q, hq, hq1⟩ := exists_between hp.2
  have hq0 : 0 ≤ q := (norm_nonneg _).trans hq.le
  have hdiff : Differentiable ℂ ((f c)^[k]) :=
    fun z => (hasDerivAt_iterate c k z).differentiableAt
  have hsmooth : ContDiff ℂ 1 ((f c)^[k]) := hdiff.contDiff
  have hopen : IsOpen {z : ℂ | ‖deriv ((f c)^[k]) z‖ < q} :=
    isOpen_lt hsmooth.continuous_deriv_one.norm continuous_const
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen p hq
  refine ⟨r, q, hr, hq0, hq1, fun x hx => ?_⟩
  have hd := (convex_ball p r).norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hasDerivAt_iterate c k z).differentiableAt)
    (fun z hz => (show ‖deriv ((f c)^[k]) z‖ < q from hsub hz).le)
    (mem_ball_self hr) hx
  simpa only [dist_eq_norm, hp.1.2] using hd

private theorem contracting_disk_iterates {c : ℂ} {k : ℕ} {p : ℂ} {r q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcontract : ∀ x ∈ disk p r, dist ((f c)^[k] x) p ≤ q * dist x p)
    {x : ℂ} (hx : x ∈ disk p r) (n : ℕ) :
    ((f c)^[k])^[n] x ∈ disk p r ∧
      dist (((f c)^[k])^[n] x) p ≤ q ^ n * dist x p := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [iterate_succ_apply']
    refine ⟨?_, ?_⟩
    · exact (hcontract _ ih.1).trans_lt
        ((mul_le_of_le_one_left dist_nonneg hq1.le).trans_lt ih.1)
    · calc
        _ ≤ q * dist (((f c)^[k])^[n] x) p := hcontract _ ih.1
        _ ≤ q * (q ^ n * dist x p) := mul_le_mul_of_nonneg_left ih.2 hq0
        _ = q ^ (n + 1) * dist x p := by rw [pow_succ']; ring

private theorem attracting_uniform_disk {c : ℂ} {k : ℕ} {p : ℂ}
    (hp : Attracting c k p) :
    ∃ r : ℝ, 0 < r ∧ MapsTo ((f c)^[k]) (disk p r) (disk p r) ∧
      TendstoUniformlyOn (fun n : ℕ => ((f c)^[k])^[n]) (fun _ => p) atTop (disk p r) := by
  obtain ⟨r, q, hr, hq0, hq1, hcontract⟩ := exists_contracting_disk hp
  have hiter := fun x hx n => contracting_disk_iterates hq0 hq1 hcontract (x := x) hx n
  refine ⟨r, hr, fun x hx => by simpa using (hiter x hx 1).1, ?_⟩
  have ht : Tendsto (fun n : ℕ => q ^ n * r) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const r
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn x hx
  rw [dist_comm]
  exact ((hiter x hx n).2.trans
    (mul_le_mul_of_nonneg_left (mem_ball.mp hx).le (pow_nonneg hq0 _))).trans_lt hn

theorem attracting_iff_locallyUniform :
    Specs.YeChenExp.AttractingBasin.attracting_iff_locallyUniform_type := by
  intro c k p hp
  change Attracting c k p ↔ ∃ r : ℝ, 0 < r ∧
    TendstoLocallyUniformlyOn (fun n : ℕ => ((f c)^[k])^[n]) (fun _ => p) atTop (disk p r)
  constructor
  · intro ha
    obtain ⟨r, hr, _, hu⟩ := attracting_uniform_disk ha
    exact ⟨r, hr, hu.tendstoLocallyUniformlyOn⟩
  · rintro ⟨r, hr, hu⟩
    have hd := hu.deriv (Eventually.of_forall fun n => by
      rw [← iterate_mul]
      exact fun x _ => (hasDerivAt_iterate c (k * n) x).differentiableAt.differentiableWithinAt)
      isOpen_ball
    have ht := hd.tendsto_at (mem_ball_self hr)
    refine ⟨hp, tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp ?_⟩
    change Tendsto (fun n => deriv (((f c)^[k])^[n]) p) atTop
      (𝓝 (deriv (fun _ : ℂ => p) p)) at ht
    rw [deriv_const] at ht
    simp_rw [← iterate_mul] at ht
    change Tendsto (fun n => multiplier c (k * n) p) atTop (𝓝 0) at ht
    simpa only [multiplier_mul_period hp] using ht

private theorem cycle_mem_entry {c : ℂ} {k : ℕ} {p : ℂ} {r : ℝ}
    (hp : PeriodicPoint c k p) (hr : 0 < r) :
    cycle c k p ⊆ ⋃ n : ℕ, (f c)^[n] ⁻¹' disk p r := by
  rintro _ ⟨j, rfl⟩
  refine mem_iUnion.mpr ⟨k - j, ?_⟩
  change (f c)^[k - j] ((f c)^[j.val] p) ∈ disk p r
  rw [← iterate_add_apply, Nat.sub_add_cancel j.isLt.le, hp.2]
  exact mem_ball_self hr

private theorem tendsto_cycle_of_mem_disk {c : ℂ} {k : ℕ} {p : ℂ} {r : ℝ}
    (hk : 0 < k)
    (hu : TendstoUniformlyOn (fun n : ℕ => ((f c)^[k])^[n]) (fun _ => p) atTop (disk p r))
    {x : ℂ} (hx : x ∈ disk p r) :
    Tendsto (fun n : ℕ => infDist ((f c)^[n] x) (cycle c k p)) atTop (𝓝 0) := by
  have hphase (j : Fin k) :
      Tendsto (fun m : ℕ => (f c)^[j.val] (((f c)^[k])^[m] x))
        atTop (𝓝 ((f c)^[j.val] p)) :=
    ((continuous_iterate c j).tendsto p).comp (hu.tendsto_at hx)
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  have hall : ∀ᶠ m : ℕ in atTop, ∀ j : Fin k,
      dist ((f c)^[j.val] (((f c)^[k])^[m] x)) ((f c)^[j.val] p) < ε :=
    eventually_all.mpr fun j => (hphase j).eventually (ball_mem_nhds _ hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  refine ⟨N * k, fun n hn => ?_⟩
  let j : Fin k := ⟨n % k, Nat.mod_lt n hk⟩
  have heq : (f c)^[j.val] (((f c)^[k])^[n / k] x) = (f c)^[n] x := by
    rw [← iterate_mul, ← iterate_add_apply, Nat.mod_add_div]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
  exact (infDist_le_dist_of_mem (s := cycle c k p) ⟨j, rfl⟩).trans_lt
    (heq ▸ hN (n / k) ((Nat.le_div_iff_mul_le hk).mpr hn) j)

private theorem basin_eq_entry {c : ℂ} {k : ℕ} {p : ℂ} {r : ℝ}
    (hp : PeriodicPoint c k p) (hr : 0 < r)
    (hu : TendstoUniformlyOn (fun n : ℕ => ((f c)^[k])^[n]) (fun _ => p) atTop (disk p r)) :
    cycleBasin c k p = ⋃ n : ℕ, (f c)^[n] ⁻¹' disk p r := by
  ext x
  constructor
  · intro hx
    have hlim : Tendsto (fun n : ℕ => infDist ((f c)^[n] x) (cycle c k p)) atTop (𝓝 0) :=
      hx.2
    let V := ⋃ n : ℕ, (f c)^[n] ⁻¹' disk p r
    have hV : IsOpen V := isOpen_iUnion fun n => isOpen_ball.preimage (continuous_iterate c n)
    have hnear (j : Fin k) : ∃ δ : ℝ, 0 < δ ∧ ball ((f c)^[j.val] p) δ ⊆ V :=
      Metric.isOpen_iff.mp hV _ (cycle_mem_entry hp hr ⟨j, rfl⟩)
    choose δ hδ hsub using hnear
    let : Nonempty (Fin k) := ⟨⟨0, hp.1⟩⟩
    let ε : ℝ := Finset.univ.inf' Finset.univ_nonempty δ
    have hε : 0 < ε := (Finset.lt_inf'_iff _).mpr fun j _ => hδ j
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
    have hcycle : (cycle c k p).Nonempty := range_nonempty _
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := (infDist_lt_iff hcycle).mp hn
    have hentry : (f c)^[n] x ∈ V :=
      hsub j (hj.trans_le (Finset.inf'_le δ (Finset.mem_univ j)))
    obtain ⟨m, hm⟩ := mem_iUnion.mp hentry
    refine mem_iUnion.mpr ⟨m + n, ?_⟩
    change (f c)^[m + n] x ∈ disk p r
    rwa [iterate_add_apply]
  · intro hx
    obtain ⟨m, hm⟩ := mem_iUnion.mp hx
    have ht := tendsto_cycle_of_mem_disk hp.1 hu (show (f c)^[m] x ∈ disk p r from hm)
    refine ⟨hp, (tendsto_add_atTop_iff_nat m).mp ?_⟩
    simpa only [iterate_add_apply] using ht

private theorem contracting_disk_subset_fatou {c : ℂ} {k : ℕ} {p : ℂ} {r : ℝ}
    (hk : 0 < k) (hr : 0 < r) (hmap : MapsTo ((f c)^[k]) (disk p r) (disk p r)) :
    disk p r ⊆ Fatou c := by
  let K := ⋃ j : Fin k, (f c)^[j.val] '' closedBall p r
  have hK : IsCompact K := isCompact_iUnion fun j =>
    (isCompact_closedBall p r).image (continuous_iterate c j)
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have hbound (n : ℕ) (x : ℂ) (hx : x ∈ disk p r) : ‖(f c)^[n] x‖ ≤ M := by
    apply hM
    let j : Fin k := ⟨n % k, Nat.mod_lt n hk⟩
    refine mem_iUnion.mpr ⟨j, (((f c)^[k])^[n / k]) x, ?_, ?_⟩
    · exact ball_subset_closedBall (hmap.iterate _ hx)
    · rw [← iterate_mul, ← iterate_add_apply, Nat.mod_add_div]
  have hnorm := normal_of_locally_bounded (disk p r) (range fun n : ℕ => (f c)^[n])
    ⟨⟨p, mem_ball_self hr⟩, isOpen_ball, isPreconnected_ball⟩
    (by rintro _ ⟨n, rfl⟩; exact ⟨isOpen_ball, fun z _ =>
          (hasDerivAt_iterate c n z).differentiableAt⟩)
    (by
      intro L _ hL
      refine ⟨max M 0, le_max_right _ _, ?_⟩
      rintro _ ⟨n, rfl⟩ x hx
      exact (hbound n x (hL hx)).trans (le_max_left _ _))
  intro x hx
  refine ⟨p, r, hx, ?_⟩
  change D12Complex.SphericalCompleteness.SphericallyNormal (disk p r)
    ((fun g : ℂ → ℂ => D12Complex.sphereFinite ∘ g) '' range (fun n : ℕ => (f c)^[n])) at hnorm
  rwa [← range_comp] at hnorm

theorem attracting_cycle_basin : Specs.YeChenExp.AttractingBasin.attracting_cycle_basin_type := by
  intro c hc k p hp
  change p ∈ cycleBasin c k p ∧ IsOpen (cycleBasin c k p) ∧
    f c ⁻¹' cycleBasin c k p = cycleBasin c k p ∧ cycleBasin c k p ⊆ Fatou c
  obtain ⟨r, hr, hmap, hu⟩ := attracting_uniform_disk hp
  rw [basin_eq_entry hp.1 hr hu]
  refine ⟨mem_iUnion.mpr ⟨0, mem_ball_self hr⟩,
    isOpen_iUnion (fun n => isOpen_ball.preimage (continuous_iterate c n)), ?_, ?_⟩
  · ext x
    change (f c x ∈ ⋃ n : ℕ, (f c)^[n] ⁻¹' disk p r) ↔
      (x ∈ ⋃ n : ℕ, (f c)^[n] ⁻¹' disk p r)
    simp only [mem_iUnion, mem_preimage, ← iterate_succ_apply]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n + 1, hn⟩
    · rintro ⟨n, hn⟩
      cases n with
      | zero =>
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.1.1.ne'
        exact ⟨m, hm ▸ hmap hn⟩
      | succ m => exact ⟨m, hn⟩
  · intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    have hinv : ∀ m : ℕ, ∀ y : ℂ, (f c)^[m] y ∈ Fatou c → y ∈ Fatou c := by
      intro m
      induction m with
      | zero => exact fun _ h => h
      | succ m ih =>
        intro y hy
        rw [iterate_succ_apply] at hy
        have hfy : y ∈ f c ⁻¹' Fatou c := ih _ hy
        have heq : f c ⁻¹' Fatou c = Fatou c := preimage_fatou c hc
        rwa [heq] at hfy
    exact hinv n x (contracting_disk_subset_fatou hp.1.1 hr hmap hn)

private theorem attracting_of_conjugacy {c d : ℂ} (h : ℂ ≃ₜ ℂ)
    (hh : Semiconj h (f c) (f d)) {k : ℕ} {p : ℂ} (hp : Attracting c k p) :
    Attracting d k (h p) := by
  have hh' : Semiconj h ((f c)^[k]) ((f d)^[k]) := hh.iterate_right k
  have hper : PeriodicPoint d k (h p) :=
    ⟨hp.1.1, (hh' p).symm.trans (congrArg h hp.1.2)⟩
  apply (attracting_iff_locallyUniform d k (h p) hper).mpr
  obtain ⟨r, hr, _, hu⟩ := attracting_uniform_disk hp
  have hopen : IsOpen (h.symm ⁻¹' disk p r) := isOpen_ball.preimage h.symm.continuous
  obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hopen (h p)
    (by change h.symm (h p) ∈ disk p r; rw [h.symm_apply_apply]; exact mem_ball_self hr)
  refine ⟨s, hs, TendstoUniformlyOn.tendstoLocallyUniformlyOn
    (Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_)⟩
  have hnear : ContinuousAt (h : ℂ → ℂ) p := h.continuous.continuousAt
  obtain ⟨δ, hδ, hδsub⟩ := Metric.continuousAt_iff.mp hnear ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with n hn x hx
  have hclose := hδsub (by simpa only [dist_comm] using hn (h.symm x) (hsub hx) :
    dist (((f c)^[k])^[n] (h.symm x)) p < δ)
  rw [hh'.iterate_right n (h.symm x), h.apply_symm_apply] at hclose
  change dist (h p) (((f d)^[k])^[n] x) < ε
  rwa [dist_comm]

theorem attracting_conjugacy : Specs.YeChenExp.AttractingBasin.attracting_conjugacy_type := by
  intro c d h hh k p
  change Attracting c k p ↔ Attracting d k (h p)
  change Semiconj h (f c) (f d) at hh
  have hsymm : Semiconj h.symm (f d) (f c) := by
    intro x
    simpa only [h.symm_apply_apply, h.apply_symm_apply] using
      (congrArg h.symm (hh (h.symm x))).symm
  exact ⟨attracting_of_conjugacy h hh, fun hp => by
    simpa only [h.symm_apply_apply] using attracting_of_conjugacy h.symm hsymm hp⟩

theorem hyperbolic_conjugacy : Specs.YeChenExp.AttractingBasin.hyperbolic_conjugacy_type := by
  intro c d h hh
  change Hyperbolic c ↔ Hyperbolic d
  constructor
  · rintro ⟨k, p, hp⟩
    exact ⟨k, h p, (attracting_conjugacy c d h hh k p).mp hp⟩
  · rintro ⟨k, p, hp⟩
    exact ⟨k, h.symm p, (attracting_conjugacy c d h hh k (h.symm p)).mpr
      (by simpa only [h.apply_symm_apply])⟩

end YeChenExp
