import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.PeriodicFatou
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FatouComponents
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.DiskAut
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Koebe
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NullEscape
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.Sequences
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenExp

open Set Filter Function D12Complex Metric
open scoped Topology

open private distance_scale_strict diskPhi_norm_mem from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.DiskAut

private theorem iterate_step {F : ℂ → ℂ} (x : ℂ) (j : ℕ) :
    F^[j + 1] x = F (F^[j] x) := Function.iterate_succ_apply' F j x

private theorem tendsto_diskDistance {ι : Type*} {l : Filter ι} {u v : ι → ℂ}
    {a b : ℂ} (ha : a ∈ unitDisk) (hb : b ∈ unitDisk)
    (hu : Tendsto u l (𝓝 a)) (hv : Tendsto v l (𝓝 b)) :
    Tendsto (fun i => diskDistance (u i) (v i)) l (𝓝 (diskDistance a b)) := by
  have hden := DiskAutomorphisms.denominator_ne_zero a ha b hb
  have hϕ : Tendsto (fun i => DiskPhi (u i) (v i)) l (𝓝 (DiskPhi a b)) := by
    unfold DiskPhi
    exact (hv.sub hu).div (tendsto_const_nhds.sub ((Complex.continuous_conj.continuousAt.tendsto.comp hu).mul hv)) hden
  have hr := (diskPhi_norm_mem ha hb).2
  have hratio : 0 < (1 + ‖DiskPhi a b‖) / (1 - ‖DiskPhi a b‖) :=
    div_pos (by positivity) (sub_pos.mpr hr)
  have hl := ((tendsto_const_nhds (x := (1 : ℝ))).add hϕ.norm).div (tendsto_const_nhds.sub hϕ.norm)
    (sub_ne_zero.mpr hr.ne')
  exact (Real.continuousAt_log hratio.ne').tendsto.comp hl

private theorem antitone_orbit_distance {U : Set ℂ} {F : ℂ → ℂ}
    (hU : IsOpen U) (hs : IsSimplyConnected U) (hp : U ≠ univ)
    (hF : HolomorphicOn U F) (hm : MapsTo F U U) {x : ℂ} (hx : x ∈ U) :
    Antitone (fun j : ℕ => riemannDistance U (F^[j] x) (F^[j + 1] x)) := by
  let z := fun j : ℕ => F^[j] x
  have hz (j : ℕ) : z j ∈ U := hm.iterate j hx
  have step (j : ℕ) : z (j + 1) = F (z j) := iterate_step x j
  have hcomp {y : ℂ} (hy : y ∈ U) : connectedComponentIn U y = U :=
    hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hy
  have hr {y : ℂ} (hy : y ∈ U) : IsRiemannComponent U y :=
    isRiemannComponent_of_domain hU hs hp hy
  apply antitone_nat_of_succ_le
  intro j
  have he := schwarzPick_riemann_distance (f := F) (z := z (j + 1)) (hr (hz j)) (hr (hm (hz j)))
    (by rwa [hcomp (hz j)]) (by rwa [hcomp (hz j), hcomp (hm (hz j))])
    (by simpa only [hcomp (hz j)] using hz (j + 1))
  simpa only [riemannDistance, ← step] using he

private theorem no_interior_cluster {U : Set ℂ} {F : ℂ → ℂ}
    (hU : IsOpen U) (hs : IsSimplyConnected U) (hp : U ≠ univ)
    (hF : HolomorphicOn U F) (hm : MapsTo F U U)
    (hfix : ¬ ∃ x ∈ U, F x = x) {x p : ℂ} (hx : x ∈ U) (hpu : p ∈ U) :
    ¬ MapClusterPt p atTop (fun j : ℕ => F^[j] x) := by
  let z := fun j : ℕ => F^[j] x
  have hz (j : ℕ) : z j ∈ U := hm.iterate j hx
  have step (j : ℕ) : z (j + 1) = F (z j) := iterate_step x j
  have hcomp {y : ℂ} (hy : y ∈ U) : connectedComponentIn U y = U :=
    hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hy
  have hr {y : ℂ} (hy : y ∈ U) : IsRiemannComponent U y :=
    isRiemannComponent_of_domain hU hs hp hy
  let d := fun j => riemannDistance U (z j) (z (j + 1))
  have hanti : Antitone d := antitone_orbit_distance hU hs hp hF hm hx
  let ψ := (normalizedRiemannPair U x).1
  let φ := (normalizedRiemannPair U x).2
  have hpair : BiholomorphicPair unitDisk U ψ φ := by
    have h := (normalized_riemann_pair (hr hx)).2.1
    rwa [hcomp hx] at h
  have hdist {a b : ℂ} (ha : a ∈ U) (hb : b ∈ U) :
      riemannDistance U a b = diskDistance (φ a) (φ b) :=
    riemannDistance_chart (hr ha) (by rwa [hcomp ha]) (by rwa [hcomp ha])
  have hmap := hpair.2.2.2.1
  have hbelow : BddBelow (range d) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨j, rfl⟩
    change 0 ≤ riemannDistance U (z j) (z (j + 1))
    rw [hdist (hz j) (hz (j + 1))]
    change 0 ≤ Real.log ((1 + ‖DiskPhi (φ (z j)) (φ (z (j + 1)))‖) /
      (1 - ‖DiskPhi (φ (z j)) (φ (z (j + 1)))‖))
    apply Real.log_nonneg
    have hh := diskPhi_norm_mem (hmap (hz j)) (hmap (hz (j + 1)))
    exact (le_div_iff₀ (sub_pos.mpr hh.2)).mpr (by linarith [hh.1])
  have hlim := tendsto_atTop_ciInf hanti hbelow
  intro hcluster
  obtain ⟨s, hsmono, hsz⟩ := hcluster.tendsto_subseq
  have hsz' : Tendsto (fun j => z (s j)) atTop (𝓝 p) := hsz
  have ht {a : ℂ} (ha : a ∈ U) {w : ℕ → ℂ}
      (hw : Tendsto w atTop (𝓝 a)) : Tendsto (fun j => F (w j)) atTop (𝓝 (F a)) :=
    (hF.2 a ha).continuousAt.tendsto.comp hw
  have hφ {a : ℂ} (ha : a ∈ U) {w : ℕ → ℂ}
      (hw : Tendsto w atTop (𝓝 a)) : Tendsto (fun j => φ (w j)) atTop (𝓝 (φ a)) :=
    (hpair.2.1.2 a ha).continuousAt.tendsto.comp hw
  have h₀ : Tendsto (fun j => d (s j)) atTop (𝓝 (riemannDistance U p (F p))) := by
    have h := tendsto_diskDistance (hmap hpu) (hmap (hm hpu))
      (hφ hpu hsz') (hφ (hm hpu) (ht hpu hsz'))
    rw [hdist hpu (hm hpu)]
    convert h using 1
    ext j
    exact (hdist (hz (s j)) (hz (s j + 1))).trans (by rw [step])
  have h₁ : Tendsto (fun j => d (s j + 1)) atTop
      (𝓝 (riemannDistance U (F p) (F (F p)))) := by
    have hw := ht hpu hsz'
    have h := tendsto_diskDistance (hmap (hm hpu)) (hmap (hm (hm hpu)))
      (hφ (hm hpu) hw) (hφ (hm (hm hpu)) (ht (hm hpu) hw))
    rw [hdist (hm hpu) (hm (hm hpu))]
    convert h using 1
    ext j
    exact (hdist (hz (s j + 1)) (hz (s j + 1 + 1))).trans (by rw [step (s j + 1), step (s j)])
  -- Both the selected steps and the steps immediately following them have the same limit.
  have hEq : riemannDistance U (F p) (F (F p)) = riemannDistance U p (F p) :=
    (tendsto_nhds_unique h₁ (hlim.comp ((tendsto_add_atTop_nat 1).comp hsmono.tendsto_atTop))).trans
      (tendsto_nhds_unique (hlim.comp hsmono.tendsto_atTop) h₀)
  have hAut : IsBiholomorphism U U F := by
    have h := (schwarzPick_riemann_distance_eq (f := F) (hr hpu) (hr (hm hpu))
      (by rwa [hcomp hpu]) (by rwa [hcomp hpu, hcomp (hm hpu)])
      (by simpa only [hcomp hpu] using hm hpu) (fun he => hfix ⟨p, hpu, he⟩)).mp hEq
    rwa [hcomp hpu, hcomp (hm hpu)] at h
  exact automorphism_orbit_no_interior_accumulation hU hs hp hAut hfix x hx p hpu hcluster

private theorem orbit_step_bound {U : Set ℂ} {F : ℂ → ℂ}
    (hU : IsOpen U) (hs : IsSimplyConnected U) (hp : U ≠ univ)
    (hF : HolomorphicOn U F) (hm : MapsTo F U U) {x : ℂ} (hx : x ∈ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      dist (F^[j + 1] x) (F^[j] x) ≤ C * infDist (F^[j] x) (frontier U) := by
  let z := fun j : ℕ => F^[j] x
  have hz (j : ℕ) : z j ∈ U := hm.iterate j hx
  have hcomp {y : ℂ} (hy : y ∈ U) : connectedComponentIn U y = U :=
    hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hy
  have hr {y : ℂ} (hy : y ∈ U) : IsRiemannComponent U y :=
    isRiemannComponent_of_domain hU hs hp hy
  let d := fun j => riemannDistance U (z j) (z (j + 1))
  have hanti : Antitone d := antitone_orbit_distance hU hs hp hF hm hx
  -- The recentered disk coordinates of the next orbit points lie in a fixed smaller disk.
  let w := fun j => (normalizedRiemannPair U (z j)).2 (z (j + 1))
  have hpair (j : ℕ) : BiholomorphicPair unitDisk U (normalizedRiemannPair U (z j)).1
      (normalizedRiemannPair U (z j)).2 := by
    have h := (normalized_riemann_pair (hr (hz j))).2.1
    rwa [hcomp (hz j)] at h
  have hw (j : ℕ) : w j ∈ unitDisk := (hpair j).2.2.2.1 (hz (j + 1))
  have hd (j : ℕ) : d j = Real.log ((1 + ‖w j‖) / (1 - ‖w j‖)) := by
    change diskDistance 0 (w j) = _
    simp [diskDistance, Specs.YeChenExp.DiskAut.diskDistance, DiskPhi]
  have hnorm (j : ℕ) : ‖w j‖ ≤ ‖w 0‖ := by
    apply distance_scale_strict.le_iff_le ⟨norm_nonneg _, mem_ball_zero_iff.mp (hw j)⟩
      ⟨norm_nonneg _, mem_ball_zero_iff.mp (hw 0)⟩ |>.mp
    simpa only [← hd] using hanti (Nat.zero_le j)
  let q := ‖w 0‖
  have hq : q < 1 := mem_ball_zero_iff.mp (hw 0)
  obtain ⟨_, K, _, hK, hKoebe⟩ := koebe_twoPoint q (norm_nonneg _) hq
  refine ⟨4 * K, by positivity, fun j => ?_⟩
  let ψ := (normalizedRiemannPair U (z j)).1
  have hψ : UnivalentOn unitDisk ψ := ⟨(hpair j).1, (hpair j).2.2.2.2.1.injOn⟩
  have hψ0 : ψ 0 = z j := (normalized_riemann_pair (hr (hz j))).2.2.1
  have hψw : ψ (w j) = z (j + 1) := (hpair j).2.2.2.2.2 (hz (j + 1))
  have h0 : (0 : ℂ) ∈ closedBall 0 (q * 1) := mem_closedBall_self (by dsimp [q]; positivity)
  have hw' : w j ∈ closedBall 0 (q * 1) := by simpa [mem_closedBall, dist_zero_right] using hnorm j
  by_cases he : (0 : ℂ) = w j
  · have he' : z (j + 1) = z j := hψw.symm.trans ((congrArg ψ he).symm.trans hψ0)
    change dist (z (j + 1)) (z j) ≤ _
    rw [he', dist_self]
    exact mul_nonneg (by positivity) infDist_nonneg
  have hquot := ((hKoebe ψ 0 1 (by norm_num) hψ 0 h0 (w j) hw').2 he).2
  have hbound := (conformalRadius_boundary_bounds hU hs hp (hz j)).2
  have hdiv : 0 < ‖w j‖ := norm_pos_iff.mpr (Ne.symm he)
  rw [hψw, hψ0, sub_zero, norm_div, div_le_iff₀ hdiv] at hquot
  change dist (z (j + 1)) (z j) ≤ _
  rw [dist_eq_norm]
  have wh : ‖w j‖ ≤ 1 := (mem_ball_zero_iff.mp (hw j)).le
  calc
    _ ≤ K * ‖deriv ψ 0‖ * ‖w j‖ := hquot
    _ ≤ K * ‖deriv ψ 0‖ := mul_le_of_le_one_right (by positivity) wh
    _ ≤ K * (4 * infDist (z j) (frontier U)) :=
      mul_le_mul_of_nonneg_left hbound hK.le
    _ = _ := by ring

private theorem expanding_fixed_point {F : ℂ → ℂ} {p : ℂ}
    (hd : HasDerivAt F (deriv F p) p) (hp : F p = p) (hr : 1 < ‖deriv F p‖) :
    ∃ k : ℝ, 1 < k ∧ ∃ R : ℝ, 0 < R ∧
      ∀ y ∈ ball p R, k * dist y p ≤ dist (F y) p := by
  obtain ⟨k, hk, hk'⟩ := exists_between hr
  have h := hd.tendsto_slope.norm.eventually (lt_mem_nhds hk')
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨R, hR, hall⟩ := eventually_nhds_iff_ball.mp h
  refine ⟨k, hk, R, hR, ?_⟩
  intro y hy
  by_cases he : y = p
  · simp [he, hp]
  have hle := (hall y hy (by simpa using he)).le
  rw [slope_def_field, hp, norm_div, le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr he))] at hle
  simpa [dist_eq_norm] using hle

private theorem no_finite_cluster_of_expansion {F : ℂ → ℂ} {x : ℂ}
    (hF : Continuous F)
    (hnever : ∀ j : ℕ, F (F^[j] x) ≠ F^[j] x)
    (hfixed : ∀ p, MapClusterPt p atTop (fun j : ℕ => F^[j] x) → F p = p)
    (hexpand : ∀ p, F p = p → ∃ k : ℝ, 1 < k ∧ ∃ R : ℝ, 0 < R ∧
      ∀ y ∈ ball p R, k * dist y p ≤ dist (F y) p) :
    ∀ p, ¬ MapClusterPt p atTop (fun j : ℕ => F^[j] x) := by
  intro p hp
  let z := fun j : ℕ => F^[j] x
  have step (j : ℕ) : z (j + 1) = F (z j) := iterate_step x j
  have hFp := hfixed p hp
  obtain ⟨k, hk, R, hR, he⟩ := hexpand p hFp
  let S := R / 2
  have hS : 0 < S := by dsimp [S]; positivity
  obtain ⟨δ, hδ, hδmaps⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := p)) S hS
  let r := min δ S
  have hr : 0 < r := lt_min hδ hS
  have hrR : r < R := (min_le_right δ S).trans_lt (by dsimp [S]; linarith)
  have hnonzero (j : ℕ) : 0 < dist (z j) p := by
    apply dist_pos.mpr
    intro hj
    exact hnever j (by change F (z j) = z j; rw [hj, hFp])
  have hexit (j : ℕ) : ∃ m : ℕ, r ≤ dist (z (j + m)) p := by
    by_contra! hn
    have hpow (m : ℕ) : k ^ m * dist (z j) p ≤ dist (z (j + m)) p := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', mul_assoc, Nat.add_succ, step]
        exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans
          (he _ ((hn m).trans hrR))
    have ht := (tendsto_pow_atTop_atTop_of_one_lt hk).atTop_mul_const (hnonzero j)
    obtain ⟨m, hm⟩ := (ht.eventually_ge_atTop r).exists
    exact (not_le_of_gt (hn m)) (hm.trans (hpow m))
  -- Every sufficiently late visit to the inner disk gives a first exit in this annulus.
  let A := closedBall p S \ ball p r
  have hA : IsCompact A := (isCompact_closedBall p S).diff isOpen_ball
  have hfreq : ∃ᶠ j in atTop, z j ∈ A := by
    rw [frequently_atTop]
    intro N
    obtain ⟨j, hjN, hj⟩ := frequently_atTop.mp (hp.frequently (ball_mem_nhds p hr)) N
    let m := Nat.find (hexit j)
    have hm := Nat.find_spec (hexit j)
    have hmpos : m ≠ 0 := by
      intro hm0
      change r ≤ dist (z (j + m)) p at hm
      rw [hm0, Nat.add_zero] at hm
      exact (not_le_of_gt hj) hm
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hmpos
    have hprev : dist (z (j + a)) p < r := by
      apply not_le.mp
      apply Nat.find_min (hexit j)
      rw [← show m = Nat.find (hexit j) from rfl, ha]
      exact Nat.lt_succ_self _
    refine ⟨j + m, by omega, ?_, not_lt.mpr hm⟩
    change dist (z (j + m)) p ≤ S
    rw [ha, Nat.add_succ, step, ← hFp]
    exact (hδmaps ((hprev.trans_le (min_le_left δ S)))).le
  obtain ⟨q, hq, s, hs, hlim⟩ := hA.isSeqCompact.subseq_of_frequently_in hfreq
  have hqfix := hfixed q (hlim.mapClusterPt.of_comp hs.tendsto_atTop)
  have hqR : q ∈ ball p R := (mem_closedBall.mp hq.1).trans_lt (by dsimp [S]; linarith)
  have hqpos : 0 < dist q p := hr.trans_le (not_lt.mp hq.2)
  have := he q hqR
  rw [hqfix] at this
  nlinarith

private theorem norm_tendsto_atTop_of_no_cluster {z : ℕ → ℂ}
    (h : ∀ p, ¬ MapClusterPt p atTop z) :
    Tendsto (fun n => ‖z n‖) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro R
  by_contra! hn
  have hf : ∃ᶠ n in atTop, z n ∈ closedBall (0 : ℂ) R :=
    hn.mono fun n hn => mem_closedBall.2 (by simpa using hn.le)
  obtain ⟨p, _, s, hs, hp⟩ := (isCompact_closedBall (0 : ℂ) R).isSeqCompact.subseq_of_frequently_in hf
  exact h p (hp.mapClusterPt.of_comp hs.tendsto_atTop)

private theorem norm_tendsto_atTop_of_iterate {g : ℂ → ℂ} {k : ℕ} {x : ℂ}
    (hg : Continuous g) (hk : 0 < k)
    (h : Tendsto (fun j : ℕ => ‖(g^[k])^[j] x‖) atTop atTop) :
    Tendsto (fun j : ℕ => ‖g^[j] x‖) atTop atTop := by
  have hmul : Tendsto (fun j : ℕ => ‖g^[k * j] x‖) atTop atTop := by
    simpa only [iterate_mul] using h
  rw [Filter.tendsto_atTop]
  intro R
  -- A bounded intermediate iterate would give a bounded point at the next multiple of k.
  let K := ⋃ i : Fin (k + 1), g^[i.val] '' closedBall (0 : ℂ) R
  have hK : IsCompact K := isCompact_iUnion fun i =>
    (isCompact_closedBall _ _).image (hg.iterate i.val)
  obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hmul.eventually_gt_atTop B)
  refine eventually_atTop.mpr ⟨k * N, fun j hj => ?_⟩
  by_contra! hjR
  let m := j / k + 1
  have hjm : j ≤ k * m := by
    dsimp [m]
    rw [Nat.mul_succ]
    have hmod := Nat.mod_lt j hk
    have hdecomp := Nat.mod_add_div j k
    omega
  have hmN : N ≤ m := by
    have : N ≤ j / k := (Nat.le_div_iff_mul_le hk).2 (by simpa [mul_comm] using hj)
    dsimp [m]
    omega
  have hd : k * m - j ≤ k := by
    dsimp [m]
    rw [Nat.mul_succ]
    have := Nat.mod_add_div j k
    omega
  have he : g^[k * m] x ∈ K := by
    refine mem_iUnion.mpr ⟨⟨k * m - j, by omega⟩, g^[j] x, ?_, ?_⟩
    · exact mem_closedBall.2 (by simpa using hjR.le)
    · change g^[k * m - j] (g^[j] x) = g^[k * m] x
      rw [← iterate_add_apply, Nat.sub_add_cancel hjm]
  exact (not_le_of_gt (hN m hmN)) (by simpa [mem_closedBall, dist_zero_right] using hB he)

theorem no_periodic_fatou_component :
    Specs.YeChenExp.PeriodicFatou.no_periodic_fatou_component_type := by
  intro c hc hrep x hx n hn hm
  let U := fatouComponent c x
  let F := (f c)^[n]
  have hxu : x ∈ U := mem_connectedComponentIn hx
  have hsub : U ⊆ Fatou c := connectedComponentIn_subset _ _
  obtain ⟨hdom, hproper, hsc⟩ := fatouComponent_proper_simplyConnected c hc x hx
  have hU : IsOpen U := hdom.2.1
  have hs : IsSimplyConnected U := hsc
  have hd (y : ℂ) := hasDerivAt_iterate c n y
  have hF : HolomorphicOn U F := ⟨hU, fun y _ => (hd y).differentiableAt⟩
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun y =>
    (hd y).continuousAt
  have hfix : ¬ ∃ y ∈ U, F y = y := by
    rintro ⟨y, hy, he⟩
    exact repelling_mem_julia c hc n y (hrep n y ⟨hn, he⟩) (hsub hy)
  have hesc : U ⊆ {y : ℂ | Tendsto (fun j : ℕ => ‖(f c)^[j] y‖) atTop atTop} := by
    intro y hy
    let z := fun j : ℕ => F^[j] y
    have hz (j : ℕ) : z j ∈ U := (show MapsTo F U U from hm).iterate j hy
    have hnever (j : ℕ) : F (z j) ≠ z j := fun he => hfix ⟨z j, hz j, he⟩
    obtain ⟨C, hC, hstep⟩ := orbit_step_bound hU hs hproper hF hm hy
    have hfixed (p : ℂ) (hp : MapClusterPt p atTop z) : F p = p := by
      have hpout : p ∉ U := fun hpu => no_interior_cluster hU hs hproper hF hm hfix hy hpu hp
      obtain ⟨s, _, hlim⟩ := hp.tendsto_subseq
      have hlim' : Tendsto (fun j => z (s j)) atTop (𝓝 p) := hlim
      have hpfr : p ∈ frontier U := by
        rw [frontier, hU.interior_eq]
        exact ⟨isClosed_closure.mem_of_tendsto hlim'
          (Eventually.of_forall fun j => subset_closure (hz (s j))), hpout⟩
      have hle (j : ℕ) : dist (F (z (s j))) (z (s j)) ≤ C * dist (z (s j)) p :=
        (by rw [← iterate_step (F := F) y (s j)]; exact hstep (s j) :
          dist (F (z (s j))) (z (s j)) ≤ C * infDist (z (s j)) (frontier U)).trans
          (mul_le_mul_of_nonneg_left (infDist_le_dist_of_mem hpfr) hC)
      have hl := (hcont.continuousAt.tendsto.comp hlim').dist hlim'
      have hr := (tendsto_const_nhds (x := C)).mul (hlim'.dist (tendsto_const_nhds (x := p)))
      have hzero := le_of_tendsto_of_tendsto hl hr (Eventually.of_forall hle)
      exact dist_le_zero.mp (by simpa using hzero)
    have hnc := no_finite_cluster_of_expansion hcont hnever hfixed fun p hp => by
      have hrep' : 1 < ‖deriv F p‖ := (hrep n p ⟨hn, hp⟩).2
      exact expanding_fixed_point ((hd p).deriv ▸ hd p) hp hrep'
    exact norm_tendsto_atTop_of_iterate
      (continuous_iff_continuousAt.mpr fun p => (hasDerivAt_f c p).continuousAt) hn
      (norm_tendsto_atTop_of_no_cluster hnc)
  have hpos : 0 < planeArea U := hU.measure_pos _ ⟨x, hxu⟩
  have hzero := null_escape c hc
  exact (not_le_of_gt hpos) ((MeasureTheory.measure_mono hesc).trans_eq hzero)

end YeChenExp
