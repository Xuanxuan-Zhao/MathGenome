import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiPrefix
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPatches
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiSourceCompact
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville

open Set Filter Metric
open scoped BigOperators Topology

noncomputable section

namespace YeChenII

open HiPrefixSpec HiPatchesSpec
open D12Complex (SphereCoordinate sphereCoordinate)
open HiSourceCompactSpec (SourceKernelData)
open private kernel_domain analytic_limit eventually_chart_data physical_prefix_holomorphic
  chart_inv_holomorphic open_cover_reachable from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPatches
open private sphericalDist_triangle dist_zero_infty dist_zero_finite
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open D12Complex.Mobius

local notation "distS" => DiskSpec.sphericalDist

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}

private theorem reference_scale_tendsto
    (ht : HiTargetDefsSpec.HasTransferTarget h.levels h.targetCoord h.targetPhase h.q h.r h.α₀) :
    Tendsto h.r (freeFilter u) (𝓝 0) := by
  obtain ⟨a, b, ht⟩ := ht
  let : (freeFilter u).NeBot := u.val.neBot
  have ha : 0 < a := by
    obtain ⟨n, hn⟩ := ht.exists
    exact hn.2.2.2.2.2.1
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := h.levels.uniform_decay (a * ε) (mul_pos ha hε)
  filter_upwards [ht, h.levels.base_tendsto.eventually_ge_atTop k] with n hn hkn
  have hq := hn.2.1
  have hr := hn.2.2.2.1
  have hlow := hn.2.2.2.2.2.2.2.1
  have hd := hk n (h.levels.history n).base hkn h.q hq
  change |coveringRadius ((h.levels.history n).level 0) h.q| < a * ε at hd
  rw [Real.dist_eq, sub_zero, abs_of_pos hr]
  exact (lt_of_mul_lt_mul_left (hlow.trans_lt ((le_abs_self _).trans_lt hd)) ha.le)

private theorem terminal_scale_small
    (hh : HasRescaledPatchConvergence h)
    (ht : HiTargetDefsSpec.HasTransferTarget h.levels h.targetCoord h.targetPhase h.q h.r h.α₀)
    (hl : match h.terminal with
      | .positiveScale => True
      | .smallerScale _ _ _ s _ => LimitSpec.ScaleIsLittleO (freeFilter u) s h.r) :
    ∀ᶠ n in freeFilter u,
      ∃ c : SphereCoordinate, ∃ p : UnitPhase, ∃ x : S, ∃ r : ℝ,
        0 < r ∧ r ≤ 1 ∧ h.terminalChart n = A c p x r := by
  have href := reference_scale_tendsto ht
  cases he : h.terminal with
  | positiveScale =>
      filter_upwards [hh.2.1, href.eventually_lt_const zero_lt_one] with n hn hr
      refine ⟨h.targetCoord, h.targetPhase, h.q, h.r n, ?_, hr.le, ?_⟩
      · simpa [he] using hn.2
      · simp [HiRescaledSpec.RescaledHistory.terminalChart,
          HiRescaledSpec.RescaledHistory.referenceChart, he]
  | smallerScale c p x s k =>
      simp only [he] at hl
      have hs := hl.2.trans_tendsto href
      filter_upwards [hh.2.1, hs.eventually_lt_const zero_lt_one] with n hn hr
      refine ⟨c, p, x n, s n, ?_, hr.le, ?_⟩
      · simpa [he] using hn.2
      · simp [HiRescaledSpec.RescaledHistory.terminalChart, he]

private theorem eventually_prefix_small_diameter (hh : HasRescaledPatchConvergence h)
    (hs : ∀ᶠ n in freeFilter u, (h.levels.history n).source ∈ (sphereCoordinate h.sourceCoord).source)
    (j : RescaledLagSequence h) {K : Set ℂ} (hK : IsCompact K) (hKB : K ⊆ h.kernel)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in freeFilter u, ∀ x ∈ K, ∀ y ∈ K,
      distS (h.physicalPrefix (j.val n) n x) (h.physicalPrefix (j.val n) n y) < ε := by
  classical
  let c : ℕ → SphereCoordinate := fun n =>
    if (h.levels.history n).source ∈ (sphereCoordinate h.sourceCoord).source then h.sourceCoord
    else if (h.levels.history n).source = sphereInfty then .reciprocal else .finite
  have hce : ∀ᶠ n in freeFilter u, c n = h.sourceCoord :=
    hs.mono fun n hn => ite_eq_left hn
  have hc (n : ℕ) : (h.levels.history n).source ∈ (sphereCoordinate (c n)).source := by
    dsimp [c]
    split_ifs with h₁ h₂
    · exact h₁
    · rw [h₂]
      exact OnePoint.infty_ne_coe 0
    · exact h₂
  have hdata : SourceKernelData h.levels c (fun _ => h.sourcePhase) h.complementLimit := by
    refine ⟨hc, hh.1.1, ?_⟩
    intro δ hδ
    filter_upwards [hh.1.2.2 δ hδ, hce] with n hn hcn
    simpa only [hcn, HiSourceCompactSpec.sourceRadius, HiSourceCompactSpec.sourceLevel,
      HiRescaledSpec.RescaledHistory.sourceScale, HiLevelSequenceSpec.LevelHistory.radius,
      HiLevelSequenceSpec.LevelHistory.mark, Nat.sub_self, RatdefsSpec.ratIterate,
      Function.iterate_zero, id_eq] using hn
  obtain ⟨_, C, _, hC, he⟩ :=
    (levelHistorySourceCompact h.levels c (fun _ => h.sourcePhase) h.complementLimit hdata).2
      K hK hKB
  filter_upwards [he, levelHistoryRadiiVanish h.levels _ (div_pos hε (by positivity : 0 < 2*C)),
    j.property, hce] with n hn hr hj hcn
  let i : Fin ((h.levels.history n).length + 1) := ⟨j.val n, Nat.lt_succ_of_le hj⟩
  intro x hx y hy
  have hd (w : ℂ) (hw : w ∈ K) :
      distS ((h.levels.history n).mark i) (h.physicalPrefix (j.val n) n w) <
        C * (h.levels.history n).radius i := by
    have hmem := hn.2 i (mem_image_of_mem _ hw)
    change sphericalDist _ _ < _ at hmem
    simpa only [HiSourceCompactSpec.sourceChart, HiSourceCompactSpec.sourceRadius,
      HiSourceCompactSpec.sourceLevel, hcn, HiRescaledSpec.RescaledHistory.physicalPrefix,
      HiRescaledSpec.RescaledHistory.sourceChart, HiRescaledSpec.RescaledHistory.sourceScale,
      HiLevelSequenceSpec.LevelHistory.radius, HiLevelSequenceSpec.LevelHistory.mark, Nat.sub_self,
      RatdefsSpec.ratIterate, Function.iterate_zero, id_eq, Function.comp_apply, i] using hmem
  have ht := sphericalDist_triangle (h.physicalPrefix (j.val n) n x)
    ((h.levels.history n).mark i) (h.physicalPrefix (j.val n) n y)
  have hsym : distS (h.physicalPrefix (j.val n) n x) ((h.levels.history n).mark i) =
      distS ((h.levels.history n).mark i) (h.physicalPrefix (j.val n) n x) := by
    simp only [DiskSpec.sphericalDist, D12Complex.Chordal.chordal_comm]
  rw [hsym] at ht
  have hrad := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp (hr i)
  linarith [hd x hx, hd y hy]

private theorem chart_inverse_right {Q : ℂ → S} {w : S} (hw : w ∈ range Q) :
    Q (LimitSpec.chartInverse univ Q w) = w := by
  obtain ⟨z, rfl⟩ := hw
  exact Function.invFunOn_apply_eq (mem_univ z)

private theorem eventually_prefix_finite
    (hh : HasRescaledPatchConvergence h)
    (hs : ∀ᶠ n in freeFilter u, (h.levels.history n).source ∈ (sphereCoordinate h.sourceCoord).source)
    (ht : ∀ᶠ n in freeFilter u, ∃ c : SphereCoordinate, ∃ p : UnitPhase, ∃ x : S, ∃ r : ℝ,
      0 < r ∧ r ≤ 1 ∧ h.terminalChart n = A c p x r)
    (j : RescaledLagSequence h) {b : ℂ} (hb : b ∈ h.kernel)
    (hfin : ∀ᶠ n in freeFilter u, b ∈ h.prefixDomain (j.val n) n)
    {M : ℝ} (hval : ∀ᶠ n in freeFilter u, ‖h.prefix (j.val n) n b‖ ≤ M) :
    LimitSpec.EventuallyContainsCompacts (freeFilter u)
      (fun n => h.prefixDomain (j.val n) n) h.kernel := by
  intro K hK hKB
  let ε := Real.pi / 2 - Real.arctan M
  have hε : 0 < ε := sub_pos.mpr (Real.arctan_lt_pi_div_two M)
  filter_upwards [ht, hfin, hval, eventually_prefix_small_diameter hh hs j
    (hK.insert b) (insert_subset hb hKB) hε] with n ⟨c, p, x, r, hr, hr₁, he⟩ hbn hMn hd
  let E := DiskSpec.rotationAt c p x
  have hQ : ∀ z, h.terminalChart n z = E (sphereFinite ((r : ℂ) * z)) := fun z =>
    congrFun he z
  have hbij := (rotationAt_isometry c p x).1
  have hiso (a b : S) : distS (E a) (E b) = distS a b :=
    (rotationAt_isometry c p x).2 a b
  have hcenter : distS (E (sphereFinite 0)) (h.physicalPrefix (j.val n) n b) ≤
      Real.arctan M := by
    have hright := chart_inverse_right hbn
    change h.terminalChart n (h.prefix (j.val n) n b) = _ at hright
    rw [← hright, hQ, hiso, dist_zero_finite, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    exact Real.arctan_le_arctan_iff.mpr ((mul_le_of_le_one_left (norm_nonneg _) hr₁).trans hMn)
  intro z hz
  have hclose := hd b (mem_insert _ _) z (mem_insert_of_mem _ hz)
  have hlt : distS (E (sphereFinite 0)) (h.physicalPrefix (j.val n) n z) <
      Real.pi / 2 := by
    have htri := sphericalDist_triangle (E (sphereFinite 0))
      (h.physicalPrefix (j.val n) n b) (h.physicalPrefix (j.val n) n z)
    dsimp [ε] at hclose
    linarith
  obtain ⟨w, hw⟩ := hbij.surjective (h.physicalPrefix (j.val n) n z)
  cases w using OnePoint.rec with
  | infty =>
      rw [← hw] at hlt
      change distS (E (sphereFinite 0)) (E sphereInfty) < _ at hlt
      rw [hiso, dist_zero_infty] at hlt
      exact (lt_irrefl _ hlt).elim
  | coe w =>
      refine ⟨w / (r : ℂ), ?_⟩
      rw [hQ, mul_div_cancel₀ w (Complex.ofReal_ne_zero.mpr hr.ne')]
      exact hw

private theorem eventually_prefix_holomorphic (hh : HasRescaledPatchConvergence h)
    (j : RescaledLagSequence h) :
    ∀ᶠ n in freeFilter u, HolomorphicOn (h.prefixDomain (j.val n) n) (h.prefix (j.val n) n) := by
  filter_upwards [eventually_chart_data hh] with n ⟨hs, M, hM, he⟩
  exact chart_inv_holomorphic (physical_prefix_holomorphic n (j.val n) hs)
    (mobiusMap_holomorphic _ (regular_inverseCoefficients _ hM))
    (mobiusMap_bijective _ (regular_inverseCoefficients _ hM)).injective
    (fun z => by rw [he]; exact (mobiusMap_inverse M hM).1 (sphereFinite z))


private theorem regular_points_in_open_patch (hh : HasRescaledPatchConvergence h)
    (hn : ∃ z ∈ h.kernel, ∃ w ∈ h.kernel, h.F z ≠ h.F w)
    {V : Set ℂ} (ho : IsOpen V) (hne : V.Nonempty) (hV : V ⊆ h.kernel) :
    (V ∩ regularSource h).Nonempty := by
  by_contra hempty
  obtain ⟨b, hb⟩ := hne
  have he : deriv h.F =ᶠ[𝓝 b] (fun _ => 0) := by
    filter_upwards [ho.mem_nhds hb] with z hz
    by_contra hd
    exact hempty ⟨z, hz, hV hz, hd⟩
  have hz := (analytic_limit hh).deriv.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const (kernel_domain hh).2.2 (hV hb) he
  obtain ⟨z, hzB, w, hwB, hzw⟩ := hn
  apply hzw
  refine (kernel_domain hh).2.1.eqOn_of_deriv_eq (kernel_domain hh).2.2
    (fun v hv => ((analytic_limit hh) v hv).differentiableAt.differentiableWithinAt)
    (differentiableOn_const (h.F w)) (fun v hv => ?_) hwB rfl hzB
  simpa using hz hv

private theorem regular_disk_bound (hh : HasRescaledPatchConvergence h)
    (j : RescaledLagSequence h)
    (hfin : LimitSpec.EventuallyContainsCompacts (freeFilter u)
      (fun n => h.prefixDomain (j.val n) n) h.kernel)
    {D : ℂ × ℝ} (hD : IsRescaledRegularDisk h D) {w : ℂ} (hw : w ∈ diskInterior D)
    {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ᶠ n in freeFilter u,
      ‖h.prefix (j.val n) n w‖ ≤ M ∧ ‖deriv (h.prefix (j.val n) n) w‖ ≤ M) :
    ∃ L ≥ 0, ∀ᶠ n in freeFilter u, ∀ z ∈ diskInterior D,
      ‖h.prefix (j.val n) n z‖ ≤ L ∧ ‖deriv (h.prefix (j.val n) n) z‖ ≤ L := by
  obtain ⟨hr, R, hR, hreg, he⟩ := hD
  have hRp : 0 < R := hr.trans hR
  let ρ := D.2 / R
  have hρ : 0 ≤ ρ := div_nonneg hr.le hRp.le
  have hρ₁ : ρ < 1 := (div_lt_iff₀ hRp).mpr (by simpa using hR)
  obtain ⟨C, hC, hkoebe⟩ := koebeTwoPoint ρ hρ hρ₁
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hsub : closedBall D.1 R ⊆ h.kernel := fun z hz => (hreg hz).1
  have hsmall (z : ℂ) (hz : z ∈ diskInterior D) : z ∈ closedBall D.1 (ρ * R) := by
    rw [show ρ * R = D.2 from div_mul_cancel₀ _ hRp.ne']
    exact ball_subset_closedBall hz
  refine ⟨M + C * M * (2 * D.2) + C * M, by positivity, ?_⟩
  filter_upwards [he, hb, j.property, hfin _ (isCompact_closedBall _ _) hsub,
    eventually_prefix_holomorphic hh j] with n hn hbn hj hfinite hhol
  let F := h.prefix (j.val n) n
  have hU : UnivalentOn (disk D.1 R) F := by
    refine ⟨⟨isOpen_ball, fun z hz => hhol.2 z (hfinite (ball_subset_closedBall hz))⟩, ?_⟩
    intro z hz v hv hzv
    have heq := congrArg (h.terminalChart n) hzv
    have h₁ := chart_inverse_right (hfinite (ball_subset_closedBall hz))
    have h₂ := chart_inverse_right (hfinite (ball_subset_closedBall hv))
    change h.terminalChart n (F z) = h.physicalPrefix (j.val n) n z at h₁
    change h.terminalChart n (F v) = h.physicalPrefix (j.val n) n v at h₂
    obtain ⟨_, _, _, _, _, _, hp⟩ := hn
    exact (hp _ hj).1.2 hz hv (h₁.symm.trans (heq.trans h₂))
  intro z hz
  obtain ⟨_, hder, _, hdiff⟩ := hkoebe F D.1 R hRp hU z (hsmall z hz) w (hsmall w hw)
  have hzw : ‖z - w‖ ≤ 2 * D.2 := by
    have hz' : dist z D.1 < D.2 := hz
    have hw' : dist w D.1 < D.2 := hw
    rw [← dist_eq_norm]
    linarith [dist_triangle_right z w D.1]
  have hCM : C * ‖deriv F w‖ ≤ C * M := mul_le_mul_of_nonneg_left hbn.2 hC₀
  have hCM₀ : 0 ≤ C * M := mul_nonneg hC₀ hM
  have hdelta : ‖F z - F w‖ ≤ C * M * (2 * D.2) :=
    hdiff.trans (mul_le_mul hCM hzw (norm_nonneg _) hCM₀)
  have hnorm := norm_add_le (F z - F w) (F w)
  rw [sub_add_cancel] at hnorm
  exact ⟨by linarith [hbn.1], by linarith [hder.trans hCM, mul_nonneg hCM₀ (by positivity : 0 ≤ 2 * D.2)]⟩

private theorem regular_local_bounds (hh : HasRescaledPatchConvergence h)
    (hn : ∃ z ∈ h.kernel, ∃ w ∈ h.kernel, h.F z ≠ h.F w)
    (j : RescaledLagSequence h)
    (hfin : LimitSpec.EventuallyContainsCompacts (freeFilter u)
      (fun n => h.prefixDomain (j.val n) n) h.kernel)
    {b : ℂ} (hb : b ∈ regularSource h) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᶠ n in freeFilter u,
      ‖h.prefix (j.val n) n b‖ ≤ M ∧ ‖deriv (h.prefix (j.val n) n) b‖ ≤ M) :
    ∀ z ∈ regularSource h, ∃ r > 0, ∃ L ≥ 0, ∀ᶠ n in freeFilter u,
      ∀ w ∈ ball z r, ‖h.prefix (j.val n) n w‖ ≤ L := by
  let I := {D : ℂ × ℝ // IsRescaledRegularDisk h D}
  let V (i : I) := diskInterior i.val
  let Good (i : I) := ∃ L ≥ 0, ∀ᶠ n in freeFilter u, ∀ z ∈ V i,
    ‖h.prefix (j.val n) n z‖ ≤ L ∧ ‖deriv (h.prefix (j.val n) n) z‖ ≤ L
  have hV (i : I) : V i ⊆ regularSource h := by
    obtain ⟨_, R, hR, hclosed, _⟩ := i.2
    exact (ball_subset_closedBall.trans (closedBall_subset_closedBall hR.le)).trans hclosed
  have hcover : regularSource h ⊆ ⋃ i, V i := by
    intro z hz
    obtain ⟨δ, hδ, hd⟩ := rescaledRegularDisk hh z hz
    have hp : 0 < δ / 2 := by positivity
    exact mem_iUnion.mpr ⟨⟨(z, δ / 2), hd _ hp (by linarith)⟩, mem_ball_self hp⟩
  have hstep (i k : I) (hi : Good i) (hik : (V i ∩ V k).Nonempty) : Good k := by
    obtain ⟨L, hL, hLi⟩ := hi
    obtain ⟨w, hw, hw'⟩ := hik
    exact regular_disk_bound hh j hfin k.2 hw' hL (hLi.mono fun n hn => hn w hw)
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hb)
  have hgood : Good i := regular_disk_bound hh j hfin i.2 hi hM hbound
  intro z hz
  have hreach := open_cover_reachable (IsPathConnected.isConnected
    (rescaledRegularSource hh hn).2).2 V Good (fun _ => isOpen_ball) hV hcover hstep
    hgood ⟨b, hi⟩ hz
  obtain ⟨k, hk⟩ := mem_iUnion.mp hreach
  obtain ⟨L, hL, hbnd⟩ := k.2
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp (isOpen_ball.mem_nhds hk)
  exact ⟨r, hr, L, hL, hbnd.mono fun n hn w hw => (hn w (hsub hw)).1⟩

/-- A finite open subcover combines local eventual bounds into a compact bound. -/
private theorem compact_bound_of_local {l : Filter ℕ} {F : ℕ → ℂ → ℂ} {U : Set ℂ}
    (hb : ∀ z ∈ U, ∃ r > 0, ∃ L ≥ 0, ∀ᶠ n in l, ∀ w ∈ ball z r, ‖F n w‖ ≤ L)
    {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ L ≥ 0, ∀ᶠ n in l, ∀ z ∈ K, ‖F n z‖ ≤ L := by
  classical
  choose r hr L hL hbound using fun z : K => hb z (hKU z.2)
  let V := fun z : K => ball z.val (r z)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hr ⟨z, hz⟩)⟩)
  refine ⟨∑ z ∈ s, L z, Finset.sum_nonneg (fun i _ => hL i), ?_⟩
  filter_upwards [s.eventually_all.mpr (fun z _ => hbound z)] with n hn
  intro z hz
  obtain ⟨w, hw⟩ := mem_iUnion.mp (hs hz)
  obtain ⟨hw₁, hw₂⟩ := mem_iUnion.mp hw
  exact (hn w hw₁ z hw₂).trans (Finset.single_le_sum (fun i _ => hL i) hw₁)

private theorem kernel_local_bounds (hh : HasRescaledPatchConvergence h)
    (hn : ∃ z ∈ h.kernel, ∃ w ∈ h.kernel, h.F z ≠ h.F w)
    (j : RescaledLagSequence h)
    (hfin : LimitSpec.EventuallyContainsCompacts (freeFilter u)
      (fun n => h.prefixDomain (j.val n) n) h.kernel)
    (hb : ∀ z ∈ regularSource h, ∃ r > 0, ∃ L ≥ 0, ∀ᶠ n in freeFilter u,
      ∀ w ∈ ball z r, ‖h.prefix (j.val n) n w‖ ≤ L) :
    ∀ z ∈ h.kernel, ∃ r > 0, ∃ L ≥ 0, ∀ᶠ n in freeFilter u,
      ∀ w ∈ ball z r, ‖h.prefix (j.val n) n w‖ ≤ L := by
  intro z hz
  by_cases hd : deriv h.F z ≠ 0
  · exact hb z ⟨hz, hd⟩
  have han := (analytic_limit hh).deriv
  have hB := kernel_domain hh
  have hne : ∀ᶠ w in 𝓝[≠] z, deriv h.F w ≠ 0 := by
    apply not_frequently.mp
    intro he
    have heq := han.eqOn_zero_of_preconnected_of_frequently_eq_zero hB.2.2 hz he
    obtain ⟨x, hx, y, hy, hxy⟩ := hn
    exact hxy (hB.2.1.eqOn_of_deriv_eq hB.2.2
      (fun w hw => ((analytic_limit hh) w hw).differentiableAt.differentiableWithinAt)
      (differentiableOn_const (h.F y))
      (fun w hw => by simpa only [deriv_const, Pi.zero_apply] using heq hw) hy rfl hx)
  rw [eventually_nhdsWithin_iff] at hne
  obtain ⟨R, hR, hnear⟩ := nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hB.2.1.mem_nhds hz) hne)
  have hK : closedBall z R ⊆ h.kernel := fun w hw => (hnear hw).1
  have hs : sphere z R ⊆ regularSource h := by
    intro w hw
    have hw' := sphere_subset_closedBall hw
    refine ⟨hK hw', (hnear hw').2 ?_⟩
    intro he
    rw [Metric.mem_sphere, he, dist_self] at hw
    linarith
  obtain ⟨L, hL, hbnd⟩ := compact_bound_of_local hb (isCompact_sphere z R) hs
  refine ⟨R, hR, L, hL, ?_⟩
  filter_upwards [hbnd, hfin _ (isCompact_closedBall _ _) hK, eventually_prefix_holomorphic hh j]
    with n hn hKn hholo
  have hdiff : DifferentiableOn ℂ (h.prefix (j.val n) n) (h.prefixDomain (j.val n) n) :=
    fun w hw => (hholo.2 w hw).differentiableWithinAt
  have hdc := hdiff.diffContOnCl_ball hKn
  intro w hw
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc
  · simpa [frontier_ball z hR.ne'] using hn
  · exact subset_closure hw

private theorem holomorphic_ultralimit {u : FreeUltrafilter} {U : Set ℂ}
    {D : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} (hU : IsOpen U)
    (hD : LimitSpec.EventuallyContainsCompacts (freeFilter u) D U)
    (hh : ∀ᶠ n in freeFilter u, HolomorphicOn (D n) (F n))
    (hb : ∀ z ∈ U, ∃ r > 0, ∃ L ≥ 0, ∀ᶠ n in freeFilter u, ∀ w ∈ ball z r, ‖F n w‖ ≤ L) :
    ∃ H : ℂ → ℂ, CompactConvergenceSpec.HolomorphicConvergence
      (M := .plane) (N := .plane) (freeFilter u) D F U H := by
  classical
  let : (freeFilter u).NeBot := u.val.neBot
  have hp (z : ℂ) (hz : z ∈ U) : ∃ a, Tendsto (fun n => F n z) (freeFilter u) (𝓝 a) := by
    obtain ⟨r, hr, M, _, hm⟩ := hb z hz
    have hm' : closedBall (0 : ℂ) M ∈ u.val.map (fun n => F n z) := by
      change ∀ᶠ n in freeFilter u, F n z ∈ closedBall (0 : ℂ) M
      exact hm.mono fun n hn => by simpa using hn z (mem_ball_self hr)
    obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℂ) M).ultrafilter_le_nhds' _ hm'
    exact ⟨a, ha⟩
  choose H hH using fun z : U => hp z z.2
  let G : ℂ → ℂ := fun z => if hz : z ∈ U then H ⟨z, hz⟩ else 0
  have hg (z : ℂ) (hz : z ∈ U) : Tendsto (fun n => F n z) (freeFilter u) (𝓝 (G z)) := by
    simpa [G, hz] using hH ⟨z, hz⟩
  have hloc : _root_.TendstoLocallyUniformlyOn F G (freeFilter u) U := by
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε hε z hz
    obtain ⟨r, hr, M, hM, hm⟩ := hb z hz
    obtain ⟨s, hs, hsu⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hz)
    let R := min r s / 3
    have hR : 0 < R := div_pos (lt_min hr hs) (by norm_num)
    have hrs : closedBall z (2 * R) ⊆ U :=
      (closedBall_subset_closedBall (show 2 * R ≤ s by dsimp [R]; linarith [min_le_right r s])).trans hsu
    have hrr : closedBall z (2 * R) ⊆ ball z r :=
      closedBall_subset_ball (show 2 * R < r by dsimp [R]; linarith [min_le_left r s])
    let C := M / R
    have hC : 0 ≤ C := div_nonneg hM hR.le
    have hLip : ∀ᶠ n in freeFilter u, ∀ w ∈ ball z R,
        dist (F n w) (F n z) ≤ C * dist w z := by
      filter_upwards [hh, hD _ (isCompact_closedBall z (2 * R)) hrs, hm] with n hn hDn hmn
      have hdiff : DifferentiableOn ℂ (F n) (D n) :=
        fun w hw => (hn.2 w hw).differentiableWithinAt
      have hder (w : ℂ) (hw : w ∈ ball z R) : ‖deriv (F n) w‖ ≤ C := by
        have hsub : closedBall w R ⊆ closedBall z (2 * R) := by
          intro v hv
          have hv' : dist v w ≤ R := hv
          have hw' : dist w z < R := hw
          exact mem_closedBall.mpr (by linarith [dist_triangle v w z])
        exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
          (hdiff.diffContOnCl_ball (hsub.trans hDn))
          (fun v hv => hmn v (hrr (hsub (sphere_subset_closedBall hv))))
      have hsub : ball z R ⊆ D n :=
        ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hDn)
      intro w hw
      simpa only [dist_eq_norm] using (convex_ball z R).norm_image_sub_le_of_norm_deriv_le
        (fun v hv => hn.2 v (hsub hv)) hder (mem_ball_self hR) hw
    let δ := min R (ε / (4 * (C + 1)))
    have hpδ : 0 < δ := lt_min hR (by positivity)
    have hδR : δ ≤ R := min_le_left _ _
    refine ⟨ball z δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hpδ), ?_⟩
    filter_upwards [hLip, Metric.tendsto_nhds.mp (hg z hz) _ (show 0 < ε / 3 by positivity)]
      with n hn hnz
    intro w hw
    have hwR := ball_subset_ball hδR hw
    have hwU : w ∈ U := hrs (ball_subset_closedBall
      (ball_subset_ball (show R ≤ 2 * R by linarith) hwR))
    have hbnd : dist (G w) (G z) ≤ C * dist w z :=
      le_of_tendsto ((hg w hwU).dist (hg z hz)) (hLip.mono fun m hm => hm w hwR)
    have hsmall : C * dist w z ≤ ε / 4 := by
      have hwδ : dist w z < δ := hw
      have hdist := hwδ.le.trans (min_le_right R (ε / (4 * (C + 1))))
      calc
        C * dist w z ≤ (C + 1) * dist w z :=
          mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ ≤ ε / 4 := by
          have he := (le_div_iff₀ (by positivity : 0 < 4 * (C + 1))).mp hdist
          linarith
    have ht₁ := dist_triangle (G w) (G z) (F n w)
    have ht₂ := dist_triangle (G z) (F n z) (F n w)
    rw [dist_comm (G z) (F n z), dist_comm (F n z) (F n w)] at ht₂
    linarith [hn w hwR]
  refine ⟨G, hU, hh, hD, ?_⟩
  intro K hK hKU ε hε
  have hconv := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hloc K hKU hK
  simpa only [GermSpec.distance, dist_comm] using Metric.tendstoUniformlyOn_iff.mp hconv ε hε

theorem rescaledPrefixLimitExtension : rescaledPrefixLimitExtension_type := by
  intro d f u h hh hs ht hl hn j V G hVo hVne hV hpatch
  let : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨b, hbV, hbreg⟩ := regular_points_in_open_patch hh hn hVo hVne hV
  obtain ⟨_, k, hk, hc⟩ := hpatch
  have hcH : CompactConvergenceSpec.HolomorphicConvergence (M := .plane) (N := .plane)
      (freeFilter u) (fun n => h.prefixDomain (k.val n) n) (fun n => h.prefix (k.val n) n) V G :=
    ⟨hVo, eventually_prefix_holomorphic hh k, hc⟩
  have hder := coordinateDerivativeConvergence hcH () () 1
  have hder' : LimitSpec.TendstoLocallyUniformlyOn (freeFilter u) dist
      (fun n => h.prefixDomain (k.val n) n) (fun n => deriv (h.prefix (k.val n) n)) V (deriv G) := by
    have he (g : ℂ → ℂ) : GermSpec.coordinateMap (M := .plane) (N := .plane) () () g = g := rfl
    simpa [CompactConvergenceSpec.coordinateDomain, GermSpec.chart, he, iteratedDeriv_one] using hder
  have hsingle : {b} ⊆ V := singleton_subset_iff.mpr hbV
  let M := ‖G b‖ + ‖deriv G b‖ + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hbnd : ∀ᶠ n in freeFilter u,
      ‖h.prefix (k.val n) n b‖ ≤ M ∧ ‖deriv (h.prefix (k.val n) n) b‖ ≤ M := by
    filter_upwards [hc.2 _ (isCompact_singleton (x := b)) hsingle 1 zero_lt_one,
      hder'.2 _ (isCompact_singleton (x := b)) hsingle 1 zero_lt_one] with n hval hder
    have hv := hval b (mem_singleton b)
    have hd := hder b (mem_singleton b)
    rw [dist_eq_norm] at hv hd
    have h₁ := norm_add_le (h.prefix (k.val n) n b - G b) (G b)
    have h₂ := norm_add_le (deriv (h.prefix (k.val n) n) b - deriv G b) (deriv G b)
    rw [sub_add_cancel] at h₁ h₂
    dsimp [M]
    exact ⟨by linarith [norm_nonneg (deriv G b)], by linarith [norm_nonneg (G b)]⟩
  have hfin := eventually_prefix_finite hh hs (terminal_scale_small hh ht hl) k hbreg.1
    ((hc.1 _ isCompact_singleton hsingle).mono fun n hn => hn (mem_singleton b))
    (hbnd.mono fun _ hn => hn.1)
  have hbound := kernel_local_bounds hh hn k hfin (regular_local_bounds hh hn k hfin hbreg hM hbnd)
  obtain ⟨H, hH⟩ := holomorphic_ultralimit (kernel_domain hh).2.1 hfin
    (eventually_prefix_holomorphic hh k) hbound
  refine ⟨H, ⟨holomorphicLimit hH, k, hk, hH.2.2⟩, ?_⟩
  intro z hz
  apply tendsto_nhds_unique (f := fun n => h.prefix (k.val n) n z) (l := freeFilter u)
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (hH.2.2.2 _ isCompact_singleton (singleton_subset_iff.mpr (hV hz)) ε hε).mono
      fun _ hi => hi z (mem_singleton z)
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (hc.2 _ isCompact_singleton (singleton_subset_iff.mpr hz) ε hε).mono
      fun _ hi => hi z (mem_singleton z)

end YeChenII
