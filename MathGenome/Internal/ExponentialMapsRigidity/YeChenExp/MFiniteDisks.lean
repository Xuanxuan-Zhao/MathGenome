import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MFiniteDisks
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MConstantLocation
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImages
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Scales
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Quarter
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.ChordalMetric
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MConstantLocation
noncomputable section

open Filter Function Set Metric
open scoped Topology ENNReal
open Specs.YeChenExp
open Specs.YeChenExp.Base (disk unitDisk T)
open Specs.YeChenExp.Geometry

namespace YeChenExp

private theorem effective_of_eventually_le {c : ℂ} {U : Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {i j : ℕ → ℕ}
    (hj : j ∈ Specs.YeChenExp.Scales.effectiveTimes c U r)
    (hij : ∀ᶠ n in Limits.freeFilter U, i n ≤ j n) :
    i ∈ Specs.YeChenExp.Scales.effectiveTimes c U r := by
  obtain ⟨δ, hδ, hj⟩ := hj
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hj, hij] with n hn hn'
  apply hn.trans
  apply Finset.le_inf
  intro k hk
  exact Finset.inf_le (Finset.Icc_subset_Icc_right hn' hk)

private theorem eventually_lt_of_effective {c : ℂ} {U : Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {i q : ℕ → ℕ}
    (hi : i ∈ Specs.YeChenExp.Scales.effectiveTimes c U r)
    (hq : q ∉ Specs.YeChenExp.Scales.effectiveTimes c U r) :
    ∀ᶠ n in Limits.freeFilter U, i n < q n := by
  by_contra h
  exact hq (effective_of_eventually_le hi <| U.1.eventually_not.mpr h |>.mono
    (fun _ hn => Nat.le_of_not_gt hn))

private theorem sourceImage_project_collision {c : ℂ} {r : ℕ → ℝ} {H : SourceDiskData}
    {n i j : ℕ} {v w : ℂ} (hij : i ≤ j) (hjq : j ≤ H.q n)
    (hr : r n ≠ 0) (h : sourceImage c r H n i v = sourceImage c r H n j w) :
    sourceImage c r H n 0 v = sourceImage c r H n (j - i) w := by
  have hr' : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have eq := congrArg (fun x : ℂ => (Exp.f c)^[i] ((r n : ℂ) * x) / (r n : ℂ)) h
  simpa only [sourceImage, MImages.sourceImage, mul_div_cancel₀ _ hr',
    ← Function.iterate_add_apply, Nat.sub_zero,
    show i + (H.q n - i) = H.q n by omega,
    show i + (H.q n - j) = H.q n - (j - i) by omega] using eq

/-- Projecting a collision yields a point on the terminal image and on the
limit image at the positive difference lag. A finite constant at that lag is
ruled out by the constant-location premise. -/
private theorem cap_projected_collision_impossible
    (locate : MConstantLocation.source_cap_constant_location_type)
    {c μ Γ U r m H G₀} (hcap : MCap.HasForbiddenCap c μ Γ U r m H G₀)
    {E : Set ℂ}
    (hdisj : ∀ i j G J, MCap.IsNonconstantEffectiveSourceImageLimit c U r H i G →
      MCap.IsNonconstantEffectiveSourceImageLimit c U r H j J →
      ¬ (i =ᶠ[Limits.freeFilter U] j) → Disjoint (G '' E) (J '' E))
    (hzero : MCap.IsNonconstantEffectiveSourceImageLimit c U r H (fun _ => 0) G₀)
    {k : ℕ → ℕ} (hk : k ∈ Specs.YeChenExp.Scales.effectiveTimes c U r)
    (hkq : ∀ᶠ n in Limits.freeFilter U, 1 ≤ k n ∧ k n < H.q n)
    {v w : ℂ} (hv : v ∈ E) (hw : w ∈ E)
    (hlim : ∃ G : ℂ → ℂ,
      IsSourceImageLimit c U r H k (D12Complex.sphereFinite ∘ G) ∧
      ((∃ p, G = fun _ => p) ∨
        ∃ x ∈ unitDisk, ∃ y ∈ unitDisk, G x ≠ G y))
    (hmatch : ∀ G : ℂ → ℂ, IsSourceImageLimit c U r H k (D12Complex.sphereFinite ∘ G) →
      G₀ v = G w)
    (hE : E ⊆ unitDisk) : False := by
  obtain ⟨G, hG, ⟨p, rfl⟩ | hn⟩ := hlim
  ·
    have hp := locate c μ Γ U r m H G₀ hcap k p hk hkq hG
    exact Set.disjoint_left.mp hcap.2.1.2.2 ⟨v, hE hv, hmatch _ hG⟩ hp
  · have hne : ¬ ((fun _ : ℕ => (0 : ℕ)) =ᶠ[Limits.freeFilter U] k) := by
      intro heq
      have hbad : ∀ᶠ n in Limits.freeFilter U, False := by
        filter_upwards [heq, hkq] with n hn hn'
        omega
      let _ : (Limits.freeFilter U).NeBot := U.1.neBot
      exact hbad.exists.elim (fun _ hf => hf)
    have hj : MCap.IsNonconstantEffectiveSourceImageLimit c U r H k G :=
      ⟨hk, hkq.mono (fun _ hn => hn.2), hG, hn⟩
    exact Set.disjoint_left.mp (hdisj _ _ _ _ hzero hj hne) ⟨v, hv, rfl⟩
      ⟨w, hw, (hmatch G hG).symm⟩


open D12Complex (DiskPhi)
open private distance_lt_top_mem_component disk_phi_pair disk_connected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
open private normalized normalized_data normalized_deriv_norm norm_gap
  from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.SchwarzPick

private theorem cap_ball_displacement {a w : ℂ} (ha : a ∈ unitDisk)
    (hw : w ∈ hyperbolicBall unitDisk a (ENNReal.ofReal (2 * Real.artanh (1 / 2)))) :
    w ∈ unitDisk ∧ ‖w - a‖ < 1 - ‖a‖ ^ 2 := by
  have hw' : w ∈ unitDisk :=
    connectedComponentIn_subset _ _ (distance_lt_top_mem_component
      (hw.trans ENNReal.ofReal_lt_top))
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hw'' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw'
  have hp := D12Complex.DiskAutomorphisms.phi_biholomorphicPair a ha
  have hpn : ‖DiskPhi a w‖ < 1 := mem_ball_zero_iff.mp (hp.2.2.1 hw')
  change hyperbolicDistance unitDisk a w < _ at hw
  change Specs.YeChenExp.Geometry.hyperbolicDistance unitDisk a w < _ at hw
  rw [YeChenExp.hyperbolicDistance_unitDisk ha hw',
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (mul_nonneg (by norm_num) (Real.artanh_nonneg (norm_nonneg _)))] at hw
  have hpt : ‖DiskPhi a w‖ < 1 / 2 :=
    (Real.artanh_lt_artanh_iff ⟨by linarith [norm_nonneg (DiskPhi a w)], hpn⟩
      (by norm_num)).mp (by linarith)
  have hn : ‖star a * w‖ < 1 := by
    rw [norm_mul, norm_star]
    nlinarith [norm_nonneg a, norm_nonneg w,
      mul_nonneg (norm_nonneg a) (sub_nonneg.mpr hw''.le)]
  have hden : 1 - star a * w ≠ 0 := by
    intro hz
    rw [sub_eq_zero.mp hz |>.symm, norm_one] at hn
    exact (lt_irrefl 1) hn
  rw [DiskPhi, norm_div, div_lt_iff₀ (norm_pos_iff.mpr hden)] at hpt
  have hdecomp : 1 - star a * w = (1 - star a * a) + star a * (a - w) := by ring
  have hbound := norm_add_le (1 - star a * a) (star a * (a - w))
  have hreal := norm_gap ha
  rw [← hdecomp, hreal, norm_mul, norm_star, norm_sub_rev a w] at hbound
  refine ⟨hw', ?_⟩
  nlinarith [norm_nonneg (w - a),
    mul_nonneg (norm_nonneg (w - a)) (sub_nonneg.mpr ha'.le)]

private theorem cap_tail_hyperbolic_balls {ξ₀ ξ : ℂ} {s ρ₀ : ℝ}
    (hξ : ξ ∈ T ∩ disk ξ₀ s) (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ < 1) :
    ∃ ρ₁ ∈ Ico ρ₀ 1, ∀ ρ ∈ Ico ρ₁ 1,
      hyperbolicBall unitDisk ((ρ : ℂ) * ξ) (ENNReal.ofReal (2 * Real.artanh (1 / 2))) ⊆
        unitDisk ∩ disk ξ₀ s := by
  have hξn : ‖ξ‖ = 1 := by
    have h := hξ.1
    change dist ξ 0 = 1 at h
    simpa only [dist_zero_right] using h
  have hξs : ‖ξ - ξ₀‖ < s := mem_ball_iff_norm.mp hξ.2
  let ρ₁ := max ρ₀ (1 - (s - ‖ξ - ξ₀‖) / 4)
  refine ⟨ρ₁, ⟨le_max_left _ _, max_lt hρ₁ (by linarith)⟩, ?_⟩
  intro ρ hρ w hw
  have hρpos : 0 < ρ := hρ₀.trans_le ((le_max_left _ _).trans hρ.1)
  have hnorm : ‖(ρ : ℂ) * ξ‖ = ρ := by
    rw [norm_mul, hξn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρpos]
  have hmark : (ρ : ℂ) * ξ ∈ unitDisk := mem_ball_zero_iff.mpr (hnorm.trans_lt hρ.2)
  obtain ⟨hwD, hwclose⟩ := cap_ball_displacement hmark hw
  have hclose : ‖(ρ : ℂ) * ξ - ξ‖ = 1 - ρ := by
    rw [show (ρ : ℂ) * ξ - ξ = ((ρ : ℂ) - 1) * ξ by ring, norm_mul, hξn, mul_one,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hρ.2.le)]
    ring
  have ht := norm_sub_le_norm_sub_add_norm_sub w ((ρ : ℂ) * ξ) ξ₀
  have ht' := norm_sub_le_norm_sub_add_norm_sub ((ρ : ℂ) * ξ) ξ ξ₀
  have hnear : 1 - (s - ‖ξ - ξ₀‖) / 4 ≤ ρ := (le_max_right _ _).trans hρ.1
  rw [hnorm] at hwclose
  refine ⟨hwD, mem_ball_iff_norm.mpr ?_⟩
  rw [hclose] at ht'
  nlinarith [sq_nonneg (1 - ρ)]

open private sphereMetric sphere_dist from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra
attribute [local instance] sphereMetric

private theorem centered_image_contains_disk (R : ℝ) (hR : 0 < R) (hR₁ : R < 1) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ f : ℂ → ℂ,
      D12Complex.HolomorphicOn unitDisk f → MapsTo f unitDisk unitDisk →
      f 0 = 0 → 1 / 2 ≤ ‖deriv f 0‖ → disk 0 b ⊆ f '' disk 0 R := by
  classical
  by_contra h
  have hex (n : ℕ) : ∃ (f : ℂ → ℂ) (w : ℂ),
      D12Complex.HolomorphicOn unitDisk f ∧ MapsTo f unitDisk unitDisk ∧
      f 0 = 0 ∧ 1 / 2 ≤ ‖deriv f 0‖ ∧
      w ∈ disk 0 (1 / ((n : ℝ) + 2)) ∧ w ∉ f '' disk 0 R := by
    have hb : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hb₁ : (1 : ℝ) / ((n : ℝ) + 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hn : ¬ ∀ f : ℂ → ℂ, D12Complex.HolomorphicOn unitDisk f →
        MapsTo f unitDisk unitDisk → f 0 = 0 → 1 / 2 ≤ ‖deriv f 0‖ →
        disk 0 (1 / ((n : ℝ) + 2)) ⊆ f '' disk 0 R :=
      fun hh => h ⟨_, hb, hb₁, hh⟩
    push Not at hn
    obtain ⟨f, hf, hm, hz, hd, hn⟩ := hn
    obtain ⟨w, hw, hwo⟩ := not_subset.mp hn
    exact ⟨f, w, hf, hm, hz, hd, hw, hwo⟩
  choose f w hf hm hz hd hw hwo using hex
  let U : Limits.FreeUltrafilter := Classical.choice YeChenExp.freeUltrafilter_nonempty
  let _ : (Limits.freeFilter U).NeBot := U.1.neBot
  have hD : D12Complex.IsDomain unitDisk :=
    ⟨⟨0, mem_ball_self zero_lt_one⟩, Metric.isOpen_ball, disk_connected.2⟩
  have hhol : ∀ᶠ n in Limits.freeFilter U, D12Complex.HolomorphicOn unitDisk (f n) :=
    Eventually.of_forall hf
  obtain ⟨G, hG⟩ := spherical_ultralimit_of_bounded U (fun _ => unitDisk) unitDisk f hD hhol
    (fun K _ hK => ⟨1, Eventually.of_forall fun n =>
      ⟨hK, fun z hz => (mem_ball_zero_iff.mp (hm n (hK hz))).le⟩⟩)
  have hzero : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
  have hGzero : G 0 = D12Complex.sphereFinite 0 := by
    have hu : TendstoUniformlyOn (fun n => D12Complex.sphereFinite ∘ f n) G
        (Limits.freeFilter U) ({0} : Set ℂ) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      exact (hG {0} isCompact_singleton (singleton_subset_iff.mpr hzero)).2 ε hε |>.mono
        (fun n hn z hz => by simpa only [sphere_dist, Function.comp_apply] using hn z hz)
    have h := hu.tendsto_at (show (0 : ℂ) ∈ ({0} : Set ℂ) by simp)
    rw [show (fun n => (D12Complex.sphereFinite ∘ f n) 0) =
      fun _ => D12Complex.sphereFinite 0 by funext n; simp [hz n]] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  obtain ⟨_, hc⟩ | hInf := finite_spherical_ultralimit U _ _ f G hD hhol hG
  · let g := D12Complex.scalarFinitePart G
    have hgzero : g 0 = 0 := by simp [g, D12Complex.scalarFinitePart, hGzero]
    have hdg : Tendsto (fun n => deriv (f n) 0) (Limits.freeFilter U) (𝓝 (deriv g 0)) := by
      simpa only [iteratedDeriv_one] using
        (((iteratedDeriv_compactConvergesOn (Limits.freeFilter U) (fun _ => unitDisk) unitDisk f g hc 1) isCompact_singleton
          (singleton_subset_iff.mpr hzero)).2.tendsto_at (show (0 : ℂ) ∈ ({0} : Set ℂ) by simp))
    have hlower : 1 / 2 ≤ ‖deriv g 0‖ :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hdg.norm hd
    have hRsub : disk 0 R ⊆ unitDisk := Metric.ball_subset_ball hR₁.le
    have hDR : D12Complex.IsDomain (disk 0 R) :=
      ⟨⟨0, mem_ball_self hR⟩, Metric.isOpen_ball, (convex_ball _ _).isPreconnected⟩
    have hwlim : Tendsto w (Limits.freeFilter U) (𝓝 0) := by
      apply (squeeze_zero_norm (fun n => (mem_ball_zero_iff.mp (hw n)).le) ?_).mono_left U.2
      simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop))
    have hconv : Limits.HolomorphicConvergesOn (Limits.freeFilter U)
        (fun _ => disk 0 R) (disk 0 R) f g := by
      refine ⟨⟨Metric.isOpen_ball, fun z hz => hc.1.2 z (hRsub hz)⟩,
        hhol.mono (fun _ hn => ⟨Metric.isOpen_ball, fun z hz => hn.2 z (hRsub hz)⟩), ?_⟩
      intro K hK hKR
      exact ⟨Eventually.of_forall (fun _ => hKR), (hc.2.2 hK (hKR.trans hRsub)).2⟩
    obtain hne | heq := omitted_moving_value_ultralimit U _ _ f g w 0 hDR hconv hwlim
      (Eventually.of_forall fun n z hz hval => hwo n ⟨z, hz, hval⟩)
    · exact hne 0 (mem_ball_self hR) hgzero
    · have hevent : g =ᶠ[𝓝 0] (fun _ => (0 : ℂ)) :=
        Filter.mem_of_superset
          (Metric.isOpen_ball.mem_nhds (show (0 : ℂ) ∈ disk 0 R from mem_ball_self hR)) heq
      rw [hevent.deriv_eq, deriv_const, norm_zero] at hlower
      norm_num at hlower
  · have he := hInf hzero
    rw [hGzero] at he
    exact OnePoint.coe_ne_infty (0 : ℂ) he


private theorem sourceImage_tendsto_spherical {c : ℂ} {U : Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {H : SourceDiskData} {i : ℕ → ℕ} {G : ℂ → Base.Sphere}
    (hG : IsSourceImageLimit c U r H i G) {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ unitDisk) :
    TendstoUniformlyOn (fun n z => D12Complex.sphereFinite (sourceImage c r H n (i n) z))
      G (Limits.freeFilter U) K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hG.2 K hK hKD ε hε] with n hn z hz
  rw [sphere_dist]
  exact hn z hz

private theorem sourceImage_tendsto_at_moving_point {c : ℂ} {U : Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {H : SourceDiskData} {i : ℕ → ℕ} {G : ℂ → Base.Sphere}
    (hG : IsSourceImageLimit c U r H i G) {K : Set ℂ} (hK : IsCompact K)
    (hKD : K ⊆ unitDisk)
    (hhol : ∀ᶠ n in Limits.freeFilter U,
      D12Complex.HolomorphicOn unitDisk (sourceImage c r H n (i n)))
    {v : ℕ → ℂ} {w : ℂ} (hv : ∀ᶠ n in Limits.freeFilter U, v n ∈ K)
    (hw : w ∈ K) (ht : Tendsto v (Limits.freeFilter U) (𝓝 w)) :
    Tendsto (fun n => D12Complex.sphereFinite (sourceImage c r H n (i n) (v n)))
      (Limits.freeFilter U) (𝓝 (G w)) := by
  let _ : (Limits.freeFilter U).NeBot := U.1.neBot
  have hu := sourceImage_tendsto_spherical hG hK hKD
  have hcont : ContinuousOn G K := hu.continuousOn ((hhol.mono fun n hn =>
    D12Complex.continuous_sphereFinite.comp_continuousOn (fun z hz =>
      (hn.2 z (hKD hz)).continuousAt.continuousWithinAt)).frequently)
  have hlim : Tendsto (G ∘ v) (Limits.freeFilter U) (𝓝 (G w)) :=
    (hcont w hw).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, hv⟩)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hv, (Metric.tendstoUniformlyOn_iff.mp hu) (ε / 2) (half_pos hε),
    (Metric.tendsto_nhds.mp hlim) (ε / 2) (half_pos hε)] with n hn hnu hnt
  have hnu' := hnu (v n) hn
  rw [dist_comm] at hnu'
  exact (dist_triangle _ (G (v n)) _).trans_lt
    (by exact (add_lt_add hnu' hnt).trans_le (by ring_nf; exact le_rfl))

private theorem sourceImage_holomorphic {c μ Γ U r m H}
    (hH : IsSourceDiskHistory c μ Γ U r m H) (i : ℕ → ℕ) :
    ∀ᶠ n in Limits.freeFilter U, D12Complex.HolomorphicOn unitDisk (sourceImage c r H n (i n)) := by
  filter_upwards [hH.2.2.2.1] with n hn
  refine ⟨Metric.isOpen_ball, fun z hz => ?_⟩
  have hF : Differentiable ℂ ((Exp.f c)^[H.q n - i n]) :=
    (Complex.differentiable_exp.const_mul c : Differentiable ℂ (Exp.f c)).iterate _
  exact ((hF _).comp z ((hn.2.2 _ le_rfl).1.1.2 z hz)).div_const _

private theorem finite_image_limit_cases {c : ℂ} {U : Limits.FreeUltrafilter} {r : ℕ → ℝ}
    {H : SourceDiskData} {k : ℕ → ℕ} {G : ℂ → Base.Sphere}
    (hk : ∀ᶠ n in Limits.freeFilter U, k n ≤ H.q n)
    (hfin : ∀ z ∈ unitDisk, G z ≠ D12Complex.sphereInfty)
    (hG : IsSourceImageLimit c U r H k G) :
    ∃ g : ℂ → ℂ, IsSourceImageLimit c U r H k (D12Complex.sphereFinite ∘ g) ∧
      ((∃ p, g = fun _ => p) ∨ ∃ x ∈ unitDisk, ∃ y ∈ unitDisk, g x ≠ g y) := by
  classical
  let g := D12Complex.scalarFinitePart G
  have heq : ∀ z ∈ unitDisk, D12Complex.sphereFinite (g z) = G z := by
    intro z hz
    cases h : G z with
    | none => exact (hfin z hz h).elim
    | some v =>
      change D12Complex.sphereFinite (g z) = D12Complex.sphereFinite v
      rw [show g z = v by
        simp only [g, D12Complex.scalarFinitePart,
          show G z = D12Complex.sphereFinite v from h,
          D12Complex.finiteCoordinate_sphereFinite
          ]]
  by_cases hg : ∃ x ∈ unitDisk, ∃ y ∈ unitDisk, g x ≠ g y
  · refine ⟨g, ⟨hk, ?_⟩, Or.inr hg⟩
    intro K hK hKD ε hε
    filter_upwards [hG.2 K hK hKD ε hε] with n hn z hz
    simpa only [Function.comp_apply, heq z (hKD hz)] using hn z hz
  · have hzero : (0 : ℂ) ∈ unitDisk := mem_ball_self zero_lt_one
    have hconst : ∀ z ∈ unitDisk, g z = g 0 :=
      fun z hz => not_ne_iff.mp (fun hne => hg ⟨z, hz, 0, hzero, hne⟩)
    refine ⟨fun _ => g 0, ⟨hk, ?_⟩, Or.inl ⟨g 0, rfl⟩⟩
    intro K hK hKD ε hε
    filter_upwards [hG.2 K hK hKD ε hε] with n hn z hz
    simpa only [Function.comp_apply, ← hconst z (hKD hz), heq z (hKD hz)] using hn z hz

open D12Complex (DiskPhiInv)
open private pair_comp pair_symm from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private lagPiece_image_cases from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle

private theorem centered_source_ball {z : ℂ} (hz : z ∈ unitDisk)
    {d : ℝ} :
    MapsTo (DiskPhiInv z) (disk 0 (Real.tanh (d / 2)))
      (hyperbolicBall unitDisk z (ENNReal.ofReal d)) := by
  intro v hv
  have hvD : v ∈ unitDisk :=
    Metric.ball_subset_ball (Real.tanh_lt_one _).le hv
  have hp := disk_phi_pair hz
  have hφ : DiskPhi z (DiskPhiInv z v) = v := hp.2.2.2.2.2 hvD
  change Specs.YeChenExp.Geometry.hyperbolicDistance unitDisk z (DiskPhiInv z v) < _
  rw [hyperbolicDistance_unitDisk hz (hp.2.2.2.1 hvD), hφ]
  apply ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (mul_nonneg (by norm_num) (Real.artanh_nonneg (norm_nonneg _))) |>.mpr
  have ht := (Real.artanh_lt_artanh_iff
    ⟨by linarith [norm_nonneg v], mem_ball_zero_iff.mp hvD⟩
    (abs_lt.mp (Real.abs_tanh_lt_one (d / 2)))).mpr (mem_ball_zero_iff.mp hv)
  rw [Real.artanh_tanh] at ht
  linarith

private theorem comparable_disks_of_bounded_derivative {d b : ℝ}
    (hb : 0 < b) (hb₁ : b < 1)
    (hcenter : ∀ f : ℂ → ℂ,
      D12Complex.HolomorphicOn unitDisk f → MapsTo f unitDisk unitDisk →
      f 0 = 0 → 1 / 2 ≤ ‖deriv f 0‖ →
      disk 0 b ⊆ f '' disk 0 (Real.tanh (d / 2)))
    {c Γ H n m i z} (hz : z ∈ unitDisk)
    (hΓ : CPuzzleDef.PuzzleBoundary c Γ)
    (hadm : CPuzzleDef.PuzzleAdmissible c Γ (H.x n) (H.q n) m)
    (hi : i ≤ H.q n)
    (hcharts : ∀ j ≤ H.q n, CHeightDef.IsLagRiemannPair c Γ (H.x n) (H.q n) m j
      (H.chart n j) (H.invChart n j))
    (hlambda : 1 / 2 ≤ sourceHyperbolicDeriv c H n i z) :
    let F := (Exp.f c)^[H.q n - i] ∘ H.chart n (H.q n)
    let V := CPuzzleDef.lagPiece c Γ (H.x n) (H.q n) m i
    disk (F z) ((b / 4) * conformalRadius V (F z)) ⊆
      F '' hyperbolicBall unitDisk z (ENNReal.ofReal d) := by
  let F := (Exp.f c)^[H.q n - i] ∘ H.chart n (H.q n)
  let V := CPuzzleDef.lagPiece c Γ (H.x n) (H.q n) m i
  let ψ := sourceTransition c H n i
  obtain ⟨hhol, hmap, _⟩ :=
    sourceTransition_on_disk c Γ m H n i hi hadm (hcharts _ le_rfl) (hcharts _ hi)
  have hiter : MapsTo ((Exp.f c)^[H.q n - i])
      (CPuzzleDef.lagPiece c Γ (H.x n) (H.q n) m (H.q n)) V := by
    intro w hw
    have hw' := mem_image_of_mem ((YeChenExp.f c)^[H.q n - i]) (show w ∈ YeChenExp.lagPiece c Γ (H.x n) (H.q n) m (H.q n) from hw)
    rcases lagPiece_image_cases hΓ hadm le_rfl hi with ⟨_, he⟩ | ⟨_, _, _, _, _, he⟩
    · rwa [he] at hw'
    · rw [he] at hw'
      exact hw'.1
  have hF : MapsTo F unitDisk V := hiter.comp (hcharts _ le_rfl).1.2.2.1
  have hχ := (hcharts _ hi).1
  have hFψ : EqOn F (H.chart n i ∘ ψ) unitDisk :=
    fun w hw => (hχ.2.2.2.2.2 (hF hw)).symm
  let p := H.chart n i ∘ DiskPhiInv (ψ z)
  have hp := pair_comp hχ (pair_symm (disk_phi_pair (hmap hz)))
  have hp0 : p 0 = F z := by simpa [p, DiskPhiInv] using (hFψ hz).symm
  obtain ⟨hdom, hsc, hproper⟩ := puzzlePiece_domain hΓ (hadm i hi)
  have hR := isRiemannComponent_of_domain hdom.2.1 hsc hproper (hF hz)
  have hcomp : connectedComponentIn V (F z) = V :=
    hdom.2.2.connectedComponentIn (hF hz)
  have hrad : conformalRadius V (F z) = ‖deriv p 0‖ :=
    conformalRadius_eq_norm_deriv hR (by rwa [hcomp]) hp0
  have hpn := normalized_data hhol hmap hz
  have hpn' : 1 / 2 ≤ ‖deriv (normalized ψ z) 0‖ := by
    rw [normalized_deriv_norm hhol hmap hz]
    change 1 / 2 ≤ (1 - ‖z‖ ^ 2) * ‖deriv ψ z‖ / (1 - ‖ψ z‖ ^ 2) at hlambda
    rw [div_mul_eq_mul_div, mul_comm]
    exact hlambda
  have hcover := hcenter _ hpn.1 hpn.2.1 hpn.2.2 hpn'
  have hsub : disk 0 b ⊆ unitDisk := Metric.ball_subset_ball hb₁.le
  have hpu : Base.UnivalentOn (disk 0 b) p :=
    ⟨⟨Metric.isOpen_ball, fun w hw => hp.1.2 w (hsub hw)⟩,
      (hp.2.2.2.2.1.injOn).mono hsub⟩
  dsimp only
  intro w hw
  obtain ⟨u, hu, huw⟩ := (quarter p 0 b hb hpu)
    (show w ∈ disk (p 0) (b * ‖deriv p 0‖ / 4) from by
      rw [hp0, ← hrad, show b * conformalRadius V (F z) / 4 =
        (b / 4) * conformalRadius V (F z) by ring]
      exact hw)
  obtain ⟨v, hv, hvu⟩ := hcover hu
  refine ⟨DiskPhiInv z v, centered_source_ball hz hv, ?_⟩
  have hvD : v ∈ unitDisk := Metric.ball_subset_ball (Real.tanh_lt_one _).le hv
  have harg := (disk_phi_pair hz).2.2.2.1 hvD
  change F (DiskPhiInv z v) = w
  rw [← huw, ← hvu, hFψ harg]
  change H.chart n i (ψ (DiskPhiInv z v)) =
    H.chart n i (DiskPhiInv (ψ z) (DiskPhi (ψ z) (ψ (DiskPhiInv z v))))
  rw [(disk_phi_pair (hmap hz)).2.2.2.2.1 (hmap harg)]

open private pair_deriv_mul from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk

private theorem sourceImage_deriv_ne_zero {c μ Γ U r m H}
    (hH : IsSourceDiskHistory c μ Γ U r m H) (i : ℕ → ℕ) :
    ∀ᶠ n in Limits.freeFilter U, ∀ z ∈ unitDisk, deriv (sourceImage c r H n (i n)) z ≠ 0 := by
  have hc : c ≠ 0 := hH.1.1.1
  filter_upwards [hH.2.2.2.1] with n hn z hz
  have hchart := (hn.2.2 _ le_rfl).1
  have hχ : deriv (H.chart n (H.q n)) z ≠ 0 := by
    intro he
    have hp := pair_deriv_mul hchart hz
    simp [he] at hp
  have hF := iterate_conformal hc (H.q n - i n)
  have hr : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hH.2.2.1.1 n).ne'
  have hder := (((hF.1.2 _ (mem_univ _)).hasDerivAt).comp z
    ((hchart.1.2 z hz).hasDerivAt)).div_const (r n : ℂ)
  exact hder.deriv.symm ▸ div_ne_zero (mul_ne_zero (hF.2 _ (mem_univ _)) hχ) hr

private theorem cap_terminal_convergence {c μ Γ U r m H G₀}
    (hH : IsSourceDiskHistory c μ Γ U r m H)
    (hzero : MCap.IsNonconstantEffectiveSourceImageLimit c U r H (fun _ => 0) G₀) :
    Limits.HolomorphicConvergesOn (Limits.freeFilter U) (fun _ => unitDisk) unitDisk
      (fun n => sourceImage c r H n 0) G₀ ∧
    ∀ z ∈ unitDisk, deriv G₀ z ≠ 0 := by
  let D := unitDisk
  have hD : D12Complex.IsDomain D :=
    ⟨⟨0, mem_ball_self zero_lt_one⟩, Metric.isOpen_ball, disk_connected.2⟩
  have hG := hzero.2.2.1
  have hhol := sourceImage_holomorphic hH (fun _ => 0)
  have hc : SphericalCompactConvergesOn (Limits.freeFilter U) (fun _ => D) D
      (fun n => D12Complex.sphereFinite ∘ sourceImage c r H n 0) (D12Complex.sphereFinite ∘ G₀) :=
    fun K hK hKD => ⟨Eventually.of_forall (fun _ => hKD), hG.2 K hK hKD⟩
  obtain ⟨_, hconv⟩ | hInf := finite_spherical_ultralimit U _ _ _ _ hD hhol hc
  · have hsame : D12Complex.scalarFinitePart (D12Complex.sphereFinite ∘ G₀) = G₀ := by
      funext z
      simp [D12Complex.scalarFinitePart, D12Complex.finiteCoordinate_sphereFinite]
    rw [hsame] at hconv
    refine ⟨hconv, ?_⟩
    have hderconv : Limits.HolomorphicConvergesOn (Limits.freeFilter U) (fun _ => D) D
        (fun n => deriv (sourceImage c r H n 0)) (deriv G₀) := by
      refine ⟨⟨hconv.1.1, fun z hz => ?_⟩, hhol.mono (fun n hn =>
        ⟨hn.1, fun z hz => ?_⟩), ?_⟩
      · exact ((show DifferentiableOn ℂ _ D from fun x hx =>
          (hconv.1.2 x hx).differentiableWithinAt).analyticOnNhd hconv.1.1 z hz).deriv.differentiableAt
      · exact ((show DifferentiableOn ℂ _ D from fun x hx =>
          (hn.2 x hx).differentiableWithinAt).analyticOnNhd hn.1 z hz).deriv.differentiableAt
      · simpa only [iteratedDeriv_one] using
          iteratedDeriv_compactConvergesOn (Limits.freeFilter U) (fun _ => D) D _ _ hconv 1
    obtain h | h := omitted_moving_value_ultralimit U _ _ _ _ (fun _ => 0) 0 hD
      hderconv tendsto_const_nhds (sourceImage_deriv_ne_zero hH (fun _ => 0))
    · exact h
    · obtain ⟨x, hx, y, hy, hne⟩ := hzero.2.2.2
      have he := Convex.norm_image_sub_le_of_norm_deriv_le (fun z hz => hconv.1.2 z hz)
        (C := 0) (fun z hz => by rw [h hz, norm_zero]) (convex_ball _ _) hx hy
      exact False.elim (hne (sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using he))).symm)
  · exact False.elim (OnePoint.coe_ne_infty (G₀ 0)
      (hInf (show (0 : ℂ) ∈ D from mem_ball_self zero_lt_one)))

private theorem locally_injective_of_derivative_convergence {l : Filter ℕ}
    {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hconv : Limits.HolomorphicConvergesOn l (fun _ => unitDisk) unitDisk f g)
    {z : ℂ} (hz : z ∈ unitDisk) (hd : deriv g z ≠ 0) :
    ∃ R > 0, closedBall z R ⊆ unitDisk ∧
      ∀ᶠ n in l, Base.UnivalentOn (disk z R) (f n) := by
  let b := ‖deriv g z‖
  have hb : 0 < b := norm_pos_iff.mpr hd
  have hcont : ContinuousAt (deriv g) z :=
    ((show DifferentiableOn ℂ g unitDisk from fun x hx =>
      (hconv.1.2 x hx).differentiableWithinAt).analyticOnNhd hconv.1.1 z hz).deriv.continuousAt
  have hn : {w | ‖deriv g w - deriv g z‖ < b / 4} ∈ 𝓝 z :=
    by
      have h := hcont.tendsto (ball_mem_nhds (deriv g z) (by positivity : 0 < b / 4))
      exact Filter.mem_of_superset h (fun w hw => mem_ball_iff_norm.mp hw)
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Metric.isOpen_ball.mem_nhds hz) hn)
  have hsmall : closedBall z (R / 2) ⊆ ball z R :=
    closedBall_subset_ball (half_lt_self hR)
  have hK : closedBall z (R / 2) ⊆ unitDisk := fun _ hw => (hsub (hsmall hw)).1
  have hconv' := iteratedDeriv_compactConvergesOn l (fun _ => unitDisk) unitDisk f g hconv 1
    (isCompact_closedBall z (R / 2)) hK
  refine ⟨R / 2, half_pos hR, hK, ?_⟩
  filter_upwards [hconv.2.1, (Metric.tendstoUniformlyOn_iff.mp hconv'.2) (b / 4)
    (by positivity)] with n hn hdist
  refine ⟨⟨Metric.isOpen_ball, fun w hw => hn.2 w (hK (ball_subset_closedBall hw))⟩, ?_⟩
  let F := fun w => f n w - deriv g z * w
  have hF (w : ℂ) (hw : w ∈ disk z (R / 2)) :
      HasDerivAt F (deriv (f n) w - deriv g z) w :=
    (hn.2 w (hK (ball_subset_closedBall hw))).hasDerivAt.sub
      (by simpa using (hasDerivAt_id w).const_mul (deriv g z))
  have hbnd (w : ℂ) (hw : w ∈ disk z (R / 2)) : ‖deriv F w‖ ≤ b / 2 := by
    rw [(hF w hw).deriv]
    have h₁ := hdist w (ball_subset_closedBall hw)
    rw [iteratedDeriv_one, iteratedDeriv_one, dist_eq_norm, norm_sub_rev] at h₁
    have h₂ : ‖deriv g w - deriv g z‖ < b / 4 := (hsub (hsmall (ball_subset_closedBall hw))).2
    exact (norm_sub_le_norm_sub_add_norm_sub _ (deriv g w) _).trans (by linarith)
  intro x hx y hy he
  have hh := Convex.norm_image_sub_le_of_norm_deriv_le (fun w hw => (hF w hw).differentiableAt)
    hbnd (convex_ball z (R / 2)) hx hy
  have hcalc : F y - F x = deriv g z * (x - y) := by dsimp [F]; rw [he]; ring
  rw [hcalc, norm_mul, norm_sub_rev x y] at hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (y - x)] : ‖y - x‖ = 0)) |>.symm

private theorem cap_source_image_ultralimit {c μ Γ U r m H G₀}
    (hH : IsSourceDiskHistory c μ Γ U r m H)
    (hzero : MCap.IsNonconstantEffectiveSourceImageLimit c U r H (fun _ => 0) G₀)
    {i : ℕ → ℕ} (hi : ∀ᶠ n in Limits.freeFilter U, i n < H.q n) :
    ∃ G : ℂ → Base.Sphere, IsSourceImageLimit c U r H i G ∧
      ((∀ z ∈ unitDisk, G z ≠ D12Complex.sphereInfty) ∨
        EqOn G (fun _ => D12Complex.sphereInfty) unitDisk) := by
  have hc : c ≠ 0 := hH.1.1.1
  have hD : D12Complex.IsDomain unitDisk :=
    ⟨⟨0, mem_ball_self zero_lt_one⟩, Metric.isOpen_ball, disk_connected.2⟩
  obtain ⟨hconv, hder⟩ := cap_terminal_convergence hH hzero
  let f := fun n => sourceImage c r H n (i n)
  have hhol := sourceImage_holomorphic hH i
  obtain ⟨G, hG⟩ := spherical_ultralimit_of_normal U (fun _ => unitDisk) unitDisk f hD
    (by
      intro z hz
      obtain ⟨R, hR, hsub, hu⟩ := locally_injective_of_derivative_convergence hconv hz (hder z hz)
      let A := {n | i n < H.q n ∧ Base.UnivalentOn (disk z R) (sourceImage c r H n 0) ∧
        D12Complex.HolomorphicOn unitDisk (f n)}
      have hA : A ∈ Limits.freeFilter U := hi.and (hu.and hhol)
      have hsub' : closedBall z (R / 2) ⊆ unitDisk :=
        (closedBall_subset_ball (half_lt_self hR)).trans (ball_subset_closedBall.trans hsub)
      have hV : D12Complex.IsDomain (ball z (R / 2)) :=
        ⟨⟨z, mem_ball_self (half_pos hR)⟩, isOpen_ball, isPreconnected_ball⟩
      have hh (n : ℕ) (hn : n ∈ A) : D12Complex.HolomorphicOn (ball z (R / 2)) (f n) :=
        ⟨isOpen_ball, fun w hw => hn.2.2.2 w (hsub' (ball_subset_closedBall hw))⟩
      refine ⟨R / 2, A, half_pos hR, hsub', hA,
        fun n hn => ⟨ball_subset_closedBall.trans hsub', hh n hn⟩, ?_⟩
      apply (normal_iff_sphericalDeriv_bounded _ _ hV (by rintro _ ⟨n, hn, rfl⟩; exact hh n hn)).2
      intro K _ hKV
      refine ⟨8 / R, ?_⟩
      rintro _ ⟨n, hn, rfl⟩ w hw
      have hr : r n ≠ 0 := (hH.2.2.1.1 n).ne'
      have hini : InjOn (f n) (disk z R) := by
        intro a ha b hb he
        apply hn.2.1.2 ha hb
        change MImages.sourceImage c r H n 0 a = MImages.sourceImage c r H n 0 b
        rw [sourceImage_factor c r H n (i n) hr hn.1.le]
        exact congrArg (Scales.rescaledIterate c r (fun _ => i n) n) he
      have hdisk : disk w (R / 2) ⊆ disk z R := by
        intro v hv
        exact (dist_triangle v w z).trans_lt (by
          have hv' : dist v w < R / 2 := hv
          have hw' : dist w z < R / 2 := hKV hw
          linarith)
      have hu' : Base.UnivalentOn (disk w (R / 2)) (f n) :=
        ⟨⟨isOpen_ball, fun v hv => hn.2.2.2 v (hsub (ball_subset_closedBall (hdisk hv)))⟩,
          hini.mono hdisk⟩
      have hout : (0 : ℂ) ∉ f n '' disk w (R / 2) := by
        rintro ⟨v, _, hval⟩
        exact div_ne_zero (iterate_ne_zero hc (Nat.sub_pos_of_lt hn.1)
          (H.chart n (H.q n) v)) (Complex.ofReal_ne_zero.mpr hr) hval
      have hdist : R / 2 * ‖deriv (f n) w‖ / 4 ≤ dist (0 : ℂ) (f n w) :=
        not_lt.mp (fun hh => hout (quarter _ _ _ (half_pos hR) hu' hh))
      change _ ≤ dist (0 : ℂ) (f n w) at hdist
      rw [dist_zero_left] at hdist
      change ‖deriv (f n) w‖ / (1 + ‖f n w‖ ^ 2) ≤ 8 / R
      apply (div_le_div_iff₀ (by positivity) hR).mpr
      nlinarith [sq_nonneg (‖f n w‖ - 1)])
  refine ⟨G, ⟨hi.mono (fun _ hn => hn.le), fun K hK hKD => (hG K hK hKD).2⟩, ?_⟩
  exact (finite_spherical_ultralimit U _ _ f G hD hhol hG).imp And.left id

private theorem finite_source_modulus_lower_bound {c μ Γ U r m H G₀}
    (hH : IsSourceDiskHistory c μ Γ U r m H)
    (hzero : MCap.IsNonconstantEffectiveSourceImageLimit c U r H (fun _ => 0) G₀)
    {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ unitDisk) {ℓ : ℕ → ℕ}
    (hℓ : ℓ ∈ Specs.YeChenExp.Scales.effectiveTimes c U r)
    (hℓq : ∀ᶠ n in Limits.freeFilter U, ℓ n < H.q n)
    (hbound : ∀ i G, i ∈ Specs.YeChenExp.Scales.effectiveTimes c U r →
      (∀ᶠ n in Limits.freeFilter U, i n < H.q n) →
      IsSourceImageLimit c U r H i (D12Complex.sphereFinite ∘ G) → 2 * a ≤ ‖G z‖) :
    ∀ᶠ n in Limits.freeFilter U, ∀ i ≤ ℓ n, a ≤ ‖sourceImage c r H n i z‖ := by
  classical
  let _ : (Limits.freeFilter U).NeBot := U.1.neBot
  by_contra h
  have hbad := U.1.eventually_not.mpr h
  have he : ∀ᶠ n in Limits.freeFilter U, ∃ i ≤ ℓ n, ‖sourceImage c r H n i z‖ < a := by
    filter_upwards [hbad] with n hn
    push Not at hn
    exact hn
  let i : ℕ → ℕ := fun n => if hn : ∃ j ≤ ℓ n, ‖sourceImage c r H n j z‖ < a
      then Classical.choose hn else 0
  have hi : ∀ᶠ n in Limits.freeFilter U, i n ≤ ℓ n ∧ ‖sourceImage c r H n (i n) z‖ < a := by
    filter_upwards [he] with n hn
    simpa only [i, dite_eq_left hn] using Classical.choose_spec hn
  have hiq : ∀ᶠ n in Limits.freeFilter U, i n < H.q n := by
    filter_upwards [hi, hℓq] with n hn hn' using hn.1.trans_lt hn'
  have hstay (G : ℂ → Base.Sphere) (hG : IsSourceImageLimit c U r H i G) :
      G z ∈ D12Complex.sphereFinite '' closedBall 0 a := by
    have ht := (sourceImage_tendsto_spherical hG isCompact_singleton
      (singleton_subset_iff.mpr hz)).tendsto_at (show z ∈ {z} from mem_singleton z)
    exact ((isCompact_closedBall (0 : ℂ) a).image D12Complex.continuous_sphereFinite).isClosed.mem_of_tendsto ht
      (hi.mono fun n hn => ⟨_, by simpa only [mem_closedBall, dist_zero_right] using hn.2.le, rfl⟩)
  obtain ⟨G, hG, hfin | hinf⟩ := cap_source_image_ultralimit hH hzero hiq
  · obtain ⟨g, hg, _⟩ := finite_image_limit_cases (hiq.mono fun _ hn => hn.le) hfin hG
    obtain ⟨w, hw, heq⟩ := hstay _ hg
    have heq' : w = g z := D12Complex.sphereFinite_injective heq
    have hw' : ‖g z‖ ≤ a := by simpa only [heq', mem_closedBall, dist_zero_right] using hw
    linarith [hbound i g (effective_of_eventually_le hℓ (hi.mono fun _ hn => hn.1)) hiq hg]
  · obtain ⟨w, _, hw⟩ := hstay _ hG
    rw [hinf hz] at hw
    exact OnePoint.coe_ne_infty w hw

private theorem finite_source_images_disjoint
    (locate : MConstantLocation.source_cap_constant_location_type)
    {c μ Γ U r m H G₀} (hcap : MCap.HasForbiddenCap c μ Γ U r m H G₀)
    {E B K : Set ℂ} (hBK : B ⊆ K) (hK : IsCompact K)
    (hKE : K ⊆ E) (hED : E ⊆ unitDisk)
    (hdisj : ∀ i j G J, MCap.IsNonconstantEffectiveSourceImageLimit c U r H i G →
      MCap.IsNonconstantEffectiveSourceImageLimit c U r H j J →
      ¬ (i =ᶠ[Limits.freeFilter U] j) → Disjoint (G '' E) (J '' E))
    (hzero : MCap.IsNonconstantEffectiveSourceImageLimit c U r H (fun _ => 0) G₀)
    {ℓ : ℕ → ℕ} (hℓ : ℓ ∈ Specs.YeChenExp.Scales.effectiveTimes c U r)
    (hℓq : ∀ᶠ n in Limits.freeFilter U, ℓ n < H.q n) :
    ∀ᶠ n in Limits.freeFilter U, ∀ i ≤ ℓ n, ∀ j ≤ ℓ n, i < j →
      Disjoint (sourceImage c r H n i '' B) (sourceImage c r H n j '' B) := by
  classical
  let _ : (Limits.freeFilter U).NeBot := U.1.neBot
  by_contra h
  have he : ∀ᶠ n in Limits.freeFilter U, ∃ i j v w, i < j ∧ j ≤ ℓ n ∧
      v ∈ B ∧ w ∈ B ∧ sourceImage c r H n i v = sourceImage c r H n j w := by
    filter_upwards [U.1.eventually_not.mpr h] with n hn
    push Not at hn
    obtain ⟨i, _, j, hj, hij, hb⟩ := hn
    obtain ⟨_, ⟨v, hv, rfl⟩, w, hw, heq⟩ := not_disjoint_iff.mp hb
    exact ⟨i, j, v, w, hij, hj, hv, hw, heq.symm⟩
  let P (n : ℕ) (a : ℕ × ℕ × ℂ × ℂ) : Prop :=
    a.1 < a.2.1 ∧ a.2.1 ≤ ℓ n ∧ a.2.2.1 ∈ B ∧ a.2.2.2 ∈ B ∧
    sourceImage c r H n a.1 a.2.2.1 = sourceImage c r H n a.2.1 a.2.2.2
  let a (n : ℕ) : ℕ × ℕ × ℂ × ℂ :=
    if hn : ∃ t, P n t then Classical.choose hn else (0, 0, 0, 0)
  have ha : ∀ᶠ n in Limits.freeFilter U, P n (a n) := by
    filter_upwards [he] with n hn
    have hex : ∃ t, P n t := by
      obtain ⟨i, j, v, w, hh⟩ := hn
      exact ⟨(i, j, v, w), hh⟩
    simpa only [a, dite_eq_left hex] using Classical.choose_spec hex
  let k (n : ℕ) : ℕ := (a n).2.1 - (a n).1
  let v (n : ℕ) : ℂ := (a n).2.2.1
  let w (n : ℕ) : ℂ := (a n).2.2.2
  have hk : k ∈ Specs.YeChenExp.Scales.effectiveTimes c U r :=
    effective_of_eventually_le hℓ (ha.mono fun n hn => (Nat.sub_le ..).trans hn.2.1)
  have hkq : ∀ᶠ n in Limits.freeFilter U, 1 ≤ k n ∧ k n < H.q n := by
    filter_upwards [ha,hℓq] with n hn hnq
    exact ⟨Nat.sub_pos_of_lt hn.1, (Nat.sub_le ..).trans_lt (hn.2.1.trans_lt hnq)⟩
  have hv : ∀ᶠ n in Limits.freeFilter U, v n ∈ K := ha.mono fun _ hn => hBK hn.2.2.1
  have hw : ∀ᶠ n in Limits.freeFilter U, w n ∈ K := ha.mono fun _ hn => hBK hn.2.2.2.1
  obtain ⟨x, hx, hxt⟩ := hK.ultrafilter_le_nhds' (U.1.map v) hv
  obtain ⟨y, hy, hyt⟩ := hK.ultrafilter_le_nhds' (U.1.map w) hw
  have hproj : ∀ᶠ n in Limits.freeFilter U, sourceImage c r H n 0 (v n) =
      sourceImage c r H n (k n) (w n) := by
    filter_upwards [ha,hℓq] with n hn hnq
    exact sourceImage_project_collision hn.1.le (hn.2.1.trans hnq.le)
      (hcap.1.2.2.1.1 n).ne' hn.2.2.2.2
  have ht₀ := sourceImage_tendsto_at_moving_point hzero.2.2.1 hK (hKE.trans hED)
    (sourceImage_holomorphic hcap.1 (fun _ => 0)) hv hx hxt
  have hmatch (G : ℂ → Base.Sphere) (hG : IsSourceImageLimit c U r H k G) :
      D12Complex.sphereFinite (G₀ x) = G y := by
    have ht := sourceImage_tendsto_at_moving_point hG hK (hKE.trans hED)
      (sourceImage_holomorphic hcap.1 k) hw hy hyt
    exact tendsto_nhds_unique ht₀ (ht.congr' (hproj.mono fun _ hn => congrArg _ hn.symm))
  obtain ⟨G, hG, hfin | hinf⟩ := cap_source_image_ultralimit hcap.1 hzero
    (hkq.mono fun _ hn => hn.2)
  · exact cap_projected_collision_impossible locate hcap hdisj hzero hk hkq (hKE hx) (hKE hy)
      (finite_image_limit_cases hG.1 hfin hG)
      (fun J hJ => D12Complex.sphereFinite_injective (hmatch _ hJ)) hED
  · have heq := hmatch G hG
    rw [hinf (hED (hKE hy))] at heq
    exact OnePoint.coe_ne_infty (G₀ x) heq

open private unitDisk_hyperbolic from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic

theorem source_cap_finite_disks_conditional
    (locate : MConstantLocation.source_cap_constant_location_type) :
    MFiniteDisks.source_cap_finite_disks_type := by
  classical
  have hcenter (d : ℝ) (hd : 0 < d) :=
    centered_image_contains_disk (Real.tanh (d / 2))
      (by rw [Real.tanh_eq_sinh_div_cosh]
          exact div_pos (Real.sinh_pos_iff.mpr (half_pos hd)) (Real.cosh_pos _))
      (Real.tanh_lt_one _)
  let κ (d : ℝ) : ℝ :=
    if hd : 0 < d then Classical.choose (hcenter d hd) / 4 else 0
  refine ⟨κ, ?_, ?_⟩
  · intro d hd
    change (0 : ℝ) < (if h : 0 < d then Classical.choose (hcenter d h) / 4 else 0)
    rw [dite_eq_left hd]
    exact div_pos (Classical.choose_spec (hcenter d hd)).1 (by norm_num)
  intro c μ Γ U r m H G₀ hcap ξ₀ hξ₀ s hs hs₁ E huni huniv hdisj
    ξ hξ ρ₀ hρ₀ hρ₀₁ hbound hq
  obtain ⟨ρ₁, hρ₁, hballs⟩ := cap_tail_hyperbolic_balls hξ hρ₀ hρ₀₁
  obtain ⟨a, ha, hbound⟩ := hbound
  let d := Real.artanh (1 / 2)
  have hd : 0 < d := Real.artanh_pos (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1)
  have hξn : ‖ξ‖ = 1 := by
    have hh := hξ.1
    change dist ξ 0 = 1 at hh
    simpa only [dist_zero_right] using hh
  have hzD (ρ : ℝ) (hρ : ρ ∈ Ico ρ₁ 1) : (ρ : ℂ) * ξ ∈ unitDisk := by
    apply mem_ball_zero_iff.mpr
    rw [norm_mul, hξn, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hρ₀.trans_le (hρ₁.1.trans hρ.1))]
    exact hρ.2
  have hzE (ρ : ℝ) (hρ : ρ ∈ Ico ρ₁ 1) : (ρ : ℂ) * ξ ∈ E := by
    apply hballs ρ hρ
    change Specs.YeChenExp.Geometry.hyperbolicDistance unitDisk ((ρ : ℂ) * ξ) ((ρ : ℂ) * ξ) < _
    rw [hyperbolicDistance_unitDisk (hzD ρ hρ) (hzD ρ hρ)]
    simpa [d, DiskPhi, ENNReal.ofReal_pos] using (mul_pos (by norm_num : (0 : ℝ) < 2) hd)
  have hzero : MCap.IsNonconstantEffectiveSourceImageLimit c U r H (fun _ => 0) G₀ := by
    refine ⟨YeChenExp.zero_mem_effectiveTimes c U r,
      hcap.1.2.2.2.1.mono (fun _ hn => hn.1), hcap.2.1.2.1, ?_⟩
    let σ := (ρ₁ + 1) / 2
    have hσ : σ ∈ Ico ρ₁ 1 := ⟨by dsimp [σ]; linarith [hρ₁.2], by dsimp [σ]; linarith [hρ₁.2]⟩
    have hρ : ρ₁ ∈ Ico ρ₁ 1 := ⟨le_rfl, hρ₁.2⟩
    refine ⟨_, hzD ρ₁ hρ, _, hzD σ hσ, fun he => ?_⟩
    have hmul := huni.2 (hzE ρ₁ hρ) (hzE σ hσ) he
    have hξ0 : ξ ≠ 0 := by intro he; simp [he] at hξn
    have heq : (ρ₁ : ℂ) = (σ : ℂ) := mul_right_cancel₀ hξ0 hmul
    have heq' : ρ₁ = σ := Complex.ofReal_injective heq
    dsimp [σ] at heq'
    linarith [hρ₁.2]
  let b := Classical.choose (hcenter d hd)
  obtain ⟨hb, hb₁, hcover⟩ := Classical.choose_spec (hcenter d hd)
  have hκ : κ d = b / 4 := dite_eq_left hd
  refine ⟨ρ₁, hρ₁, a / 2, half_pos ha, d, hd, ?_, ?_⟩
  · exact ⟨a, ha, fun i G hi hiq hG ρ hρ => hbound i G hi hiq hG ρ
      ⟨hρ₁.1.trans hρ.1, hρ.2⟩⟩
  intro ρ hρ z B
  have hz := hzD ρ hρ
  have hlarge : hyperbolicBall unitDisk z (ENNReal.ofReal (2 * d)) ⊆ E := hballs ρ hρ
  have hm (i : ℕ → ℕ) (G : ℂ → ℂ) (hi : i ∈ Specs.YeChenExp.Scales.effectiveTimes c U r)
      (hiq : ∀ᶠ n in Limits.freeFilter U, i n < H.q n)
      (hG : IsSourceImageLimit c U r H i (D12Complex.sphereFinite ∘ G)) :
      2 * (a / 2) ≤ ‖G z‖ := by
    have := hbound i G hi hiq hG ρ ⟨hρ₁.1.trans hρ.1, hρ.2⟩
    linarith
  refine ⟨hlarge, hm, ?_⟩
  intro ℓ hℓ
  have hℓq := eventually_lt_of_effective hℓ hq
  let K := {w | Geometry.hyperbolicDistance unitDisk z w ≤ ENNReal.ofReal d}
  have hK : IsCompact K :=
    (hyperbolicClosedBall_compact (unitDisk_hyperbolic z hz) ENNReal.ofReal_lt_top).1
  have hBK : B ⊆ K := by
    intro w hw
    change Geometry.hyperbolicDistance unitDisk z w < ENNReal.ofReal d at hw
    exact hw.le
  have hKE : K ⊆ E := by
    intro w hw
    apply hlarge
    change Geometry.hyperbolicDistance unitDisk z w ≤ ENNReal.ofReal d at hw
    exact hw.trans_lt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd.le |>.mpr (by linarith))
  filter_upwards [hℓq, hcap.1.2.2.2.1,
    finite_source_modulus_lower_bound hcap.1 hzero (half_pos ha) hz hℓ hℓq hm,
    finite_source_images_disjoint locate hcap hBK hK hKE inter_subset_left
      hdisj hzero hℓ hℓq] with n hnq hn hmod hdis
  refine ⟨hmod, hdis, fun i hi _ hlambda => ?_⟩
  rw [hκ]
  exact comparable_disks_of_bounded_derivative hb hb₁ hcover hz hcap.1.2.1
    hn.2.1 (hi.trans hnq.le) hn.2.2 hlambda

end YeChenExp

theorem _root_.«YeChenExp».«source_cap_finite_disks» : _root_.«Specs».«YeChenExp».«MFiniteDisks».«source_cap_finite_disks_type» :=
  @_root_.«YeChenExp».«source_cap_finite_disks_conditional» (@_root_.«YeChenExp».«source_cap_constant_location»)
