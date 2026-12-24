import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiGrowthEarly
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiLifts
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.Montel
import Mathlib.Analysis.Complex.LocallyUniformLimit
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.UnivalentLimits
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.UnivalentHolomorphicInverse

noncomputable section

namespace YeChenII

open Set Filter Function Metric DiskSpec CoverdefsSpec RatdefsSpec HistorySpec HiLiftsSpec
open GermSpec
open scoped Topology ENNReal

abbrev IsExceptionalHistoryLabel : HiGrowthEarlySpec.IsExceptionalHistoryLabel_type :=
  @HiGrowthEarlySpec.IsExceptionalHistoryLabel

abbrev IsEarlyExceptionalHistoryStep : HiGrowthEarlySpec.IsEarlyExceptionalHistoryStep_type :=
  @HiGrowthEarlySpec.IsEarlyExceptionalHistoryStep

private theorem zero_unitDisk : (0 : ℂ) ∈ DiskSpec.unitDisk := mem_ball_self one_pos

private theorem unitDisk_open : IsOpen DiskSpec.unitDisk := isOpen_ball

private theorem ball_domain {r : ℝ} (hr : 0 < r) : D12Complex.IsDomain (ball (0 : ℂ) r) :=
  ⟨⟨0, mem_ball_self hr⟩, isOpen_ball, (convex_ball _ _).isPreconnected⟩

private theorem diskDiff {g : ℂ → ℂ} (hg : DiskSpec.HolomorphicOn DiskSpec.unitDisk g) :
    DifferentiableOn ℂ g DiskSpec.unitDisk :=
  fun z hz => (hg.2 z hz).differentiableWithinAt

private theorem fixedDisk_subsequence (F : ℕ → ℂ → ℂ)
    (hF : ∀ n, DiskSpec.HolomorphicOn DiskSpec.unitDisk (F n))
    (hm : ∀ n, MapsTo (F n) DiskSpec.unitDisk DiskSpec.unitDisk) (h0 : ∀ n, F n 0 = 0) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧
      DiskSpec.HolomorphicOn DiskSpec.unitDisk g ∧ MapsTo g DiskSpec.unitDisk DiskSpec.unitDisk ∧
      g 0 = 0 ∧ TendstoLocallyUniformlyOn (fun n => F (φ n)) g atTop DiskSpec.unitDisk := by
  have hs := (D12Complex.Ch11.Montel.locallyBounded_iff_finiteNormal DiskSpec.unitDisk
    (range F) unitDisk_open (by rintro _ ⟨n, rfl⟩; exact hF n)).mp
    (by
      intro K _ hK
      refine ⟨1, zero_le_one, ?_⟩
      rintro _ ⟨n, rfl⟩ z hz
      exact (mem_ball_zero_iff.mp (hm n (hK hz))).le)
  obtain ⟨φ, g, hφ, hg, hconv⟩ := hs F (fun n => mem_range_self n)
  have hle (n : ℕ) {z : ℂ} (hz : z ∈ DiskSpec.unitDisk) : ‖F n z‖ ≤ ‖z‖ := by
    have hb : MapsTo (F n) (ball 0 1) (closedBall (F n 0) 1) := by
      rw [h0 n]
      exact (hm n).mono_right ball_subset_closedBall
    simpa only [h0 n, dist_zero_right] using Complex.dist_le_dist_of_mapsTo_ball
      (diskDiff (hF n)) hb hz
  refine ⟨φ, g, hφ, hg, ?_, ?_, hconv⟩
  · intro z hz
    exact mem_ball_zero_iff.mpr ((le_of_tendsto' (hconv.tendsto_at hz).norm
      (fun n => hle (φ n) hz)).trans_lt (mem_ball_zero_iff.mp hz))
  · exact tendsto_nhds_unique (hconv.tendsto_at zero_unitDisk)
      (by simp only [h0]; exact tendsto_const_nhds)

-- Derivative convergence on the closed disk rules out a zero in a limit rotation.
private theorem disk_derivative_gap {R : ℝ} (hR : R < 1) :
    ∃ e ∈ Ioo (0 : ℝ) 1, ∀ g : ℂ → ℂ,
      DiskSpec.HolomorphicOn DiskSpec.unitDisk g →
      MapsTo g DiskSpec.unitDisk DiskSpec.unitDisk → g 0 = 0 →
      ∀ z ∈ closedBall (0 : ℂ) R, deriv g z = 0 → ‖deriv g 0‖ ≤ 1 - e := by
  by_contra! h
  let e (n : ℕ) : ℝ := (1 / ((n : ℝ) + 1)) / 2
  have he (n : ℕ) : e n ∈ Ioo (0 : ℝ) 1 := by
    have hn : (0 : ℝ) ≤ n := by positivity
    refine ⟨by unfold e; positivity, (div_lt_one (by norm_num : (0 : ℝ) < 2)).mpr ?_⟩
    exact (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr (by linarith)
  choose F hF hm h0 z hz hzero hlarge using fun n : ℕ => h (e n) (he n)
  obtain ⟨φ, g, hφ, hg, hgm, hg0, hconv⟩ := fixedDisk_subsequence F hF hm h0
  have hder := hconv.deriv (.of_forall fun n => diskDiff (hF (φ n))) unitDisk_open
  have he0 : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
  have hone : 1 ≤ ‖deriv g 0‖ := by
    simpa using le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.sub (he0.comp hφ.tendsto_atTop) :
        Tendsto (fun n => (1 : ℝ) - e (φ n)) atTop (𝓝 (1 - 0)))
      (hder.tendsto_at zero_unitDisk).norm (fun n => (hlarge (φ n)).le)
  have hsch := diskSchwarzPick g hg hgm 0 zero_unitDisk
  have hsmall : ‖deriv g 0‖ ≤ 1 := by
    have hh := hsch.2
    rw [hg0, SchwarzSpec.diskDensity] at hh
    norm_num at hh
    linarith
  have hrot := (diskAutomorphism_fix_zero g hg0).mp
    (((diskSchwarzPick_eq_iff g hg hgm 0 zero_unitDisk).2).mp (by rw [hg0, le_antisymm hsmall hone, mul_one]))
  obtain ⟨u, hu, heu⟩ := hrot
  have hdiff {z : ℂ} (hz' : z ∈ DiskSpec.unitDisk) : deriv g z = u := by
    have heq : g =ᶠ[𝓝 z] fun w => u * w :=
      eventually_of_mem (unitDisk_open.mem_nhds hz') (fun _ hw => heu hw)
    exact heq.deriv_eq.trans (by simp)
  have hsub : closedBall (0 : ℂ) R ⊆ DiskSpec.unitDisk := closedBall_subset_ball hR
  have huni := (tendstoLocallyUniformlyOn_iff_forall_isCompact unitDisk_open).mp hder _
    hsub (isCompact_closedBall _ _)
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformlyOn_iff.mp huni) 1 one_pos).exists
  have hh := hn (z (φ n)) (hz (φ n))
  change dist (deriv g (z (φ n))) (deriv (F (φ n)) (z (φ n))) < 1 at hh
  rw [hdiff (hsub (hz (φ n))), hzero (φ n), dist_zero_right, hu] at hh
  exact (lt_irrefl _ hh)

-- Local univalence and a vanishing central derivative force the limit to be constant.
private theorem small_values_of_small_derivative {r R a : ℝ}
    (hr : 0 < r) (hr₁ : r < 1) (hR : R < 1) (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ g : ℂ → ℂ, DiskSpec.HolomorphicOn DiskSpec.unitDisk g →
      MapsTo g DiskSpec.unitDisk DiskSpec.unitDisk → g 0 = 0 →
      InjOn g (DiskSpec.disk 0 r) → ∀ z ∈ closedBall (0 : ℂ) R,
        a ≤ ‖g z‖ → b ≤ ‖deriv g 0‖ := by
  by_contra! h
  let b (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  choose F hF hm h0 hinj z hz hlarge hsmall using fun n : ℕ =>
    h (b n) (show 0 < b n by dsimp [b]; positivity)
  obtain ⟨φ, g, hφ, hg, _, hg0, hconv⟩ := fixedDisk_subsequence F hF hm h0
  have hder := hconv.deriv (.of_forall fun n => diskDiff (hF (φ n))) unitDisk_open
  have hb : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hzder : deriv g 0 = 0 := norm_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' (hder.tendsto_at zero_unitDisk).norm
      (hb.comp hφ.tendsto_atTop) (fun n => (hsmall (φ n)).le)) (norm_nonneg _))
  have hrsub : DiskSpec.disk 0 r ⊆ DiskSpec.unitDisk := ball_subset_ball hr₁.le
  have hgR : DiskSpec.HolomorphicOn (DiskSpec.disk 0 r) g :=
    ⟨isOpen_ball, fun z hz' => hg.2 z (hrsub hz')⟩
  have hR0 : (0 : ℂ) ∈ DiskSpec.disk 0 r := mem_ball_self hr
  rcases D12Complex.UnivalentLimits.injective_or_constant (DiskSpec.disk 0 r)
    (fun n => F (φ n)) g (ball_domain hr)
    (fun n => ⟨isOpen_ball, fun z hz' => (hF (φ n)).2 z (hrsub hz')⟩) hgR
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp (hconv.mono hrsub))
    (fun n => hinj (φ n)) with hi | ⟨v, hv⟩
  · exact D12Complex.UnivalentHolomorphicInverse.injective_holomorphic_deriv_ne_zero
      _ g (ball_domain hr) hgR hi 0 hR0 hzder
  have hval : v = 0 := (hv hR0).symm.trans hg0
  subst v
  have hgz : EqOn g (fun _ => 0) DiskSpec.unitDisk :=
    (diskDiff hg).analyticOnNhd unitDisk_open |>.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected zero_unitDisk
      (eventually_of_mem (isOpen_ball.mem_nhds hR0) (fun _ hz' => hv hz'))
  have hsub : closedBall (0 : ℂ) R ⊆ DiskSpec.unitDisk := closedBall_subset_ball hR
  have huni := (tendstoLocallyUniformlyOn_iff_forall_isCompact unitDisk_open).mp hconv _
    hsub (isCompact_closedBall _ _)
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformlyOn_iff.mp huni) a ha).exists
  have hh := hn (z (φ n)) (hz (φ n))
  rw [hgz (hsub (hz (φ n))), dist_zero_left] at hh
  exact (not_lt_of_ge (hlarge (φ n))) hh

open private diskDistance_zero from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Schwarz
open private distance_off_component lift_distance_witness from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric
open private sphere_distance_control diskDistance_zero_upper from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
open private cover_norm_pos from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
open private plane_chain_congr from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiLifts
open private ratDerivZeroIff iterate_holomorphic history_step_value
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios

private theorem bounded_cover_lift {U : Set DiskSpec.S} {x c : DiskSpec.S} {p : ℂ → DiskSpec.S}
    (hp : RadiusSpec.PointedDiskCover (M := .sphere) U x p) {D : ℝ}
    (hD₀ : 0 ≤ D) (hD : hyperbolicDistance U x c ≤ ENNReal.ofReal D) :
    ∃ z ∈ DiskSpec.unitDisk, p z = c ∧ ‖z‖ ≤ Real.tanh (D / 2) := by
  have hc : c ∈ connectedComponentIn U x := by
    by_contra h
    have he := distance_off_component (M := .sphere) U x c h
    change hyperbolicDistance U x c = ⊤ at he
    rw [he] at hD
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hD)
  obtain ⟨z, hzc, hdist⟩ := (lift_distance_witness distance_lift hp ⟨0, zero_unitDisk⟩ hc).1
  change hyperbolicDistance U (p 0) c = ENNReal.ofReal (SchwarzSpec.diskDistance 0 z) at hdist
  rw [hp.2.2] at hdist
  rw [hdist, diskDistance_zero] at hD
  have hz := mem_ball_zero_iff.mp z.property
  have hle := (ENNReal.ofReal_le_ofReal_iff hD₀).mp hD
  refine ⟨z, z.property, hzc, ?_⟩
  apply (Real.artanh_le_artanh_iff ⟨by linarith [norm_nonneg (z : ℂ)], hz⟩
    ⟨(abs_lt.mp (Real.abs_tanh_lt_one _)).1, Real.tanh_lt_one _⟩).mp
  rw [Real.artanh_tanh]
  linarith

private theorem segment_chain {d N : ℕ} {f : RatdefsSpec.Rat d} {U : ℕ → Set DiskSpec.S}
    {h : BackwardHistory f U N} {p : Fin (N + 1) → ℂ → DiskSpec.S} {i j : Fin (N + 1)}
    (hp : ∀ k, RadiusSpec.PointedDiskCover (M := .sphere) (U k.val) (h.mark k) (p k))
    {g : ℂ → ℂ} (hg : IsSegmentLift h p i j g) {z : ℂ} (hz : z ∈ DiskSpec.unitDisk) :
    DiskSpec.planeSphericalDeriv (p j) (g z) * ‖deriv g z‖ =
      DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f (i.val - j.val)) (p i z) *
        DiskSpec.planeSphericalDeriv (p i) z := by
  let T := RatdefsSpec.ratIterate f (i.val - j.val)
  have hT : Holomorphic (M := .sphere) (N := .sphere) univ T :=
    iterate_holomorphic f _
  have hpi := (hp i).2.1.1
  have hpj := (hp j).2.1.1
  have hgi : Holomorphic (M := .plane) (N := .plane) DiskSpec.unitDisk g := hg.1
  have hleft := Germs.derivative_norm_comp hgi hpj hg.2.1 hz
  have hright := Germs.derivative_norm_comp hpi hT (mapsTo_univ _ _) hz
  have he := plane_chain_congr (Germs.holomorphic_comp hgi hpj hg.2.1)
    (Germs.holomorphic_comp hpi hT (mapsTo_univ _ _)) hg.2.2.2 hz
  change DiskSpec.planeSphericalDeriv (p j ∘ g) z =
    DiskSpec.planeSphericalDeriv (p j) (g z) * ‖deriv g z‖ at hleft
  change DiskSpec.planeSphericalDeriv (T ∘ p i) z =
    DiskSpec.sphereSphericalDeriv T (p i z) * DiskSpec.planeSphericalDeriv (p i) z at hright
  exact hleft.symm.trans (he.trans hright)

private theorem segment_chain_zero {d N : ℕ} {f : RatdefsSpec.Rat d}
    {U : ℕ → Set DiskSpec.S} {h : BackwardHistory f U N}
    {p : Fin (N + 1) → ℂ → DiskSpec.S} {i j : Fin (N + 1)}
    (hp : ∀ k, RadiusSpec.PointedDiskCover (M := .sphere) (U k.val) (h.mark k) (p k))
    {g : ℂ → ℂ} (hg : IsSegmentLift h p i j g) :
    HistorySpec.historyRadius h j * ‖deriv g 0‖ =
      HistorySpec.historyRadius h i *
        DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f (i.val - j.val)) (h.mark i) := by
  have he := segment_chain hp hg zero_unitDisk
  have hrad (k) : HistorySpec.historyRadius h k = DiskSpec.planeSphericalDeriv (p k) 0 :=
    (pointedDiskCover_radius (hp k)).1
  rw [hg.2.2.1, ← hrad j, ← hrad i,
    (hp i).2.2, mul_comm (DiskSpec.sphereSphericalDeriv _ _)] at he
  exact he

theorem historyExceptionalLoss : HiGrowthEarlySpec.historyExceptionalLoss_type := by
  intro D hD
  obtain ⟨e, he, hgap⟩ := disk_derivative_gap (Real.tanh_lt_one (D / 2))
  refine ⟨e, he, ?_⟩
  intro d f F hF η ε hη hε
  obtain ⟨_, _, hlifts⟩ := historyDiskLifts f F hF η ε hη hε
  obtain ⟨_, _, hratio⟩ := historyWidthRatios f F hF η ε hη hε
  intro N U h hU m s hc i c hex
  obtain ⟨p, hp, hg⟩ := hlifts h hU m s hc
  have hp' (k : Fin (N + 1)) : RadiusSpec.PointedDiskCover (M := .sphere)
      (U k.val) (h.mark k) (p k) := (hp k).1
  obtain ⟨g, hgl, _, _⟩ := hg i.succ i.castSucc (by simp [Fin.le_iff_val_le_val])
  obtain ⟨z, hz, hzc, hzR⟩ := bounded_cover_lift (hp' i.succ) hD hex.2
  have hiter : i.succ.val - i.castSucc.val = 1 := by simp
  have hchain := segment_chain hp' hgl hz
  rw [hiter, hzc] at hchain
  change _ = DiskSpec.sphereSphericalDeriv f.val c.val * _ at hchain
  rw [(ratDerivZeroIff f c.val).2 c.property, zero_mul] at hchain
  have hpos := cover_norm_pos (hp' i.castSucc).2.1 (hgl.2.1 hz)
  have hzero : deriv g z = 0 :=
    norm_eq_zero.mp ((mul_eq_zero.mp hchain).resolve_left hpos.ne')
  have hloss := hgap g hgl.1 hgl.2.1 hgl.2.2.1 z (mem_closedBall_zero_iff.mpr hzR) hzero
  have hscale := segment_chain_zero hp' hgl
  rw [hiter] at hscale
  change HistorySpec.historyRadius h i.castSucc * ‖deriv g 0‖ =
    HistorySpec.historyRadius h i.succ * DiskSpec.sphereSphericalDeriv f.val (h.mark i.succ) at hscale
  have hf : Holomorphic (M := .sphere) (N := .sphere) univ f.val := rat_holomorphic f
  have hd := Germs.derivative_norm_comp hf (iterate_holomorphic f i.val)
    (mapsTo_univ _ _) (mem_univ (h.mark i.succ))
  change DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f (i.val + 1)) (h.mark i.succ) =
    DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f i.val) (f.val (h.mark i.succ)) *
      DiskSpec.sphereSphericalDeriv f.val (h.mark i.succ) at hd
  rw [history_step_value h i] at hd
  have hw : HistorySpec.historyWidth h i.succ = ‖deriv g 0‖ * HistorySpec.historyWidth h i.castSucc := by
    change HistorySpec.historyRadius h i.succ * DiskSpec.sphereSphericalDeriv (RatdefsSpec.ratIterate f (i.val + 1))
      (h.mark i.succ) = ‖deriv g 0‖ * (HistorySpec.historyRadius h i.castSucc * _)
    rw [hd, Fin.val_castSucc]
    linear_combination (DiskSpec.sphereSphericalDeriv
      (RatdefsSpec.ratIterate f i.val) (h.mark i.castSucc)) * (-hscale)
  rw [hw, mul_div_cancel_right₀ _ ((hratio h hU m s hc).1 i.castSucc).ne']
  exact hloss

theorem historyEarlyExceptionalWidth : HiGrowthEarlySpec.historyEarlyExceptionalWidth_type := by
  intro d f F hF η ε D hη hε hD
  obtain ⟨r, hr, hlifts⟩ := historyDiskLifts f F hF η ε hη hε
  obtain ⟨_, l, B, hl, hB, hcmp⟩ := hF
  let a : ℝ := min (1 / 2) (l / 4 * Real.log (1 + η / (2 * B)))
  have ha : 0 < a := lt_min (by norm_num) (mul_pos (by positivity)
    (Real.log_pos (by linarith [div_pos hη (show 0 < 2 * B by positivity)])))
  obtain ⟨b, hb, hsmall⟩ := small_values_of_small_derivative hr.1 hr.2
    (Real.tanh_lt_one (D / 2)) ha
  refine ⟨b, hb, ?_⟩
  intro N U h hU m s hc i hi
  obtain ⟨c, hex, hearly⟩ := hi
  obtain ⟨p, hp, hg⟩ := hlifts h hU m s hc
  have hp' (k : Fin (N + 1)) : RadiusSpec.PointedDiskCover (M := .sphere)
      (U k.val) (h.mark k) (p k) := (hp k).1
  obtain ⟨g, hgl, hgu, _⟩ := hg i.succ 0 (Fin.zero_le _)
  obtain ⟨z, hz, hzc, hzR⟩ := bounded_cover_lift (hp' i.succ) hD hex.2
  have harrow : a ≤ ‖g z‖ := by
    by_contra! hlt
    have hz' := hgl.2.1 hz
    have hbase := hcmp (U 0) (hU (mem_range_self 0))
    have hρ := (pointedDiskCover_radius (hp' 0)).2
    have hd := sphere_distance_control hl (fun y hy => ((hbase.2 y hy).1)) (hp' 0) hz'
    have hcomm := hgl.2.2.2 hz
    change p 0 (g z) = RatdefsSpec.ratIterate f (i.succ.val - 0) (p i.succ z) at hcomm
    rw [Nat.sub_zero, hzc] at hcomm
    rw [hcomm] at hd
    have hpos : 1 < 1 + η / (2 * B) := by linarith [div_pos hη (show 0 < 2 * B by positivity)]
    have ht := diskDistance_zero_upper (hlt.le.trans (min_le_left _ _))
    have he : Real.exp (SchwarzSpec.diskDistance 0 (g z) / l) - 1 ≤ η / (2 * B) := by
      have ht' := (ht.trans (mul_le_mul_of_nonneg_left
        (hlt.le.trans (min_le_right (1 / 2) _)) (by norm_num : (0 : ℝ) ≤ 4)))
      have hh : SchwarzSpec.diskDistance 0 (g z) / l ≤ Real.log (1 + η / (2 * B)) := by
        apply (div_le_iff₀ hl).mpr
        convert ht' using 1; ring
      have hh' := Real.exp_le_exp.mpr hh
      rw [Real.exp_log (zero_lt_one.trans hpos)] at hh'
      linarith
    have hboundary := (hbase.2 (h.mark 0) (h.mem_level 0)).2
    have hnon : 0 ≤ boundaryDistance (U 0) (h.mark 0) :=
      (mul_pos hl hρ).le.trans (hbase.2 _ (h.mem_level 0)).1
    have hup := hd.trans ((mul_le_mul_of_nonneg_left he hnon).trans
      (mul_le_mul_of_nonneg_right hboundary (by positivity)))
    have hlow := ((hc.2.2 i.succ (by simp) c).1 hearly)
    change _ ≤ DiskSpec.sphericalDist (RatdefsSpec.ratIterate f i.succ.val c.val) (h.mark 0) at hlow
    change 0 < HistorySpec.historyRadius h 0 at hρ
    have hcalc : B * HistorySpec.historyRadius h 0 * (η / (2 * B)) = η * HistorySpec.historyRadius h 0 / 2 := by
      field_simp [hB.ne']
    change _ ≤ B * HistorySpec.historyRadius h 0 * (η / (2 * B)) at hup
    rw [hcalc] at hup
    linarith [mul_pos hη hρ]
  have hb' := hsmall g hgl.1 hgl.2.1 hgl.2.2.1 hgu.2 z (mem_closedBall_zero_iff.mpr hzR) harrow
  have hw := segment_chain_zero hp' hgl
  change HistorySpec.historyRadius h 0 * ‖deriv g 0‖ = HistorySpec.historyWidth h i.succ at hw
  rw [← hw, mul_comm b]
  exact mul_le_mul_of_nonneg_left hb' (pointedDiskCover_radius (hp' 0)).2.le

theorem historyEarlyExceptionalCount : HiGrowthEarlySpec.historyEarlyExceptionalCount_type := by
  classical
  intro d f F hF η ε D hη hε hD
  obtain ⟨e, he, hloss⟩ := historyExceptionalLoss D hD
  obtain ⟨b, hb, hearly⟩ := historyEarlyExceptionalWidth f F hF η ε D hη hε hD
  obtain ⟨β, hβ, hratio⟩ := historyWidthRatios f F hF η ε hη hε
  let q := 1 - e
  have hq : q ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr he.2, sub_lt_self _ he.1⟩
  obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).eventually
    (gt_mem_nhds hb)).exists
  change q ^ K < b at hK
  refine ⟨K, ?_⟩
  intro N U h hU m s hc
  obtain ⟨hpos, hratio'⟩ := hratio h hU m s hc
  have hρ : 0 < HistorySpec.historyRadius h 0 := historyWidth_zero h ▸ hpos 0
  -- Each completed early exceptional step contributes one factor of q.
  let E (j : Fin (N + 1)) : Finset (Fin N) :=
    Finset.univ.filter (fun i => i.val < j.val ∧ IsEarlyExceptionalHistoryStep h D m i)
  have hbound (j : Fin (N + 1)) :
      HistorySpec.historyWidth h j ≤ q ^ (E j).card * HistorySpec.historyRadius h 0 ∧ (E j).card ≤ K := by
    refine Fin.induction ?_ ?_ j
    · have hE : E 0 = ∅ := by ext i; simp [E]
      rw [historyWidth_zero h]
      simp [hE]
    intro i ih
    have hmono : HistorySpec.historyWidth h i.succ ≤ HistorySpec.historyWidth h i.castSucc :=
      (div_le_one (hpos i.castSucc)).mp (hratio' i).2
    by_cases hi : IsEarlyExceptionalHistoryStep h D m i
    · have hE : E i.succ = insert i (E i.castSucc) := by
        ext j
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ,
          Finset.mem_insert, Fin.val_castSucc]
        constructor
        · rintro ⟨hj, he'⟩
          by_cases hji : j = i
          · exact Or.inl hji
          · refine Or.inr ⟨?_, he'⟩
            have := fun hval : j.val = i.val => hji (Fin.ext hval)
            omega
        · rintro (rfl | ⟨hj, he'⟩)
          · exact ⟨by omega, hi⟩
          · exact ⟨by omega, he'⟩
      have hin : i ∉ E i.castSucc := by simp [E]
      have hcard : (E i.succ).card = (E i.castSucc).card + 1 := by
        rw [hE, Finset.card_insert_of_notMem hin]
      have hwidthLow := hearly h hU m s hc i hi
      obtain ⟨c, hce, _⟩ := hi
      have hstep := (div_le_iff₀ (hpos i.castSucc)).mp (hloss f F hF η ε hη hε h hU m s hc i c hce)
      have hwidth : HistorySpec.historyWidth h i.succ ≤ q ^ (E i.succ).card * HistorySpec.historyRadius h 0 := by
        calc
          _ ≤ q * HistorySpec.historyWidth h i.castSucc := hstep
          _ ≤ q * (q ^ (E i.castSucc).card * HistorySpec.historyRadius h 0) :=
            mul_le_mul_of_nonneg_left ih.1 hq.1.le
          _ = _ := by rw [hcard, pow_succ]; ring
      refine ⟨hwidth, ?_⟩
      by_contra! hn
      have hp : q ^ (E i.succ).card ≤ q ^ K :=
        pow_le_pow_of_le_one hq.1.le hq.2.le hn.le
      have hlt := mul_lt_mul_of_pos_right (hp.trans_lt hK) hρ
      exact (not_lt_of_ge hwidthLow) (hwidth.trans_lt hlt)
    · have hE : E i.succ = E i.castSucc := by
        ext j
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_castSucc]
        constructor
        · rintro ⟨hj, he'⟩
          have hne : j.val ≠ i.val := fun hval => hi (Fin.ext hval ▸ he')
          exact ⟨by omega, he'⟩
        · exact fun ⟨hj, he'⟩ => ⟨by omega, he'⟩
      rw [hE]
      exact ⟨hmono.trans ih.1, ih.2⟩
  have hcard := (hbound (Fin.last N)).2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  convert hcard using 1
  congr 1
  ext i
  simp [E]

end YeChenII
