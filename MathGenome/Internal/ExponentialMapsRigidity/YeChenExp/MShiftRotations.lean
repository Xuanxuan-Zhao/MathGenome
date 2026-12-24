import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MShiftRotations
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NoTrapping
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MVanishingData

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MShiftPair
noncomputable section

open Filter Set Metric Function D12Complex
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp.MShiftRotations
open private rotation_pair pair_comp pair_symm from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private lagPoint_mem lagComponent from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
open private lagPiece_mapsTo_iterate from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep
open private iterate_lagPoint from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef
open private disk_simplyConnected plane_cover_of_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private distance_lt_top_mem_component from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic


private theorem disk_zero : (0 : ℂ) ∈ 𝔻 := mem_ball_self (by norm_num)
private theorem disk_domain : IsDomain 𝔻 :=
  ⟨⟨0, disk_zero⟩, isOpen_ball, isPreconnected_ball⟩

private theorem compact_point_limit {l : Filter ℕ} {A : Set ℂ} {g : ℕ → ℂ → ℂ}
    {G : ℂ → ℂ} (h : Specs.YeChenExp.Limits.CompactConvergesOn l (fun _ => A) A g G)
    {z : ℂ} (hz : z ∈ A) : Tendsto (fun n => g n z) l (𝓝 (G z)) :=
  ((h isCompact_singleton (singleton_subset_iff.mpr hz)).2.tendsto_at
    (mem_singleton z))

private theorem centered_disk_limit (U : FreeUltrafilter) (g : ℕ → ℂ → ℂ)
    (hh : ∀ᶠ n in freeFilter U, HolomorphicOn 𝔻 (g n))
    (hm : ∀ᶠ n in freeFilter U, MapsTo (g n) 𝔻 𝔻)
    (h₀ : Tendsto (fun n => g n 0) (freeFilter U) (𝓝 0)) :
    ∃ G, Specs.YeChenExp.Limits.HolomorphicConvergesOn (freeFilter U) (fun _ => 𝔻) 𝔻 g G ∧
      MapsTo G 𝔻 𝔻 ∧ G 0 = 0 := by
  have : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨S, hS⟩ := spherical_ultralimit_of_bounded U (fun _ => 𝔻) 𝔻 g disk_domain hh
    (fun K _ hK => ⟨1, hm.mono fun n hn =>
      ⟨hK, fun z hz => (mem_ball_zero_iff.mp (hn (hK hz))).le⟩⟩)
  rcases finite_spherical_ultralimit U (fun _ => 𝔻) 𝔻 g S disk_domain hh hS with h | h
  · obtain ⟨_, hG⟩ := h
    let H := scalarFinitePart S
    have hz₀ : H 0 = 0 := tendsto_nhds_unique (compact_point_limit hG.2.2 disk_zero) h₀
    refine ⟨H, hG, ?_, hz₀⟩
    intro z hz
    have hgz := compact_point_limit hG.2.2 hz
    have hden : Tendsto (fun n => 1 - star (g n 0) * g n z) (freeFilter U) (𝓝 1) := by
      have hs : Tendsto (fun n => star (g n 0)) (freeFilter U) (𝓝 (star (0 : ℂ))) :=
        continuous_star.continuousAt.tendsto.comp h₀
      simpa using tendsto_const_nhds.sub (hs.mul hgz)
    have hv : Tendsto (fun n => (g n z - g n 0) / (1 - star (g n 0) * g n z))
        (freeFilter U) (𝓝 (H z)) := by
      change Tendsto ((fun n => g n z - g n 0) / (fun n => 1 - star (g n 0) * g n z))
        (freeFilter U) (𝓝 (H z))
      simpa only [sub_zero, div_one] using (hgz.sub h₀).div hden one_ne_zero
    have hle : ‖H z‖ ≤ ‖z‖ := le_of_tendsto hv.norm <| by
      filter_upwards [hh, hm] with n hn hmn
      simpa using SchwarzPick.value_le (g n) hn hmn 0 disk_zero z hz
    exact mem_ball_zero_iff.mpr (hle.trans_lt (mem_ball_zero_iff.mp hz))
  · have he := (hS {0} isCompact_singleton (singleton_subset_iff.mpr disk_zero)).2
      (1 / 2) (by norm_num)
    obtain ⟨n, hn, hmap⟩ := (he.and hm).exists
    have hsmall := hn 0 (mem_singleton 0)
    change Chordal.chordal (S 0) (sphereFinite (g n 0)) < 1 / 2 at hsmall
    rw [h disk_zero, Chordal.chordal_comm] at hsmall
    have hgn := mem_ball_zero_iff.mp (hmap disk_zero)
    have hsq := Chordal.chordal_finite_infty_sq (g n 0)
    rw [Complex.normSq_eq_norm_sq] at hsq
    have hb : (1 : ℝ) / 2 ≤ 1 / (1 + ‖g n 0‖ ^ 2) := by
      apply (le_div_iff₀ (by positivity)).2
      nlinarith [norm_nonneg (g n 0)]
    have hnn := Chordal.chordal_nonneg (sphereFinite (g n 0)) sphereInfty
    exfalso
    nlinarith [mul_nonneg hnn (le_of_lt (show 0 < 1 / 2 -
      Chordal.chordal (sphereFinite (g n 0)) sphereInfty by linarith))]

private theorem rotation_limit_of_deriv (U : FreeUltrafilter) {g : ℕ → ℂ → ℂ}
    (hh : ∀ᶠ n in freeFilter U, HolomorphicOn 𝔻 (g n))
    (hm : ∀ᶠ n in freeFilter U, MapsTo (g n) 𝔻 𝔻)
    (h₀ : Tendsto (fun n => g n 0) (freeFilter U) (𝓝 0))
    (hd : Tendsto (fun n => ‖deriv (g n) 0‖) (freeFilter U) (𝓝 1)) :
    ∃ ω : ℂ, ‖ω‖ = 1 ∧
      Specs.YeChenExp.Limits.HolomorphicConvergesOn (freeFilter U) (fun _ => 𝔻) 𝔻
        g (fun z => ω * z) := by
  have : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨G, hG, hmap, hzero⟩ := centered_disk_limit U g hh hm h₀
  have hderiv := compact_point_limit
    (iteratedDeriv_compactConvergesOn (freeFilter U) (fun _ => 𝔻) 𝔻 g G hG 1) disk_zero
  simp only [iteratedDeriv_one] at hderiv
  have hnorm := tendsto_nhds_unique hderiv.norm hd
  obtain ⟨ω, hω, heq⟩ := Schwarz.rotation_of_norm_deriv_eq_one G hG.1 hmap hzero hnorm
  refine ⟨ω, hω, ⟨isOpen_ball, fun z _ => differentiableAt_id.const_mul _⟩,
    hh, fun K hK hsub => ⟨Eventually.of_forall (fun _ => hsub), ?_⟩⟩
  exact (hG.2.2 hK hsub).2.congr_right fun z hz => heq z (hsub hz)


private theorem compact_disk_covered_by_rotation_limit {l : Filter ℕ} [l.NeBot]
    {I : ℕ → ℂ → ℂ} {ω : ℂ} (hω : ‖ω‖ = 1)
    (hI : Specs.YeChenExp.Limits.HolomorphicConvergesOn l (fun _ => 𝔻) 𝔻 I
      (fun z => ω * z)) {R ρ : ℝ} (hRρ : R < ρ) (hρ : ρ < 1) :
    ∀ᶠ n in l, closedBall 0 R ⊆ I n '' ball 0 ρ := by
  have hnz : ω ≠ 0 := by aesop (add simp [norm_eq_zero])
  have hinj : InjOn (fun z : ℂ => ω * z) 𝔻 :=
    fun _ _ _ _ h => mul_left_cancel₀ hnz h
  obtain ⟨V, g, G, _, _, hpair, hpairN, hG, _⟩ :=
    inverseOnCompacta l (fun _ => 𝔻) 𝔻 I (fun z => ω * z) hI hinj
  have htarget : closedBall (0 : ℂ) R ⊆ (fun z => ω * z) '' 𝔻 := by
    intro z hz
    refine ⟨ω⁻¹ * z, mem_ball_zero_iff.mpr ?_, by simp only [← mul_assoc, mul_inv_cancel₀ hnz, one_mul]⟩
    rw [norm_mul, norm_inv, hω, inv_one, one_mul]
    exact (mem_closedBall_zero_iff.mp hz).trans_lt (hRρ.trans hρ)
  obtain ⟨hdom, hconv⟩ := hG.2.2 (isCompact_closedBall 0 R) htarget
  filter_upwards [hdom, hpairN,
    Metric.tendstoUniformlyOn_iff.mp hconv (ρ - R) (sub_pos.mpr hRρ)] with n hn hp hc
  intro z hz
  have hgn : ‖g z‖ = ‖z‖ := by
    have he : ω * g z = z := hpair.2.2.2.2.2 (htarget hz)
    calc
      ‖g z‖ = ‖ω * g z‖ := by rw [norm_mul, hω, one_mul]
      _ = ‖z‖ := congrArg norm he
  refine ⟨G n z, mem_ball_zero_iff.mpr ?_, hp.2.2.2.2.2 (hn hz)⟩
  have hc' := hc z hz
  rw [dist_eq_norm, norm_sub_rev] at hc'
  calc
    ‖G n z‖ ≤ ‖G n z - g z‖ + ‖g z‖ := norm_le_norm_sub_add _ _
    _ < ρ := by rw [hgn]; linarith [mem_closedBall_zero_iff.mp hz]

private theorem return_rotation_limit (U : FreeUltrafilter) {c : Specs.YeChenExp.Exp.Parameter} {T : ℕ → ℕ}
    {χ ψ : ℕ → ℂ → ℂ} {V : ℕ → Set ℂ} {I P : ℕ → ℂ → ℂ} {ω : ℂ}
    (hc : ¬ Specs.YeChenExp.Exp.Hyperbolic c) (hω : ‖ω‖ = 1)
    (hI : Specs.YeChenExp.Limits.HolomorphicConvergesOn (freeFilter U) (fun _ => 𝔻) 𝔻 I
      (fun z => ω * z))
    (hh : ∀ᶠ n in freeFilter U, HolomorphicOn 𝔻 (P n))
    (hm : ∀ᶠ n in freeFilter U, MapsTo (P n) 𝔻 𝔻)
    (hcharts : ∀ᶠ n in freeFilter U,
      0 < T n ∧ Specs.YeChenExp.Base.UnivalentOn 𝔻 (χ n) ∧ InjOn (ψ n) (V n) ∧
      MapsTo (χ n) 𝔻 (V n) ∧ MapsTo (((Specs.YeChenExp.Exp.f c)^[T n]) ∘ χ n) 𝔻 (V n) ∧
      I n = ψ n ∘ χ n ∧ P n = ψ n ∘ ((Specs.YeChenExp.Exp.f c)^[T n]) ∘ χ n ∧ P n 0 = 0) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧
      Specs.YeChenExp.Limits.HolomorphicConvergesOn (freeFilter U) (fun _ => 𝔻) 𝔻 P
        (fun z => θ * z) := by
  have : (freeFilter U).NeBot := U.1.neBot
  have h₀ : Tendsto (fun n => P n 0) (freeFilter U) (𝓝 0) :=
    tendsto_const_nhds.congr' (hcharts.mono fun _ h => h.2.2.2.2.2.2.2.symm)
  obtain ⟨Q, hQ, hmap, hzero⟩ := centered_disk_limit U P hh hm h₀
  have hrot : ∃ θ : ℂ, ‖θ‖ = 1 ∧ EqOn Q (fun z => θ * z) 𝔻 := by
    by_contra hnone
    let ρ : ℝ := 1 / 2
    have hρ : 0 < ρ := by norm_num [ρ]
    have hρ₁ : ρ < 1 := by norm_num [ρ]
    have hsub : closedBall (0 : ℂ) ρ ⊆ 𝔻 := closedBall_subset_ball hρ₁
    have hstrict (z : ℂ) (hz : z ∈ closedBall 0 ρ) : ‖Q z‖ < ρ := by
      by_cases h : z = 0
      · simpa [h, hzero] using hρ
      have hn := Schwarz.norm_le_norm Q hQ.1 hmap hzero z (hsub hz)
      have hne : ‖Q z‖ ≠ ‖z‖ := fun he =>
        hnone (Schwarz.rotation_of_norm_eq Q hQ.1 hmap hzero z (hsub hz) h he)
      exact (lt_of_le_of_ne hn hne).trans_le (mem_closedBall_zero_iff.mp hz)
    obtain ⟨z, hz, hmax⟩ := (isCompact_closedBall (0 : ℂ) ρ).exists_isMaxOn
      ⟨0, mem_closedBall_self hρ.le⟩
      (fun w hw => ((hQ.1.2 w (hsub hw)).continuousAt.norm).continuousWithinAt)
    let R := (‖Q z‖ + ρ) / 2
    have hz' := hstrict z hz
    have hRρ : R < ρ := by
      apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      calc ‖Q z‖ + ρ < ρ + ρ := add_lt_add_left hz' _
        _ = ρ * 2 := by ring
    have hRz : ‖Q z‖ < R := by
      apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
      calc ‖Q z‖ * 2 = ‖Q z‖ + ‖Q z‖ := by ring
        _ < ‖Q z‖ + ρ := add_lt_add_right hz' _
    have hsmall : ∀ᶠ n in freeFilter U, MapsTo (P n) (closedBall 0 ρ) (closedBall 0 R) := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp
        (hQ.2.2 (isCompact_closedBall 0 ρ) hsub).2 (R - ‖Q z‖) (sub_pos.mpr hRz)] with n hn
      intro w hw
      have hclose := hn w hw
      rw [dist_eq_norm, norm_sub_rev] at hclose
      have hbound : ‖Q w‖ ≤ ‖Q z‖ := hmax hw
      exact mem_closedBall_zero_iff.mpr ((norm_le_norm_sub_add (P n w) (Q w)).trans
        (by linarith))
    have hbad : ∀ᶠ n in freeFilter U, False := by
      filter_upwards [hcharts, hsmall, compact_disk_covered_by_rotation_limit hω hI hRρ hρ₁]
        with n hn hp hi
      obtain ⟨hT, hχ, hψ, hχV, hPV, hIeq, hPeq, _⟩ := hn
      apply no_trapping_chart_disk hc hT hρ hsub hχ
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨v, hv, he⟩ := hi (hp hw)
      refine ⟨v, hv, hψ (hχV (hsub (ball_subset_closedBall hv))) (hPV (hsub hw)) ?_⟩
      simpa only [hIeq, hPeq, comp_apply] using he
    exact hbad.exists.elim (fun _ h => h)
  obtain ⟨θ, hθ, heq⟩ := hrot
  refine ⟨θ, hθ, ⟨isOpen_ball, fun z _ => differentiableAt_id.const_mul _⟩,
    hh, fun K hK hsub => ⟨Eventually.of_forall (fun _ => hsub), ?_⟩⟩
  exact (hQ.2.2 hK hsub).2.congr_right fun z hz => heq (hsub hz)


private theorem marked_lag_chart {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ}
    (hb : PuzzleBoundary c Γ) (hadm : PuzzleAdmissible c Γ x q m)
    (hi : i < q) (hactive : PuzzleActive c Γ x q m i) :
    ∃ χ ψ : ℂ → ℂ, IsLagRiemannPair c Γ x q m i χ ψ ∧
      ψ 0 = (Real.exp (-(lagHeight c Γ x q m i).toReal) : ℂ) := by
  let V := lagPiece c Γ x q m i
  let y := lagPoint c x q i
  have hy : y ∈ V := lagPoint_mem hadm hi.le
  have hzero : (0 : ℂ) ∈ V := hactive.2
  have hyne : y ≠ 0 := iterate_ne_zero hb.1 (Nat.sub_pos_of_lt hi) x
  obtain ⟨hR, hconn⟩ := lagComponent hb hadm hi.le hy
  obtain ⟨hR₀, hconn₀⟩ := lagComponent hb hadm hi.le hzero
  let χ := (normalizedRiemannPair V y).1
  let ψ := (normalizedRiemannPair V y).2
  obtain ⟨_, hp, hχ, _⟩ := normalized_riemann_pair hR
  have hp' : BiholomorphicPair 𝔻 V χ ψ := by
    change BiholomorphicPair 𝔻 (lagPiece c Γ x q m i) χ ψ
    rw [← hconn]
    exact hp
  have hψnz : ψ 0 ≠ 0 := by
    intro he
    exact hyne (by calc
      y = χ 0 := hχ.symm
      _ = χ (ψ 0) := congrArg χ he.symm
      _ = 0 := hp'.2.2.2.2.2 hzero)
  have hh : (lagHeight c Γ x q m i).toReal = -Real.log ‖ψ 0‖ := by
    change Specs.YeChenExp.Green.planeGreen (lagPiece c Γ x q m i) 0 y = _
    rw [planeGreen_symm hR₀ (by rw [hconn₀]; exact hy)]
    exact planeGreen_eq_riemann hR hp hχ (by rw [hconn]; exact hzero) (Ne.symm hyne)
  let w := ψ 0 / (‖ψ 0‖ : ℂ)
  have hnorm : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hψnz)]
  have hRpair := pair_comp hp' (rotation_pair hnorm)
  refine ⟨χ ∘ (fun z => w * z), (fun z => w⁻¹ * z) ∘ ψ, ⟨hRpair, ?_⟩, ?_⟩
  · simpa [Function.comp_apply] using hχ
  · rw [hh, neg_neg, Real.exp_log (norm_pos_iff.mpr hψnz)]
    change w⁻¹ * ψ 0 = (‖ψ 0‖ : ℂ)
    have hw : w ≠ 0 := by intro he; simp [he] at hnorm
    have hn : (‖ψ 0‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hψnz
    apply (inv_mul_eq_iff_eq_mul₀ hw).2
    exact (div_mul_cancel₀ _ hn).symm

private theorem chart_mark_norm_lt {V : Set ℂ} {y z : ℂ} {χ ψ : ℂ → ℂ}
    (hp : BiholomorphicPair 𝔻 V χ ψ) (hconn : connectedComponentIn V y = V)
    (hχ : χ 0 = y) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ < 1)
    (hd : hyperbolicDistance V y z < ENNReal.ofReal (2 * Real.artanh δ)) :
    ‖ψ z‖ < δ := by
  have hcover : PointedDiskCover planeCharts (connectedComponentIn V y) y χ :=
    ⟨plane_cover_of_pair (hconn.symm ▸ hp), hχ⟩
  have hball := hyperbolicBall_image hp.2.1.1 hcover (ENNReal.ofReal (2 * Real.artanh δ))
  have hz : z ∈ Specs.YeChenExp.Geometry.hyperbolicBall V y (ENNReal.ofReal (2 * Real.artanh δ)) := hd
  rw [hball] at hz
  obtain ⟨v, hv, rfl⟩ := hz
  change Specs.YeChenExp.Geometry.hyperbolicDistance 𝔻 0 v < _ at hv
  -- A finite hyperbolic ball stays in the component of its center.
  have hvD : v ∈ 𝔻 := by
    have hfin : hyperbolicDistance 𝔻 0 v < ⊤ := hv.trans_le le_top
    exact connectedComponentIn_subset 𝔻 0 (distance_lt_top_mem_component hfin)
  rw [hyperbolicDistance_unitDisk disk_zero hvD] at hv
  simp only [D12Complex.DiskPhi, sub_zero, star_zero, zero_mul, div_one] at hv
  rw [hp.2.2.2.2.1 hvD]
  have hv₁ := mem_ball_zero_iff.mp hvD
  have hδa := Real.artanh_pos ⟨hδ, hδ₁⟩
  have hlt := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hv
  exact (Real.artanh_lt_artanh_iff ⟨by linarith [norm_nonneg v], hv₁⟩
    ⟨by linarith, hδ₁⟩).1 (by linarith)

private theorem inclusion_chart_deriv {A B : Set ℂ} {y : ℂ}
    {χ ψa ψb χb : ℂ → ℂ} (ha : BiholomorphicPair 𝔻 A χ ψa)
    (hb : BiholomorphicPair 𝔻 B χb ψb) (hχ : χ 0 = y)
    (hyA : IsRiemannComponent A y) (hyB : IsRiemannComponent B y)
    (hAc : connectedComponentIn A y = A) (hBc : connectedComponentIn B y = B)
    (hy : y ∈ B) :
    ‖deriv (ψb ∘ χ) 0‖ =
      (1 - ‖ψb y‖ ^ 2) * (conformalRadius A y / conformalRadius B y) := by
  have hz := hb.2.2.2.1 hy
  have hDiskProper : 𝔻 ≠ univ := by
    intro h
    have hOne : (1 : ℂ) ∈ 𝔻 := h ▸ mem_univ _
    have := mem_ball_zero_iff.mp hOne
    simp at this
  have hD : IsRiemannComponent 𝔻 (ψb y) :=
    isRiemannComponent_of_domain isOpen_ball disk_simplyConnected hDiskProper hz
  have hDc := disk_simplyConnected.isPathConnected.isConnected.isPreconnected.connectedComponentIn hz
  have hcov := conformalRadius_covariance hyB hD
    (f := ψb) ⟨χb, by
      rw [hBc, hDc]
      exact pair_symm hb⟩
  rw [conformalRadius_unitDisk hz] at hcov
  have hrad := conformalRadius_eq_norm_deriv hyA (hAc.symm ▸ ha) hχ
  have hpos := conformalRadius_pos hyB
  change ‖deriv (ψb ∘ χ) 0‖ = (1 - ‖ψb y‖ ^ 2) *
    (Specs.YeChenExp.Geometry.conformalRadius A y / Specs.YeChenExp.Geometry.conformalRadius B y)
  rw [deriv_comp 0 (hb.2.1.2 _ (hχ.symm ▸ hy)) (ha.1.2 _ disk_zero), norm_mul, hχ,
    ← hrad, hcov]
  field_simp [hpos.ne']

/-- Construct the two marked chart limits from the middle-third selection. -/
theorem vanishing_width_shift_rotations_conditional
    (hpair : Specs.YeChenExp.MShiftPair.vanishing_width_shift_pair_type) :
    vanishing_width_shift_rotations_type := by
  classical
  intro c μ Γ U r m x q ζ hH
  obtain ⟨ε, w, C, hε, hw, hC, a, b, T, l, h, s, η, hthird, _, hη, hselect, hdist, hrad⟩ :=
    hpair c μ Γ U r m x q ζ hH
  let F := freeFilter U
  have : F.NeBot := U.1.neBot
  let y := fun n => lagPoint c (x n) (q n)
  let V := fun n => lagPiece c Γ (x n) (q n) m
  let t := fun n => s n - T n
  let α := fun n i => (Real.exp (-(lagHeight c Γ (x n) (q n) m i).toReal) : ℂ)
  let d := fun n => lagRadius c Γ (x n) (q n) m (s n) /
    conformalRadius (V n (t n)) (y n (s n))
  have hb : PuzzleBoundary c Γ := hH.1.2.1
  have hadm := eventually_central_admissible c μ Γ U r m x q ζ hH.1
  have hdata : ∀ᶠ n in F,
      0 < T n ∧ s n < q n ∧ T n ≤ s n ∧ PuzzleAdmissible c Γ (x n) (q n) m ∧
      PuzzleActive c Γ (x n) (q n) m (s n) ∧ PuzzleActive c Γ (x n) (q n) m (t n) ∧
      V n (s n) ⊆ V n (t n) := by
    filter_upwards [hthird.1, hselect, hadm] with n hn hs ha
    obtain ⟨ha', hal, hlh, hhb, hbq, hT, _, _, _, _, _, _, _, hsub⟩ := hn
    obtain ⟨hls, hsh, hsact, htact, _⟩ := hs
    exact ⟨hT, by omega, by omega, ha.2, hsact, htact,
      (hsub (s n) (by omega) (by omega) hsact).2⟩
  have chartChoice (j : ℕ → ℕ) (hj : ∀ᶠ n in F, j n < q n ∧
      PuzzleActive c Γ (x n) (q n) m (j n)) :
      ∃ χ ψ : ℕ → ℂ → ℂ, ∀ᶠ n in F,
        IsLagRiemannPair c Γ (x n) (q n) m (j n) (χ n) (ψ n) ∧ ψ n 0 = α n (j n) := by
    let good := fun n => ∃ χ ψ : ℂ → ℂ,
      IsLagRiemannPair c Γ (x n) (q n) m (j n) χ ψ ∧ ψ 0 = α n (j n)
    have hex : ∀ n, ∃ χ ψ : ℂ → ℂ, good n →
        IsLagRiemannPair c Γ (x n) (q n) m (j n) χ ψ ∧ ψ 0 = α n (j n) := by
      intro n
      by_cases hn : good n
      · obtain ⟨χ, ψ, hp⟩ := hn
        exact ⟨χ, ψ, fun _ => hp⟩
      · exact ⟨0, 0, fun h => (hn h).elim⟩
    choose χ ψ hc using hex
    refine ⟨χ, ψ, ?_⟩
    filter_upwards [hj, hadm] with n hn ha
    exact hc n (marked_lag_chart hb ha.2 hn.1 hn.2)
  obtain ⟨χs, ψs, hsChart⟩ := chartChoice s (hdata.mono fun _ hn => ⟨hn.2.1, hn.2.2.2.2.1⟩)
  obtain ⟨χt, ψt, htChart⟩ := chartChoice t (hdata.mono fun n hn =>
    ⟨(Nat.sub_le _ _).trans_lt hn.2.1, hn.2.2.2.2.2.1⟩)
  let I := fun n => ψt n ∘ χs n
  let P := fun n => ψt n ∘ (f c)^[T n] ∘ χs n
  have hgeom : ∀ᶠ n in F,
      MapsTo (I n) 𝔻 𝔻 ∧ MapsTo (P n) 𝔻 𝔻 ∧
      HolomorphicOn 𝔻 (I n) ∧ HolomorphicOn 𝔻 (P n) ∧
      I n 0 = ψt n (y n (s n)) ∧ P n 0 = 0 ∧
      I n (α n (s n)) = α n (t n) ∧
      P n (α n (s n)) = ψt n (Specs.YeChenExp.Exp.a c (T n)) ∧
      MapsTo ((f c)^[T n] ∘ χs n) 𝔻 (V n (t n)) ∧
      ‖deriv (I n) 0‖ = (1 - ‖I n 0‖ ^ 2) * d n := by
    filter_upwards [hdata, hsChart, htChart] with n hn hs ht
    obtain ⟨hT, hsq, hTs, hadm, hsa, hta, hsub⟩ := hn
    obtain ⟨⟨hs, hχs⟩, hψs⟩ := hs
    obtain ⟨⟨ht, hχt⟩, hψt⟩ := ht
    have hm := lagPiece_mapsTo_iterate hadm (Nat.sub_le (s n) (T n)) hsq.le
    change MapsTo ((f c)^[s n - t n]) (V n (s n)) (V n (t n)) at hm
    have htime : s n - t n = T n := by dsimp [t]; omega
    rw [htime] at hm
    have hχmap := hs.2.2.1
    have hψmap := ht.2.2.2.1
    have hχsub := hχmap.mono_right hsub
    have hPmap := hm.comp hχmap
    have hI0 : I n 0 = ψt n (y n (s n)) := congrArg (ψt n) hχs
    have hP0 : P n 0 = 0 := by
      change ψt n ((f c)^[T n] (χs n 0)) = 0
      rw [hχs, ← htime, iterate_lagPoint c (x n) (Nat.sub_le (s n) (T n)) hsq.le,
        ← hχt]
      exact ht.2.2.2.2.1 disk_zero
    have hαs : χs n (α n (s n)) = 0 := hψs ▸ hs.2.2.2.2.2 hsa.2
    have hIα : I n (α n (s n)) = α n (t n) :=
      (congrArg (ψt n) hαs).trans hψt
    have hPα : P n (α n (s n)) = ψt n (Specs.YeChenExp.Exp.a c (T n)) := by
      change ψt n ((f c)^[T n] (χs n (α n (s n)))) = _
      rw [hαs]
      rfl
    refine ⟨hψmap.comp hχsub, hψmap.comp hPmap, ?_, ?_, hI0, hP0, hIα, hPα, hPmap, ?_⟩
    · exact ⟨isOpen_ball, fun z hz => (ht.2.1.2 _ (hχsub hz)).comp z (hs.1.2 z hz)⟩
    · exact ⟨isOpen_ball, fun z hz => (ht.2.1.2 _ (hPmap hz)).comp z
        ((hasDerivAt_iterate c (T n) (χs n z)).differentiableAt.comp z (hs.1.2 z hz))⟩
    · have hyA := lagPoint_mem hadm hsq.le
      obtain ⟨hRa, hAc⟩ := lagComponent hb hadm hsq.le hyA
      obtain ⟨hRb, hBc⟩ := lagComponent hb hadm ((Nat.sub_le (s n) (T n)).trans hsq.le)
        (hsub hyA)
      rw [hI0]
      exact inclusion_chart_deriv hs ht hχs hRa hRb hAc hBc (hsub hyA)
  have hI₀ : Tendsto (fun n => I n 0) F (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro e he
    let δ := min (e / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos he) (by norm_num)
    have hδ₁ : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hδe : δ < e := (min_le_left _ _).trans_lt (half_lt_self he)
    have hδa := Real.artanh_pos ⟨hδ, hδ₁⟩
    have hnear := hdist.eventually_lt_const
      (show (0 : ℝ≥0∞) < ENNReal.ofReal (2 * Real.artanh δ) by positivity)
    filter_upwards [hnear, hgeom, htChart, hdata] with n hn hg ht hd
    have hχ := ht.1.2
    have hconn := (lagComponent hb hd.2.2.2.1
      ((Nat.sub_le (s n) (T n)).trans hd.2.1.le)
      (lagPoint_mem hd.2.2.2.1 ((Nat.sub_le (s n) (T n)).trans hd.2.1.le))).2
    rw [dist_zero_right, hg.2.2.2.2.1]
    exact (chart_mark_norm_lt ht.1.1 hconn hχ hδ hδ₁ hn).trans hδe
  have hId : Tendsto (fun n => ‖deriv (I n) 0‖) F (𝓝 1) := by
    have hh : Tendsto (fun n => (1 - ‖I n 0‖ ^ 2) * d n) F (𝓝 ((1 - ‖(0 : ℂ)‖ ^ 2) * 1)) :=
      (tendsto_const_nhds.sub (hI₀.norm.pow 2)).mul hrad
    simpa using hh.congr' (hgeom.mono fun _ hn => hn.2.2.2.2.2.2.2.2.2.symm)
  obtain ⟨ωI, hωI, hI⟩ := rotation_limit_of_deriv U
    (hgeom.mono fun _ hn => hn.2.2.1) (hgeom.mono fun _ hn => hn.1) hI₀ hId
  have hrep := not_hyperbolic_of_all_repelling (c := ⟨c, hb.1⟩) hH.1.1.1.2.2.1
  obtain ⟨ωP, hωP, hP⟩ := return_rotation_limit U (V := fun n => V n (t n)) hrep hωI hI
    (hgeom.mono fun _ hn => hn.2.2.2.1) (hgeom.mono fun _ hn => hn.2.1) (by
      filter_upwards [hdata, hsChart, htChart, hgeom] with n hd hs ht hg
      exact ⟨hd.1, ⟨hs.1.1.1, hs.1.1.2.2.2.2.1.injOn⟩, ht.1.1.2.2.2.2.2.injOn,
        hs.1.1.2.2.1.mono_right hd.2.2.2.2.2.2, hg.2.2.2.2.2.2.2.2.1,
        rfl, rfl, hg.2.2.2.2.2.1⟩)
  refine ⟨ε, w, C, hε, hw, hC, a, b, T, l, h, s, η, hthird, hη, hselect, hdist,
    χs, ψs, χt, ψt, ωI, ωP, ?_, hωI, hωP, hI, hP⟩
  filter_upwards [hsChart, htChart, hgeom] with n hs ht hg
  obtain ⟨hmI, hmP, _, _, hI₀, hP₀, hIα, hPα, _⟩ := hg
  exact ⟨hs.1, ht.1, hs.2, ht.2, hmI, hmP, hI₀, hP₀, hIα, hPα⟩

end YeChenExp

theorem _root_.«YeChenExp».«vanishing_width_shift_rotations» : _root_.«Specs».«YeChenExp».«MShiftRotations».«vanishing_width_shift_rotations_type» :=
  @_root_.«YeChenExp».«vanishing_width_shift_rotations_conditional» (@_root_.«YeChenExp».«vanishing_width_shift_pair»)
