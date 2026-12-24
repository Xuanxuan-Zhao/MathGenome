import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MConstantLocation
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M141
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MLateDerivatives
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MTimeSum
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MImages
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRepresentatives
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MarkedLog
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CGain
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PuncturedModel
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch09.Rouche
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MLateDerivatives
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MTimeSum
noncomputable section

open Filter Function Set D12Complex
open scoped Topology ENNReal BigOperators

namespace YeChenExp

open Specs.YeChenExp.Limits (freeFilter FreeUltrafilter)
open Specs.YeChenExp.MCap (HasForbiddenCap)
open Specs.YeChenExp
open Specs.YeChenExp.CPuzzleDef (lagPoint)
open private noncritical_of_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PuncturedModel
open private holomorphic_iteratedDeriv ball_domain from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra

theorem sourceImage_finite_limit {c μ Γ U r m H i G}
    (hh : IsSourceDiskHistory c μ Γ U r m H)
    (hG : IsSourceImageLimit c U r H i (sphereFinite ∘ G)) :
    Specs.YeChenExp.Limits.HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk)
      unitDisk (fun n => sourceImage c r H n (i n)) G := by
  have hhol : ∀ᶠ n in freeFilter U, HolomorphicOn unitDisk (sourceImage c r H n (i n)) := by
    filter_upwards [hh.2.2.2.1] with n hn
    have hchart := (hn.2.2 _ le_rfl).1.1
    refine ⟨hchart.1, fun z hz => ?_⟩
    exact (((hasDerivAt_iterate c (H.q n - i n) _).differentiableAt.comp z
      (hchart.2 z hz)).div_const _)
  have hc : SphericalCompactConvergesOn (freeFilter U) (fun _ => unitDisk) unitDisk
      (fun n => sphereFinite ∘ sourceImage c r H n (i n)) (sphereFinite ∘ G) :=
    fun K hK hKD => ⟨Eventually.of_forall (fun _ => hKD), hG.2 K hK hKD⟩
  rcases finite_spherical_ultralimit U _ _ _ _ (ball_domain 0 zero_lt_one) hhol hc with h | h
  · have he : scalarFinitePart (sphereFinite ∘ G) = G := by
      funext z
      simp [scalarFinitePart, finiteCoordinate_sphereFinite]
    rw [he] at h
    exact h.2
  · exact (OnePoint.coe_ne_infty (G 0) (h (Metric.mem_ball_self zero_lt_one))).elim

private theorem sourceImage_deriv_nonzero {c μ Γ U r m H}
    (hh : IsSourceDiskHistory c μ Γ U r m H) (i : ℕ → ℕ) :
    ∀ᶠ n in freeFilter U, ∀ z ∈ unitDisk, deriv (sourceImage c r H n (i n)) z ≠ 0 := by
  filter_upwards [hh.2.2.2.1] with n hn z hz
  have hpair := (hn.2.2 _ le_rfl).1
  have hsource := noncritical_of_pair hpair hz
  let F := (f c)^[H.q n - i n]
  have hF := iterate_conformal hh.2.1.1 (H.q n - i n)
  change deriv (fun w => (F ∘ H.chart n (H.q n)) w / (r n : ℂ)) z ≠ 0
  rw [((hF.1.2 _ (mem_univ _)).hasDerivAt.comp z
    (hpair.1.2 z hz).hasDerivAt |>.div_const _).deriv]
  exact div_ne_zero (mul_ne_zero (hF.2 _ (mem_univ _)) hsource)
    (Complex.ofReal_ne_zero.mpr (hh.2.2.1.1 n).ne')

theorem sourceImage_finite_deriv_limit {c μ Γ U r m H i G}
    (hh : IsSourceDiskHistory c μ Γ U r m H)
    (hG : IsSourceImageLimit c U r H i (sphereFinite ∘ G)) :
    Specs.YeChenExp.Limits.HolomorphicConvergesOn (freeFilter U) (fun _ => unitDisk)
      unitDisk (fun n => deriv (sourceImage c r H n (i n))) (deriv G) := by
  have hc := sourceImage_finite_limit hh hG
  refine ⟨?_, hc.2.1.mono fun n hn => ?_, ?_⟩
  · simpa only [iteratedDeriv_one] using holomorphic_iteratedDeriv hc.1 1
  · simpa only [iteratedDeriv_one] using holomorphic_iteratedDeriv hn 1
  · simpa only [iteratedDeriv_one] using iteratedDeriv_compactConvergesOn _ _ _ _ _ hc 1

private theorem sourceImage_terminal_deriv_nonzero {c μ Γ U r m H G₀}
    (hcap : HasForbiddenCap c μ Γ U r m H G₀) :
    deriv G₀ 0 ≠ 0 := by
  have hconv := sourceImage_finite_deriv_limit hcap.1 hcap.2.1.2.1
  have hz : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  rcases omitted_moving_value_ultralimit U _ _ _ _ (fun _ => 0) 0
    (ball_domain 0 zero_lt_one) hconv tendsto_const_nhds
    (sourceImage_deriv_nonzero hcap.1 (fun _ => 0)) with h | h
  · exact h 0 hz
  · exfalso
    obtain ⟨ξ, hξ, s, hs, hs₁, hinj, _⟩ := hcap.2.2
    have hnorm : ‖ξ‖ = 1 := by simpa [Specs.YeChenExp.Base.T, dist_zero_right] using hξ
    let z : ℂ := ((1 - s / 2 : ℝ) : ℂ) * ξ
    let w : ℂ := ((1 - s / 4 : ℝ) : ℂ) * ξ
    have hmem (a : ℝ) (ha : 0 < a) (has : a < s) :
        ((1 - a : ℝ) : ℂ) * ξ ∈ unitDisk ∩ disk ξ s := by
      have ha₁ : a < 1 := has.trans hs₁
      constructor
      · change dist (((1 - a : ℝ) : ℂ) * ξ) 0 < 1
        rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith), hnorm, mul_one]
        linarith
      · change dist (((1 - a : ℝ) : ℂ) * ξ) ξ < s
        rw [dist_eq_norm, show (((1 - a : ℝ) : ℂ) * ξ - ξ) = (-(a : ℂ)) * ξ by push_cast; ring,
          norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, hnorm, mul_one]
        exact has
    have hzE : z ∈ unitDisk ∩ disk ξ s := hmem (s / 2) (by linarith) (by linarith)
    have hwE : w ∈ unitDisk ∩ disk ξ s := hmem (s / 4) (by linarith) (by linarith)
    have hhol := (sourceImage_finite_limit hcap.1 hcap.2.1.2.1).1
    have he : G₀ z = G₀ w := hhol.1.is_const_of_deriv_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected
      (fun x hx => (hhol.2 x hx).differentiableWithinAt) h hzE.1 hwE.1
    have hzEq := hinj.2 hzE hwE he
    have hξne : ξ ≠ 0 := by intro hzero; simp [hzero] at hnorm
    have heq : (1 - s / 2 : ℝ) = 1 - s / 4 :=
      Complex.ofReal_injective (mul_right_cancel₀ hξne hzEq)
    linarith

/-- A positive lag whose source image collapses to a finite constant has
diverging forward derivative at its marked point. -/
theorem tendsto_iterate_deriv_at_constant_source_image {c μ Γ U r m H G₀ i p}
    (hcap : HasForbiddenCap c μ Γ U r m H G₀)
    (hG : IsSourceImageLimit c U r H i (fun _ => sphereFinite p)) :
    Tendsto (fun n => ‖deriv ((f c)^[i n]) (lagPoint c (H.x n) (H.q n) (i n))‖)
      (freeFilter U) atTop := by
  let a := fun n => ‖deriv (sourceImage c r H n 0) 0‖
  let b := fun n => ‖deriv (sourceImage c r H n (i n)) 0‖
  let A := ‖deriv G₀ 0‖
  have hA : 0 < A := norm_pos_iff.mpr (sourceImage_terminal_deriv_nonzero hcap)
  have hz : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hlim (j : ℕ → ℕ) (G : ℂ → ℂ) (h : IsSourceImageLimit c U r H j (sphereFinite ∘ G)) :
      Tendsto (fun n => ‖deriv (sourceImage c r H n (j n)) 0‖)
        (freeFilter U) (𝓝 ‖deriv G 0‖) :=
    (((sourceImage_finite_deriv_limit hcap.1 h).2.2 isCompact_singleton
      (singleton_subset_iff.mpr hz)).2.tendsto_at (mem_singleton 0)).norm
  have ha : Tendsto a (freeFilter U) (𝓝 A) := hlim (fun _ => 0) G₀ hcap.2.1.2.1
  have hb : Tendsto b (freeFilter U) (𝓝 0) := by
    simpa [b] using hlim i (fun _ => p) hG
  rw [tendsto_atTop]
  intro B
  filter_upwards [ha.eventually_const_lt (half_lt_self hA),
    hb.eventually_lt_const (show 0 < (A / 2) / (max B 1) by positivity),
    (sourceImage_finite_limit hcap.1 hG).2.1, hcap.1.2.2.2.1, hG.1] with
    n han hbn hol hn hi
  have hr : (r n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hcap.1.2.2.1.1 n).ne'
  have hf := (hasDerivAt_iterate c (i n)
    ((r n : ℂ) * sourceImage c r H n (i n) 0)).comp (0 : ℂ)
      ((hol.2 0 hz).hasDerivAt.const_mul (r n : ℂ))
  have hder := (hf.div_const (r n : ℂ)).deriv
  have mark : (r n : ℂ) * sourceImage c r H n (i n) 0 =
      lagPoint c (H.x n) (H.q n) (i n) := by
    change (r n : ℂ) * ((f c)^[H.q n - i n] (H.chart n (H.q n) 0) / (r n : ℂ)) = _
    have hcenter := (hn.2.2 _ le_rfl).2
    change H.chart n (H.q n) 0 = lagPoint c (H.x n) (H.q n) (H.q n) at hcenter
    rw [mul_div_cancel₀ _ hr, hcenter]
    simp only [Specs.YeChenExp.CPuzzleDef.lagPoint, Nat.sub_self, iterate_zero, id_eq]
    rfl
  rw [mark] at hder
  have heq : a n = ‖deriv ((f c)^[i n]) (lagPoint c (H.x n) (H.q n) (i n))‖ * b n := by
    dsimp [a, b]
    change ‖deriv (Specs.YeChenExp.MImages.sourceImage c r H n 0) 0‖ = _
    rw [sourceImage_factor c r H n (i n) (hcap.1.2.2.1.1 n).ne' hi]
    change ‖deriv (fun z => ((f c)^[i n] ∘
      (fun z => (r n : ℂ) * sourceImage c r H n (i n) z)) z / (r n : ℂ)) 0‖ = _
    rw [hder, (hasDerivAt_iterate c (i n) _).deriv, norm_div, norm_mul, norm_mul]
    field_simp [norm_ne_zero_iff.mpr hr]
  by_contra! hbad
  have hbnon : 0 ≤ b n := norm_nonneg _
  have hmul := mul_le_mul_of_nonneg_right (hbad.le.trans (le_max_left B 1)) hbnon
  have hupper := (lt_div_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_right B 1))).mp hbn
  rw [heq] at han
  linarith only [han, hmul, hupper]

/-- Every compact subset of the complement of the closed singular set avoids
the rescaled singular orbit through an effective lag eventually. -/
theorem eventually_effective_orbit_avoids_compact
    (hdown : Specs.YeChenExp.MTimeSum.mem_effectiveTimes_of_le_type)
    {c : ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ} {t : ℕ → ℕ} {K : Set ℂ}
    (hc : Exp.Recurs c) (hr : Specs.YeChenExp.Scales.IsScale U r)
    (ht : t ∈ Specs.YeChenExp.Scales.effectiveTimes c U r)
    (hK : IsCompact K) (hdisj : Disjoint K (closedSingularSet c U r)) :
    ∀ᶠ n in freeFilter U, ∀ j : ℕ, 1 ≤ j → j ≤ t n →
      Specs.YeChenExp.Scales.rescaledOrbit c r (fun _ => j) n ∉ K := by
  apply eventually_orbit_avoids_compact c U r t K hK
  refine hdisj.mono_right ?_
  intro z hz
  obtain ⟨j, hj, hlim⟩ := (mem_singularSet_iff_exists_orbit_tendsto c U r t z).mp hz
  apply subset_closure
  change z ∈ singularCandidateSet c U r
  rw [singularCandidateSet_eq_effectiveLimits c U r hc hr]
  exact mem_insert_of_mem 0 ⟨j, hdown c U r j t (hj.mono fun _ h => h.2) ht,
    hj.mono (fun _ h => h.1), hlim⟩

open private ball_simplyConnected ball_proper from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green

/-- Schwarz's estimate for an inverse of a finite orbit segment on a disk
contained in the shallower terminal piece. -/
theorem puzzle_inverse_disk_radius_le {c w x : ℂ} {Γ : Set ℂ}
    {m k : ℕ} {R : ℝ} (hΓ : PuzzleBoundary c Γ) (hR : 0 < R)
    (hwx : (f c)^[k] x = w) (hsub : Metric.ball w R ⊆ puzzlePiece c Γ m w)
    (havoid : ∀ j < k, Exp.a c j ∉ Metric.ball w R) :
    R ≤ Specs.YeChenExp.Geometry.conformalRadius (puzzlePiece c Γ (m + k) x) x *
      ‖deriv ((f c)^[k]) x‖ := by
  have hw : w ∈ Metric.ball w R := Metric.mem_ball_self hR
  obtain ⟨g, hg, _, _⟩ := MarkedLog.exists_markedInverseBranch hΓ.1 (ball_domain w hR)
    (ball_simplyConnected w hR) havoid hw hwx
  have hmaps : MapsTo g (Metric.ball w R) (puzzlePiece c Γ (m + k) x) := by
    apply mapsTo_iff_image_subset.mpr
    apply ((convex_ball w R).isPreconnected.image g
      (fun z hz => (hg.2.2.1.1.2 z hz).continuousAt.continuousWithinAt)).subset_connectedComponentIn
    · exact ⟨w, hw, hg.2.1⟩
    · rintro z ⟨v, hv, rfl⟩
      have he : (f c)^[k] (g v) = v := hg.2.2.2 hv
      have hm := connectedComponentIn_subset (puzzleBoundaryAt c Γ m)ᶜ w (hsub hv)
      change (f c)^[m] v ∉ Γ at hm
      change (f c)^[m + k] (g v) ∉ Γ
      rwa [iterate_add_apply, he]
  have hx := hmaps hw
  rw [hg.2.1] at hx
  have hx' : PuzzlePieceDefined c Γ (m + k) x :=
    connectedComponentIn_subset _ _ hx
  obtain ⟨hD, hs, hp⟩ := puzzlePiece_domain hΓ hx'
  have htarget := isRiemannComponent_of_domain hD.2.1 hs hp hx
  let A := fun z : ℂ => w + (R : ℂ) * z
  have hA (z : ℂ) : HasDerivAt A (R : ℂ) z := by
    simpa [A] using ((hasDerivAt_id z).const_mul (R : ℂ)).const_add w
  have hAz : A 0 = w := by simp [A]
  have hmapA : MapsTo A unitDisk (Metric.ball w R) := by
    intro z hz
    have hz' : ‖z‖ < 1 := by simpa [unitDisk, Specs.YeChenExp.Base.unitDisk,
      Specs.YeChenExp.Base.disk, dist_zero_right] using hz
    change dist (A z) w < R
    rw [dist_eq_norm, show A z - w = (R : ℂ) * z by simp [A], norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    simpa using mul_lt_mul_of_pos_left hz' hR
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hD₀ := ball_domain 0 (r := 1) zero_lt_one
  have hsource := isRiemannComponent_of_domain Metric.isOpen_ball
    (ball_simplyConnected 0 zero_lt_one) (ball_proper 0 1) hzero
  have hew := hD₀.2.2.connectedComponentIn hzero
  have hex := hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hx
  have hcenter : (g ∘ A) 0 = x := by rw [comp_apply, hAz, hg.2.1]
  have htarget' : IsRiemannComponent (puzzlePiece c Γ (m + k) x) ((g ∘ A) 0) :=
    hcenter.symm ▸ htarget
  have hsch := conformalRadius_comp_le (f := g ∘ A) hsource htarget'
    (by rw [hew]; exact ⟨Metric.isOpen_ball, fun z hz =>
      (hg.2.2.1.1.2 _ (hmapA hz)).comp z (hA z).differentiableAt⟩)
    (by rw [hew, hcenter, hex]; exact hmaps.comp hmapA)
  change ‖deriv (g ∘ A) 0‖ * Specs.YeChenExp.Geometry.conformalRadius unitDisk 0 ≤ _ at hsch
  rw [conformalRadius_unitDisk hzero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    sub_zero, mul_one, hcenter, deriv_comp 0 (by rw [hAz]; exact hg.2.2.1.1.2 _ hw)
      (hA 0).differentiableAt, (hA 0).deriv, hAz, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hR] at hsch
  have heq : ((f c)^[k] ∘ g) =ᶠ[𝓝 w] id :=
    Filter.mem_of_superset (Metric.ball_mem_nhds w hR) hg.2.2.2
  have hprod := heq.deriv_eq
  rw [deriv_comp w (hasDerivAt_iterate c k _).differentiableAt
    (hg.2.2.1.1.2 w hw), deriv_id, hg.2.1] at hprod
  have hnorm : ‖deriv ((f c)^[k]) x‖ * ‖deriv g w‖ = 1 := by
    simpa [norm_mul] using congrArg norm hprod
  have hle := mul_le_mul_of_nonneg_right hsch (norm_nonneg (deriv ((f c)^[k]) x))
  rwa [show ‖deriv g w‖ * R * ‖deriv ((f c)^[k]) x‖ = R by
    rw [show ‖deriv g w‖ * R * ‖deriv ((f c)^[k]) x‖ =
      (‖deriv ((f c)^[k]) x‖ * ‖deriv g w‖) * R by ring, hnorm, one_mul]] at hle

private theorem exists_cutoff_with_larger_center_derivative_above
    (hlate : Specs.YeChenExp.MLateDerivatives.source_cap_late_derivatives_type)
    {c μ Γ U r m H G₀ j}
    (hcap : HasForbiddenCap c μ Γ U r m H G₀)
    (hj : j ∈ Specs.YeChenExp.Scales.effectiveTimes c U r)
    {A : ℝ} (ht : A < 1) :
    ∃ δ : ℚ, 0 < δ ∧
      (∀ᶠ n in freeFilter U, j n ≤ cutoffTime c r (δ : ℝ) n ∧ cutoffTime c r (δ : ℝ) n < H.q n) ∧
      cutoffTime c r (δ : ℝ) ∈ Specs.YeChenExp.Scales.effectiveTimes c U r ∧
      A <
        sourceHyperbolicDerivLimit c U H (cutoffTime c r (δ : ℝ)) 0 := by
  have hrec := hcap.1.1.2
  have hr := hcap.1.2.2.1
  obtain ⟨d, hd, hd_le⟩ :=
    (mem_effectiveTimes_iff_eventually_le_cutoffTime c U r j hrec hr).mp hj
  obtain ⟨d₀, hd₀, hd₀d⟩ := exists_rat_btwn hd
  have hd₀pos : (0 : ℚ) < d₀ := by exact_mod_cast hd₀
  obtain ⟨hbelow, hconv⟩ := hlate c μ Γ U r m H G₀ hcap
  have hconv₀ := hconv.tendsto_at (show (0 : ℂ) ∈ unitDisk from Metric.mem_ball_self zero_lt_one)
  have hd₀ev : ∀ᶠ δ : ℚ in 𝓝[>] (0 : ℚ), δ < d₀ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hd₀pos)
  have hpos : ∀ᶠ δ : ℚ in 𝓝[>] (0 : ℚ), δ ∈ Ioi 0 := self_mem_nhdsWithin
  obtain ⟨δ, ⟨hδ, hδsmall⟩, hδderiv⟩ :=
    ((hpos.and hd₀ev).and (hconv₀.eventually_const_lt ht)).exists
  have hδpos : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast (show (0 : ℚ) < δ from hδ)
  have hδd : (δ : ℝ) ≤ d := (Rat.cast_lt.mpr hδsmall).le.trans hd₀d.le
  refine ⟨δ, hδ, ?_, ?_, hδderiv⟩
  · filter_upwards [hbelow δ hδ, hd_le] with n hn hdn
    have hmin := (le_cutoffTime_iff c r d n (j n) hrec (hr.1 n) hd).mp hdn
    refine ⟨(le_cutoffTime_iff c r (δ : ℝ) n (j n) hrec (hr.1 n) hδpos).mpr ?_, hn⟩
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hδd (hr.1 n).le)).trans hmin
  · exact (mem_effectiveTimes_iff_eventually_le_cutoffTime c U r _ hrec hr).mpr
      ⟨(δ : ℝ), hδpos, Eventually.of_forall (fun _ => le_rfl)⟩

/-- Given a strict center-derivative bound at an effective lag, a rational
cutoff can be chosen above a prescribed effective lower bound and with a
strictly larger limiting center derivative. -/
theorem exists_cutoff_with_larger_center_derivative
    (hlate : Specs.YeChenExp.MLateDerivatives.source_cap_late_derivatives_type)
    {c μ Γ U r m H G₀ t j}
    (hcap : HasForbiddenCap c μ Γ U r m H G₀)
    (hj : j ∈ Specs.YeChenExp.Scales.effectiveTimes c U r)
    (ht : sourceHyperbolicDerivLimit c U H t 0 < 1) :
    ∃ δ : ℚ, 0 < δ ∧
      (∀ᶠ n in freeFilter U, j n ≤ cutoffTime c r (δ : ℝ) n ∧ cutoffTime c r (δ : ℝ) n < H.q n) ∧
      cutoffTime c r (δ : ℝ) ∈ Specs.YeChenExp.Scales.effectiveTimes c U r ∧
      sourceHyperbolicDerivLimit c U H t 0 <
        sourceHyperbolicDerivLimit c U H (cutoffTime c r (δ : ℝ)) 0 :=
  exists_cutoff_with_larger_center_derivative_above hlate hcap hj ht

private theorem sourceImage_mark {c Γ m H} {n i : ℕ} {r : ℕ → ℝ}
    (hχ : Specs.YeChenExp.CHeightDef.IsLagRiemannPair c Γ (H.x n) (H.q n) m (H.q n)
      (H.chart n (H.q n)) (H.invChart n (H.q n))) :
    sourceImage c r H n i 0 = lagPoint c (H.x n) (H.q n) i / (r n : ℂ) := by
  change (Exp.f c)^[H.q n - i] (H.chart n (H.q n) 0) / (r n : ℂ) = _
  rw [hχ.2]
  simp [Specs.YeChenExp.CPuzzleDef.lagPoint]

theorem tendsto_rescaled_mark_at_constant_source_image {c μ Γ U r m H i p}
    (hh : IsSourceDiskHistory c μ Γ U r m H)
    (hG : IsSourceImageLimit c U r H i (fun _ => sphereFinite p)) :
    Tendsto (fun n => lagPoint c (H.x n) (H.q n) (i n) / (r n : ℂ))
      (freeFilter U) (𝓝 p) := by
  have hz : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hc := sourceImage_finite_limit (G := fun _ => p) hh hG
  have hlim := ((hc.2.2 isCompact_singleton (singleton_subset_iff.mpr hz)).2).tendsto_at
    (mem_singleton (0 : ℂ))
  refine hlim.congr' ?_
  filter_upwards [hh.2.2.2.1] with n hn
  exact sourceImage_mark (hn.2.2 _ le_rfl)

theorem constant_source_image_ne_zero {c μ Γ U r m H i p}
    (hh : IsSourceDiskHistory c μ Γ U r m H)
    (hi : ∀ᶠ n in freeFilter U, 1 ≤ i n)
    (hG : IsSourceImageLimit c U r H i (fun _ => sphereFinite p)) :
    p ≠ 0 := by
  have : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨d, hd, hlower⟩ := hh.2.2.2.2.2.1
  have hlim := (tendsto_rescaled_mark_at_constant_source_image hh hG).norm
  have hle : d ≤ ‖p‖ := by
    apply ge_of_tendsto hlim
    filter_upwards [hi, hG.1, hlower] with n hip hiq hn
    have hr := hh.2.2.1.1 n
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, le_div_iff₀ hr]
    exact hn _ hip hiq
  intro hp
  simp [hp] at hle
  exact hd.not_ge hle

theorem effectiveTime_add_fixed
    (hsum : Specs.YeChenExp.MTimeSum.sum_mem_effectiveTimes_type)
    {c μ U r i} (hreg : Specs.YeChenExp.MRegime.MRegime c μ)
    (hc : c ≠ 0) (hr : Specs.YeChenExp.Scales.IsScale U r)
    (hi : i ∈ Specs.YeChenExp.Scales.effectiveTimes c U r) (k : ℕ) :
    (fun n => i n + k) ∈ Specs.YeChenExp.Scales.effectiveTimes c U r := by
  have hk : (fun _ => k) ∈ Specs.YeChenExp.Scales.effectiveTimes c U r := by
    refine ⟨1, one_pos, ?_⟩
    have hlim : Tendsto (fun n => ENNReal.ofReal (r n)) (freeFilter U) (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hr.2
    filter_upwards [hlim.eventually_lt_const (b_positive hc k)] with n hn
    change ENNReal.ofReal (1 * r n) ≤ b c k
    simpa only [one_mul] using hn.le
  let j : Fin 2 → ℕ → ℕ := fun a => if a = 0 then i else fun _ => k
  have hj : ∀ a, j a ∈ Specs.YeChenExp.Scales.effectiveTimes c U r := by
    intro a
    by_cases ha : a = 0
    · simpa [j, ha] using hi
    · simpa [j, ha] using hk
  simpa [j, Fin.sum_univ_two] using hsum c μ U r hreg hr 2 j hj

open Specs.YeChenExp.CHeightDef (lagRadius)
open Specs.YeChenExp.CPuzzleDef (lagPiece)
open private iterate_lagPoint from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef

theorem sourceImage_deriv_norm_eq_radius_mul_hyperbolicDeriv
    {c Γ r m H} {n i : ℕ} (hΓ : PuzzleBoundary c Γ) (hr : 0 < r n)
    (hadm : PuzzleAdmissible c Γ (H.x n) (H.q n) m) (hi : i ≤ H.q n)
    (hchart : ∀ j ≤ H.q n, Specs.YeChenExp.CHeightDef.IsLagRiemannPair c Γ (H.x n) (H.q n) m j
      (H.chart n j) (H.invChart n j)) :
    ‖deriv (sourceImage c r H n i) 0‖ =
      lagRadius c Γ (H.x n) (H.q n) m i * sourceHyperbolicDeriv c H n i 0 / r n := by
  let y := lagPoint c (H.x n) (H.q n) i
  let V := lagPiece c Γ (H.x n) (H.q n) m i
  have hz : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hy : y ∈ V := mem_connectedComponentIn (hadm i hi)
  obtain ⟨hD, hs, hp⟩ := puzzlePiece_domain hΓ (hadm i hi)
  have hR : IsRiemannComponent V y := isRiemannComponent_of_domain hD.2.1 hs hp hy
  have heq : connectedComponentIn V y = V :=
    hs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hy
  have hpair : BiholomorphicPair unitDisk V (H.chart n i) (H.invChart n i) :=
    (hchart i hi).1
  have hc := conformalRadius_eq_norm_deriv hR
    (by rw [heq]; exact hpair) (hchart i hi).2
  let P := sourceTransition c H n i
  have hP := sourceTransition_on_disk c Γ m H n i hi hadm (hchart _ le_rfl) (hchart i hi)
  have he : (fun z => ((H.chart n i) ∘ P) z / (r n : ℂ)) =ᶠ[𝓝 0] sourceImage c r H n i := by
    have hmaps : MapsTo (Exp.f c)^[H.q n - i]
        (lagPiece c Γ (H.x n) (H.q n) m (H.q n)) V := by
      have hm := puzzlePiece_mapsTo (c := c) (Γ := Γ) (n := m + i) (k := H.q n - i) (z := H.x n)
      have hq : m + i + (H.q n - i) = m + H.q n := by omega
      rw [hq] at hm
      have hdef : PuzzlePieceDefined c Γ (m + H.q n) (H.x n) := by
        simpa only [Specs.YeChenExp.CPuzzleDef.lagPoint, Nat.sub_self, iterate_zero, id_eq] using
          hadm (H.q n) le_rfl
      change MapsTo (f c)^[H.q n - i]
        (puzzlePiece c Γ (m + H.q n) (lagPoint c (H.x n) (H.q n) (H.q n)))
        (puzzlePiece c Γ (m + i) ((f c)^[H.q n - i] (H.x n)))
      simpa only [Specs.YeChenExp.CPuzzleDef.lagPoint, Nat.sub_self, iterate_zero, id_eq] using hm hdef
    filter_upwards [(Metric.isOpen_ball : IsOpen unitDisk).mem_nhds hz] with z hz
    have hm := hmaps ((hchart _ le_rfl).1.2.2.1 hz)
    change H.chart n i (H.invChart n i ((Exp.f c)^[H.q n - i]
      (H.chart n (H.q n) z))) / (r n : ℂ) = _
    rw [hpair.2.2.2.2.2 hm]
    rfl
  have hPzero : P 0 = 0 := hP.2.2
  have hchartdiff : DifferentiableAt ℂ (H.chart n i) (P 0) := by
    rw [hPzero]
    exact hpair.1.2 0 hz
  have hder := (hchartdiff.hasDerivAt.comp 0
    (hP.1.2 0 hz).hasDerivAt).div_const (r n : ℂ)
  rw [← he.deriv_eq, hder.deriv, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]
  change ‖deriv (H.chart n i) (P 0)‖ * ‖deriv P 0‖ / r n =
    lagRadius c Γ (H.x n) (H.q n) m i *
      ((1 - ‖(0 : ℂ)‖ ^ 2) * ‖deriv P 0‖ / (1 - ‖P 0‖ ^ 2)) / r n
  have hc' : lagRadius c Γ (H.x n) (H.q n) m i = ‖deriv (H.chart n i) 0‖ := hc
  rw [hPzero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, one_mul, div_one, hc']

private theorem sourceImage_deriv_norm_iterate
    {c Γ r m H} {n i l : ℕ} (hr : 0 < r n) (hil : i ≤ l) (hlq : l ≤ H.q n)
    (hchart : ∀ j ≤ H.q n, CHeightDef.IsLagRiemannPair c Γ (H.x n) (H.q n) m j
      (H.chart n j) (H.invChart n j)) :
    ‖deriv (sourceImage c r H n i) 0‖ =
      ‖deriv ((f c)^[l - i]) (lagPoint c (H.x n) (H.q n) l)‖ *
      ‖deriv (sourceImage c r H n l) 0‖ := by
  let y := fun j => lagPoint c (H.x n) (H.q n) j
  let F := (f c)^[l - i]
  let u := fun j => ((r n : ℂ) * sourceImage c r H n j 0)
  have hmark : u l = y l := by
    dsimp [u, y]
    rw [sourceImage_mark (hchart _ le_rfl), mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr hr.ne')]
  have hfactor : sourceImage c r H n i =
      fun z => (F ∘ (fun z => (r n : ℂ) * sourceImage c r H n l z)) z / (r n : ℂ) := by
    funext z
    change (Exp.f c)^[H.q n - i] (H.chart n (H.q n) z) / (r n : ℂ) =
      (Exp.f c)^[l - i] ((r n : ℂ) *
        ((Exp.f c)^[H.q n - l] (H.chart n (H.q n) z) / (r n : ℂ))) / (r n : ℂ)
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr.ne'), ← iterate_add_apply,
      show l - i + (H.q n - l) = H.q n - i by omega]
  have hgl : DifferentiableAt ℂ (sourceImage c r H n l) 0 :=
    ((hasDerivAt_iterate c (H.q n - l) _).differentiableAt.comp 0
      ((hchart _ le_rfl).1.1.2 _ (Metric.mem_ball_self zero_lt_one))).div_const _
  have hdf : DifferentiableAt ℂ F (u l) := (hasDerivAt_iterate c (l - i) (u l)).differentiableAt
  have he := (hdf.hasDerivAt.comp 0 (hgl.hasDerivAt.const_mul (r n : ℂ))).div_const (r n : ℂ)
  show ‖deriv (sourceImage c r H n i) 0‖ =
      ‖deriv F (y l)‖ * ‖deriv (sourceImage c r H n l) 0‖
  rw [hfactor, he.deriv]
  change ‖deriv F (u l) * ((r n : ℂ) * deriv (sourceImage c r H n l) 0) / (r n : ℂ)‖ = _
  rw [hmark, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  field_simp

/-- A disk at the shifted endpoint forces a lower bound on the derivative
of the earlier source image whenever the nested radius ratio and the later
center hyperbolic derivative have positive lower bounds. -/
theorem disk_le_sourceImage_deriv_of_radius_ratio
    {c Γ r m H} {n i l : ℕ} {R σ : ℝ}
    (hΓ : PuzzleBoundary c Γ) (hr : 0 < r n)
    (hadm : PuzzleAdmissible c Γ (H.x n) (H.q n) m)
    (hil : i ≤ l) (hlq : l ≤ H.q n)
    (hchart : ∀ j ≤ H.q n, Specs.YeChenExp.CHeightDef.IsLagRiemannPair c Γ (H.x n) (H.q n) m j
      (H.chart n j) (H.invChart n j))
    (hR : 0 < R) (hσ : 0 ≤ σ)
    (hsub : Metric.ball (lagPoint c (H.x n) (H.q n) i) R ⊆
      puzzlePiece c Γ m (lagPoint c (H.x n) (H.q n) i))
    (havoid : ∀ j < l - i, Exp.a c j ∉ Metric.ball (lagPoint c (H.x n) (H.q n) i) R)
    (hratio : σ * Specs.YeChenExp.Geometry.conformalRadius
      (puzzlePiece c Γ (m + (l - i)) (lagPoint c (H.x n) (H.q n) l))
      (lagPoint c (H.x n) (H.q n) l) ≤ lagRadius c Γ (H.x n) (H.q n) m l) :
    σ * R * sourceHyperbolicDeriv c H n l 0 / r n ≤ ‖deriv (sourceImage c r H n i) 0‖ := by
  let y := fun j => lagPoint c (H.x n) (H.q n) j
  let F := (f c)^[l - i]
  have hFy : F (y l) = y i := iterate_lagPoint c (H.x n) hil hlq
  have hradius := puzzle_inverse_disk_radius_le hΓ hR hFy hsub havoid
  have hchain := sourceImage_deriv_norm_iterate hr hil hlq hchart
  have hLambda : 0 ≤ sourceHyperbolicDeriv c H n l 0 := by
    have hcenter := (sourceTransition_on_disk c Γ m H n l hlq hadm
      (hchart _ le_rfl) (hchart l hlq)).2.2
    change 0 ≤ (1 - ‖(0 : ℂ)‖ ^ 2) * ‖deriv (sourceTransition c H n l) 0‖ /
      (1 - ‖sourceTransition c H n l 0‖ ^ 2)
    simp [hcenter]
  rw [hchain, sourceImage_deriv_norm_eq_radius_mul_hyperbolicDeriv hΓ hr hadm hlq hchart]
  have hb := mul_le_mul_of_nonneg_left hradius hσ
  have hc := mul_le_mul_of_nonneg_right hratio (norm_nonneg (deriv F (y l)))
  have hprod : σ * R ≤ lagRadius c Γ (H.x n) (H.q n) m l * ‖deriv F (y l)‖ := by
    exact (by simpa only [mul_assoc] using hb :
      σ * R ≤ (σ * Specs.YeChenExp.Geometry.conformalRadius
        (puzzlePiece c Γ (m + (l - i)) (y l)) (y l)) * ‖deriv F (y l)‖).trans hc
  calc
    _ ≤ (lagRadius c Γ (H.x n) (H.q n) m l * ‖deriv F (y l)‖) *
        sourceHyperbolicDeriv c H n l 0 / r n :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprod hLambda) hr.le
    _ = _ := by ring

/-- If the constant is outside the closed singular set, a disk of radius
proportional to the scale about the moving mark stays in the shallow piece
and avoids the singular values through any specified effective lag. -/
private theorem eventually_disk_at_finite_mark
    (hdown : Specs.YeChenExp.MTimeSum.mem_effectiveTimes_of_le_type)
    {c μ Γ U r m H p t} {i : ℕ → ℕ} (hh : IsSourceDiskHistory c μ Γ U r m H)
    (hlim : Tendsto (fun n => lagPoint c (H.x n) (H.q n) (i n) / (r n : ℂ))
      (freeFilter U) (𝓝 p))
    (hp : p ∉ closedSingularSet c U r)
    (ht : t ∈ Specs.YeChenExp.Scales.effectiveTimes c U r) :
    ∃ ε > 0, ∀ᶠ n in freeFilter U,
      let y := lagPoint c (H.x n) (H.q n) (i n)
      Metric.ball y (ε * r n) ⊆ puzzlePiece c Γ m y ∧
        ∀ j ≤ t n, Exp.a c j ∉ Metric.ball y (ε * r n) := by
  have hΓ := hh.2.1
  have hr := hh.2.2.1
  have hrec := hh.1.2
  obtain ⟨η, hη, hηsub⟩ := Metric.isOpen_iff.mp
    (isClosed_closure : IsClosed (closedSingularSet c U r)).isOpen_compl p hp
  let ε := η / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  let K := Metric.closedBall p (2 * ε)
  have hK : Disjoint K (closedSingularSet c U r) := by
    apply disjoint_left.mpr
    intro z hz
    exact hηsub ((Metric.closedBall_subset_ball (by dsimp [ε]; linarith)) hz)
  have h0B : (0 : ℂ) ∈ closedSingularSet c U r :=
    subset_closure (show (0 : ℂ) ∈ singularCandidateSet c U r from mem_insert _ _)
  have hev := eventually_effective_orbit_avoids_compact hdown hrec hr ht
    (isCompact_closedBall p (2 * ε)) hK
  have hdef : PuzzlePieceDefined c Γ m 0 := centralOrbitAvoids_of_recurs c Γ hΓ hrec m
  obtain ⟨hV, _, _⟩ := puzzlePiece_domain hΓ hdef
  obtain ⟨D, hD, hDsub⟩ := Metric.isOpen_iff.mp hV.2.1 0 (mem_connectedComponentIn hdef)
  have hM : 0 < 2 * ε + ‖p‖ := by positivity
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hev, Metric.tendsto_nhds.mp hlim ε hε,
    hr.2.eventually_lt_const (div_pos hD hM)] with n hn hmark hsmall
  let y := lagPoint c (H.x n) (H.q n) (i n)
  have hscale := hr.1 n
  have hnormalize {z : ℂ} (hz : z ∈ Metric.ball y (ε * r n)) :
      z / (r n : ℂ) ∈ K := by
    have hdist : dist (z / (r n : ℂ)) (y / (r n : ℂ)) < ε := by
      have hb := Metric.mem_ball.mp hz
      rw [dist_eq_norm, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale]
      exact (div_lt_iff₀ hscale).mpr (by simpa only [dist_eq_norm] using hb)
    have htri := dist_triangle (z / (r n : ℂ)) (y / (r n : ℂ)) p
    exact Metric.mem_closedBall.mpr (by
      linarith only [htri, hdist, show dist (y / (r n : ℂ)) p < ε from hmark])
  have hpiece : Metric.ball y (ε * r n) ⊆ puzzlePiece c Γ m 0 := by
    intro z hz
    apply hDsub
    have hk := Metric.mem_closedBall.mp (hnormalize hz)
    have hnorm := norm_add_le (z / (r n : ℂ) - p) p
    rw [sub_add_cancel] at hnorm
    have hbound : ‖z / (r n : ℂ)‖ ≤ 2 * ε + ‖p‖ :=
      hnorm.trans (add_le_add (by simpa only [dist_eq_norm] using hk) le_rfl)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale] at hbound
    rw [div_le_iff₀ hscale] at hbound
    exact Metric.mem_ball.mpr (by
      rw [dist_zero_right]
      exact hbound.trans_lt (by simpa only [mul_comm] using (lt_div_iff₀ hM).mp hsmall))
  have hy := hpiece (Metric.mem_ball_self (mul_pos hε hscale))
  have he : puzzlePiece c Γ m 0 = puzzlePiece c Γ m y := connectedComponentIn_eq hy
  refine ⟨he ▸ hpiece, ?_⟩
  intro j hj hz
  by_cases hj₀ : j = 0
  · subst j
    apply (disjoint_left.mp hK) _ h0B
    simpa [Exp.a] using hnormalize hz
  · exact hn j (by omega) hj (hnormalize hz)

theorem eventually_disk_at_constant_source_image
    (hdown : Specs.YeChenExp.MTimeSum.mem_effectiveTimes_of_le_type)
    {c μ Γ U r m H i p t} (hh : IsSourceDiskHistory c μ Γ U r m H)
    (hG : IsSourceImageLimit c U r H i (fun _ => sphereFinite p))
    (hp : p ∉ closedSingularSet c U r)
    (ht : t ∈ Specs.YeChenExp.Scales.effectiveTimes c U r) :
    ∃ ε > 0, ∀ᶠ n in freeFilter U,
      let y := lagPoint c (H.x n) (H.q n) (i n)
      Metric.ball y (ε * r n) ⊆ puzzlePiece c Γ m y ∧
        ∀ j ≤ t n, Exp.a c j ∉ Metric.ball y (ε * r n) :=
  eventually_disk_at_finite_mark hdown hh (tendsto_rescaled_mark_at_constant_source_image hh hG) hp ht

/-- Once a later effective lag has both a positive center derivative and a
positive nested radius ratio, a finite constant at the earlier lag lies in
the closed singular set. -/
theorem constant_source_image_mem_closedSingularSet_of_radius_lower_bound
    (hdown : Specs.YeChenExp.MTimeSum.mem_effectiveTimes_of_le_type)
    {c μ Γ U r m H i p l} (hh : IsSourceDiskHistory c μ Γ U r m H)
    (hG : IsSourceImageLimit c U r H i (fun _ => sphereFinite p))
    (hl : l ∈ Specs.YeChenExp.Scales.effectiveTimes c U r)
    (horder : ∀ᶠ n in freeFilter U, i n ≤ l n ∧ l n ≤ H.q n)
    {σ d : ℝ} (hσ : 0 < σ) (hd : 0 < d)
    (hbound : ∀ᶠ n in freeFilter U,
      d ≤ sourceHyperbolicDeriv c H n (l n) 0 ∧
      σ * Specs.YeChenExp.Geometry.conformalRadius
        (puzzlePiece c Γ (m + (l n - i n)) (lagPoint c (H.x n) (H.q n) (l n)))
        (lagPoint c (H.x n) (H.q n) (l n)) ≤ lagRadius c Γ (H.x n) (H.q n) m (l n)) :
    p ∈ closedSingularSet c U r := by
  by_contra hp
  have : (freeFilter U).NeBot := U.1.neBot
  have ht := hdown c U r (fun n => l n - i n) l
    (Eventually.of_forall fun n => Nat.sub_le (l n) (i n)) hl
  obtain ⟨ε, hε, hdisk⟩ := eventually_disk_at_constant_source_image hdown hh hG hp ht
  have hz : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hc := sourceImage_finite_deriv_limit (G := fun _ => p) hh hG
  have hlim : Tendsto (fun n => ‖deriv (sourceImage c r H n (i n)) 0‖)
      (freeFilter U) (𝓝 0) := by
    simpa using ((hc.2.2 isCompact_singleton (singleton_subset_iff.mpr hz)).2.tendsto_at
      (mem_singleton (0 : ℂ))).norm
  have he := hlim.eventually_lt_const (show 0 < σ * ε * d by positivity)
  obtain ⟨n, hn, hord, hbd, hcharts, hsmall⟩ :=
    (hdisk.and (horder.and (hbound.and (hh.2.2.2.1.and he)))).exists
  have hr := hh.2.2.1.1 n
  have hle := disk_le_sourceImage_deriv_of_radius_ratio hh.2.1 hr hcharts.2.1 hord.1 hord.2
    hcharts.2.2 (mul_pos hε hr) hσ.le hn.1
    (fun j hj => hn.2 j hj.le) hbd.2
  have hprod : σ * ε * d ≤ σ * ε * sourceHyperbolicDeriv c H n (l n) 0 :=
    mul_le_mul_of_nonneg_left hbd.1 (by positivity)
  have heq : σ * (ε * r n) * sourceHyperbolicDeriv c H n (l n) 0 / r n =
      σ * ε * sourceHyperbolicDeriv c H n (l n) 0 := by field_simp
  rw [heq] at hle
  exact hsmall.not_ge (hprod.trans hle)

open Specs.YeChenExp.CHeightDef (lagHeight)

/-- The same marked orbit, with the initial point at the later lag and its
terminal point at the earlier lag. -/
private theorem lagPoint_shifted {c x : ℂ} {q i l j : ℕ}
    (hil : i ≤ l) (hlq : l ≤ q) (hj : j ≤ l - i) :
    lagPoint c (lagPoint c x q l) (l - i) j = lagPoint c x q (i + j) := by
  change (Exp.f c)^[l - i - j] ((Exp.f c)^[q - l] x) = (Exp.f c)^[q - (i + j)] x
  rw [← iterate_add_apply, show l - i - j + (q - l) = q - (i + j) by omega]

private theorem puzzleAdmissible_shifted {c x : ℂ} {Γ : Set ℂ} {q m i l : ℕ}
    (hΓ : PuzzleBoundary c Γ) (hadm : PuzzleAdmissible c Γ x q m)
    (hil : i ≤ l) (hlq : l ≤ q) :
    PuzzleAdmissible c Γ (lagPoint c x q l) (l - i) m := by
  intro j hj
  change lagPoint c (lagPoint c x q l) (l - i) j ∉ puzzleBoundaryAt c Γ (m + j)
  rw [lagPoint_shifted hil hlq hj]
  exact fun h => hadm (i + j) (by omega)
    (puzzleBoundaryAt_mono hΓ (by omega : m + j ≤ m + (i + j)) h)

open private lag_piece_data lag_piece_inclusion radius_ratio_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CGain
open private H_zero H_pos H_log from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLoss

private theorem puzzle_radius_gain_on_positive_heights (M : ℝ) :
    ∃ k > 0, ∀ {c x : ℂ} {Γ : Set ℂ} {q m n a b : ℕ},
      PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m → PuzzleAdmissible c Γ x q n →
      m ≤ n → a ≤ b → b ≤ q →
      (∀ j ∈ Finset.Ico a b, 0 < (lagHeight c Γ x q n j).toReal →
        (lagHeight c Γ x q m j).toReal ≤ M) →
      ∀ E : ℝ, 0 < E →
        E ≤ ∑ j ∈ Finset.Ico a b, (lagHeight c Γ x q n j).toReal ^ 2 →
      1 - Real.exp (-k * E) ≤ lagRadius c Γ x q n b / lagRadius c Γ x q m b := by
  obtain ⟨k, hk, hstep⟩ := puzzle_radius_gain_step M
  refine ⟨k, hk, ?_⟩
  intro c x Γ q m n a b hΓ hm hn hmn hab hb hheight E hE henergy
  let s := fun j => lagRadius c Γ x q n j / lagRadius c Γ x q m j
  let u := fun j => (lagHeight c Γ x q n j).toReal
  have hratio (j : ℕ) (hj : j ≤ q) : 0 < s j ∧ s j ≤ 1 := by
    obtain ⟨hVo, hVs, hVp, hz⟩ := lag_piece_data hΓ hn hj
    obtain ⟨hUo, hUs, hUp, _⟩ := lag_piece_data hΓ hm hj
    exact radius_ratio_bounds hVo hVs hVp hUo hUs hUp (lag_piece_inclusion hΓ hm hn hmn hj) hz
  have hstep' (j : ℕ) (hj : j ∈ Finset.Ico a b) :
      k * (1 - s j) * u j ^ 2 ≤ s (j + 1) - s j := by
    have hjq := (Finset.mem_Ico.mp hj).2.trans_le hb
    obtain ⟨_, hlog, hlocal⟩ := hstep hΓ hm hn hmn hjq
    rcases (show 0 ≤ u j from ENNReal.toReal_nonneg).eq_or_lt with hzero | hpos
    · have hH₀ : CLossDef.H 0 = 0 := H_zero
      have hH : 0 ≤ CLossDef.H (lagHeight c Γ x q m j).toReal := by
        rcases (show 0 ≤ (lagHeight c Γ x q m j).toReal from ENNReal.toReal_nonneg).eq_or_lt
          with hv | hv
        · rw [← hv, hH₀]
        · exact (H_pos hv).le
      change Real.log (s (j + 1) / s j) =
        CLossDef.H (lagHeight c Γ x q m j).toReal - CLossDef.H (u j) at hlog
      rw [← hzero, hH₀, sub_zero] at hlog
      have hquot : 1 ≤ s (j + 1) / s j :=
        (Real.log_nonneg_iff (div_pos (hratio _ hjq).1 (hratio _ hjq.le).1)).mp
          (hlog.symm ▸ hH)
      have hle := (le_div_iff₀ (hratio _ hjq.le).1).mp hquot
      simpa [← hzero] using sub_nonneg.mpr (show s j ≤ s (j + 1) by simpa using hle)
    · exact hlocal (hheight j hj hpos)
  exact ((radius_gain_accumulate (s := s) (u := u) hab hk (hratio _ (hab.trans hb)).1.le
    (fun j hj => (hratio j ((Finset.mem_Icc.mp hj).2.trans hb)).2) hstep').2
      E hE henergy).2

/-- The gain starts at the first positive lag of the shifted history. The
deeper pieces there are exactly the old pieces at the corresponding lags. -/
theorem shifted_puzzle_radius_lower_bound (M : ℝ) :
    ∃ k > 0, ∀ {c x : ℂ} {Γ : Set ℂ} {q m i l : ℕ},
      PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m → i < l → l ≤ q →
      let y := lagPoint c x q l
      let t := l - i
      (∀ j ∈ Finset.Ico 1 t, 0 < (lagHeight c Γ y t (m + i) j).toReal →
        (lagHeight c Γ y t m j).toReal ≤ M) →
      ∀ E : ℝ, 0 < E →
        E ≤ ∑ j ∈ Finset.Ico 1 t, (lagHeight c Γ y t (m + i) j).toReal ^ 2 →
      (1 - Real.exp (-k * E)) *
        Specs.YeChenExp.Geometry.conformalRadius (puzzlePiece c Γ (m + t) y) y ≤
        lagRadius c Γ x q m l := by
  obtain ⟨k, hk, hgain⟩ := puzzle_radius_gain_on_positive_heights M
  refine ⟨k, hk, ?_⟩
  intro c x Γ q m i l hΓ hadm hil hlq y t hheight E hE henergy
  have ht : 1 ≤ t := by dsimp [t]; omega
  have hdeep : PuzzleAdmissible c Γ y t (m + i) := by
    intro j hj
    change lagPoint c y t j ∉ puzzleBoundaryAt c Γ (m + i + j)
    rw [lagPoint_shifted hil.le hlq hj, Nat.add_assoc]
    exact hadm _ (by dsimp [t] at hj; omega)
  have hshallow : PuzzleAdmissible c Γ y t m :=
    puzzleAdmissible_shifted hΓ hadm hil.le hlq
  have hresult := hgain hΓ hshallow hdeep (Nat.le_add_right m i) ht (le_refl t) hheight
    E hE henergy
  have hyt : lagPoint c y t t = y := by simp [Specs.YeChenExp.CPuzzleDef.lagPoint]
  have hrpos : 0 < lagRadius c Γ y t m t := by
    have hdef := hshallow t le_rfl
    obtain ⟨ho, hsc, hp⟩ := puzzlePiece_domain hΓ hdef
    exact conformalRadius_pos (isRiemannComponent_of_domain ho.2.1 hsc hp
      (mem_connectedComponentIn hdef))
  have hres := (le_div_iff₀ hrpos).mp hresult
  change (1 - Real.exp (-k * E)) *
      Specs.YeChenExp.Geometry.conformalRadius (puzzlePiece c Γ (m + t) (lagPoint c y t t))
        (lagPoint c y t t) ≤
      Specs.YeChenExp.Geometry.conformalRadius (puzzlePiece c Γ (m + i + t) (lagPoint c y t t))
        (lagPoint c y t t) at hres
  rw [hyt, show m + i + t = m + l by dsimp [t]; omega] at hres
  exact hres

open private iterateChart_deriv_zero from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth

/-- At the center the transition derivative is the product of the loss
factors between the indicated lag and the source. -/
theorem sourceHyperbolicDeriv_zero_eq_product
    {c Γ m H} {n i : ℕ} (hΓ : PuzzleBoundary c Γ)
    (hadm : PuzzleAdmissible c Γ (H.x n) (H.q n) m) (hi : i ≤ H.q n)
    (hchart : ∀ j ≤ H.q n, Specs.YeChenExp.CHeightDef.IsLagRiemannPair c Γ (H.x n) (H.q n) m j
      (H.chart n j) (H.invChart n j)) :
    sourceHyperbolicDeriv c H n i 0 =
      ∏ j ∈ Finset.Ico i (H.q n),
        Specs.YeChenExp.CLossDef.B (lagHeight c Γ (H.x n) (H.q n) m j).toReal := by
  let r : ℕ → ℝ := fun _ => 1
  have hrad := sourceImage_deriv_norm_eq_radius_mul_hyperbolicDeriv (r := r) hΓ
    (by exact zero_lt_one) hadm hi hchart
  have hiter := iterateChart_deriv_zero hΓ hadm (le_refl (H.q n))
    (hchart _ le_rfl) hi
  have hmap : sourceImage c r H n i = (f c)^[H.q n - i] ∘ H.chart n (H.q n) := by
    funext z
    change (Exp.f c)^[H.q n - i] (H.chart n (H.q n) z) / ((1 : ℝ) : ℂ) = _
    rw [Complex.ofReal_one, div_one]
    rfl
  rw [hmap] at hrad
  change ‖deriv ((f c)^[H.q n - i] ∘ H.chart n (H.q n)) 0‖ =
    lagRadius c Γ (H.x n) (H.q n) m i * sourceHyperbolicDeriv c H n i 0 / 1 at hrad
  rw [div_one] at hrad
  have hpos : 0 < lagRadius c Γ (H.x n) (H.q n) m i := by
    have hdef := hadm i hi
    obtain ⟨ho, hsc, hp⟩ := puzzlePiece_domain hΓ hdef
    exact conformalRadius_pos (isRiemannComponent_of_domain ho.2.1 hsc hp
      (mem_connectedComponentIn hdef))
  exact mul_left_cancel₀ hpos.ne' (hrad.symm.trans hiter)

theorem sourceHyperbolicDeriv_zero_mul_product
    {c Γ m H} {n i l : ℕ} (hΓ : PuzzleBoundary c Γ)
    (hadm : PuzzleAdmissible c Γ (H.x n) (H.q n) m) (hil : i ≤ l) (hlq : l ≤ H.q n)
    (hchart : ∀ j ≤ H.q n, Specs.YeChenExp.CHeightDef.IsLagRiemannPair c Γ (H.x n) (H.q n) m j
      (H.chart n j) (H.invChart n j)) :
    sourceHyperbolicDeriv c H n i 0 =
      (∏ j ∈ Finset.Ico i l, Specs.YeChenExp.CLossDef.B
        (lagHeight c Γ (H.x n) (H.q n) m j).toReal) * sourceHyperbolicDeriv c H n l 0 := by
  rw [sourceHyperbolicDeriv_zero_eq_product hΓ hadm (hil.trans hlq) hchart,
    sourceHyperbolicDeriv_zero_eq_product hΓ hadm hlq hchart]
  exact (Finset.prod_Ico_consecutive _ hil hlq).symm

/-- The loss has a quadratic upper bound throughout the nonnegative axis. -/
private theorem loss_le_quadratic : ∃ C > 0, ∀ u : ℝ, 0 ≤ u → CLossDef.H u ≤ C * u ^ 2 := by
  obtain ⟨_, C₀, _, hC₀, hquad⟩ := H_quadratic_on 1 zero_le_one
  refine ⟨max C₀ 1, hC₀.trans_le (le_max_left _ _), ?_⟩
  intro u hu
  by_cases hs : u ≤ 1
  · exact (hquad u ⟨hu, hs⟩).2.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg u))
  · have h₁ := le_of_lt (lt_of_not_ge hs)
    have hpos := zero_lt_one.trans_le h₁
    rw [show CLossDef.H u = Real.log (Real.sinh u / u) from H_log hpos.ne']
    have hbound : Real.sinh u ≤ Real.exp u := by
      rw [Real.sinh_eq]
      linarith only [Real.exp_pos u, Real.exp_pos (-u)]
    calc
      Real.log (Real.sinh u / u) ≤ Real.log (Real.exp u) :=
        Real.log_le_log (div_pos (Real.sinh_pos_iff.mpr hpos) hpos)
          ((div_le_iff₀ hpos).mpr (hbound.trans (le_mul_of_one_le_right (Real.exp_pos u).le h₁)))
      _ = u := Real.log_exp u
      _ ≤ 1 * u ^ 2 := by nlinarith only [mul_nonneg hu (sub_nonneg.mpr h₁)]
      _ ≤ max C₀ 1 * u ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg u)

/-- A uniform positive gap between the center derivatives imposes a positive
amount of quadratic height energy on the intervening interval. -/
theorem source_center_gap_energy_lower_bound (δ : ℝ)
    (hδ : 0 < δ) (hδ₁ : δ < 1) :
    ∃ E > 0, ∀ {c Γ m H} {n i l : ℕ}, PuzzleBoundary c Γ →
      PuzzleAdmissible c Γ (H.x n) (H.q n) m → i ≤ l → l ≤ H.q n →
      (∀ j ≤ H.q n, Specs.YeChenExp.CHeightDef.IsLagRiemannPair c Γ (H.x n) (H.q n) m j
        (H.chart n j) (H.invChart n j)) →
      δ ≤ sourceHyperbolicDeriv c H n l 0 - sourceHyperbolicDeriv c H n i 0 →
      E ≤ ∑ j ∈ Finset.Ico i l, (lagHeight c Γ (H.x n) (H.q n) m j).toReal ^ 2 := by
  obtain ⟨C, hC, hquad⟩ := loss_le_quadratic
  refine ⟨-Real.log (1 - δ) / C, div_pos (neg_pos.mpr (Real.log_neg (by linarith) (by linarith))) hC, ?_⟩
  intro c Γ m H n i l hΓ hadm hil hlq hchart hgap
  let u := fun j => (lagHeight c Γ (H.x n) (H.q n) m j).toReal
  let b := fun j => Specs.YeChenExp.CLossDef.B (u j)
  let P := ∏ j ∈ Finset.Ico i l, b j
  have hb (j : ℕ) : 0 < b j := by
    have hu : 0 ≤ u j := ENNReal.toReal_nonneg
    by_cases hn : u j = 0
    · simp [b, Specs.YeChenExp.CLossDef.B, hn]
    · have hp := lt_of_le_of_ne hu (Ne.symm hn)
      simpa [b, Specs.YeChenExp.CLossDef.B, hn] using div_pos hp (Real.sinh_pos_iff.mpr hp)
  have hP : 0 < P := Finset.prod_pos fun j _ => hb j
  have hfact : sourceHyperbolicDeriv c H n i 0 = P * sourceHyperbolicDeriv c H n l 0 :=
    sourceHyperbolicDeriv_zero_mul_product hΓ hadm hil hlq hchart
  obtain ⟨hhol, hmaps, hcenter⟩ := sourceTransition_on_disk c Γ m H n l hlq hadm
    (hchart _ le_rfl) (hchart l hlq)
  have hz : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hder := D12Complex.SchwarzPick.derivative_le _ hhol hmaps 0 hz
  have hLambdaEq : sourceHyperbolicDeriv c H n l 0 = ‖deriv (sourceTransition c H n l) 0‖ := by
    change (1 - ‖(0 : ℂ)‖ ^ 2) * ‖deriv (sourceTransition c H n l) 0‖ /
      (1 - ‖sourceTransition c H n l 0‖ ^ 2) = _
    simp [hcenter]
  have hupper : sourceHyperbolicDeriv c H n l 0 ≤ 1 := by
    rw [hLambdaEq]
    simpa [hcenter] using hder
  have hlower : 0 ≤ sourceHyperbolicDeriv c H n l 0 := hLambdaEq.symm ▸ norm_nonneg _
  have hprod : δ ≤ (1 - P) * sourceHyperbolicDeriv c H n l 0 := by
    rw [hfact] at hgap
    nlinarith only [hgap]
  have hdeficit : 0 ≤ 1 - P := by
    by_contra! hnegative
    exact (not_lt_of_ge ((mul_nonpos_of_nonpos_of_nonneg hnegative.le hlower))) (hδ.trans_le hprod)
  have hPupper : P ≤ 1 - δ := by
    have he := mul_le_mul_of_nonneg_left hupper hdeficit
    linarith only [hprod, he]
  have hlog : Real.log P ≤ Real.log (1 - δ) := Real.log_le_log hP hPupper
  have hsum : -Real.log P = ∑ j ∈ Finset.Ico i l, Specs.YeChenExp.CLossDef.H (u j) := by
    rw [show P = ∏ j ∈ Finset.Ico i l, b j by rfl, Real.log_prod (fun j _ => (hb j).ne'),
      ← Finset.sum_neg_distrib]
    rfl
  have henergy : (∑ j ∈ Finset.Ico i l, Specs.YeChenExp.CLossDef.H (u j)) ≤
      C * ∑ j ∈ Finset.Ico i l, (u j) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hquad (u j) ENNReal.toReal_nonneg
  apply (div_le_iff₀ hC).mpr
  rw [mul_comm]
  linarith only [hlog, hsum, henergy]

/-- The constant-location argument from a strict earlier center derivative
and shallow height bounds at the positive-height steps of the deeper history. -/
theorem constant_source_image_mem_closedSingularSet_of_height_bounds
    (hlate : Specs.YeChenExp.MLateDerivatives.source_cap_late_derivatives_type)
    (hdown : Specs.YeChenExp.MTimeSum.mem_effectiveTimes_of_le_type)
    (hsum : Specs.YeChenExp.MTimeSum.sum_mem_effectiveTimes_type)
    {c μ Γ U r m H G₀ i p} (hcap : HasForbiddenCap c μ Γ U r m H G₀)
    (hi : i ∈ Specs.YeChenExp.Scales.effectiveTimes c U r)
    (hG : IsSourceImageLimit c U r H i (fun _ => sphereFinite p))
    (hstrict : sourceHyperbolicDerivLimit c U H (fun n => i n + 1) 0 < 1)
    (hheight : ∀ l : ℕ → ℕ, (∀ᶠ n in freeFilter U, i n + 1 < l n ∧ l n < H.q n) →
      ∃ M : ℝ, ∀ᶠ n in freeFilter U, ∀ j ∈ Finset.Ico 1 (l n - i n),
        0 < (lagHeight c Γ (lagPoint c (H.x n) (H.q n) (l n))
          (l n - i n) (m + i n) j).toReal →
        (lagHeight c Γ (lagPoint c (H.x n) (H.q n) (l n)) (l n - i n) m j).toReal ≤ M) :
    p ∈ closedSingularSet c U r := by
  let t := fun n => i n + 1
  have hh := hcap.1
  have hΓ := hh.2.1
  have htwo := effectiveTime_add_fixed hsum hh.1 hΓ.1 hh.2.2.1 hi 2
  obtain ⟨δ, _, horder, hl, hgap⟩ :=
    exists_cutoff_with_larger_center_derivative hlate hcap htwo hstrict
  let l := cutoffTime c r (δ : ℝ)
  have horder' : ∀ᶠ n in freeFilter U, i n + 1 < l n ∧ l n < H.q n :=
    horder.mono fun n hn => ⟨Nat.lt_of_succ_le hn.1, hn.2⟩
  obtain ⟨M, hMheight⟩ := hheight l horder'
  have hz : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have htlim := tendsto_sourceHyperbolicDeriv c μ Γ U r m H hh t
    (horder'.mono fun n hn => ⟨Nat.succ_pos _, le_of_lt (hn.1.trans hn.2)⟩) 0 hz
  have hllim := tendsto_sourceHyperbolicDeriv c μ Γ U r m H hh l
    (horder'.mono fun n hn => ⟨by omega, hn.2.le⟩) 0 hz
  let e := min ((sourceHyperbolicDerivLimit c U H l 0 -
    sourceHyperbolicDerivLimit c U H t 0) / 2) (1 / 2)
  have hgap' : sourceHyperbolicDerivLimit c U H t 0 < sourceHyperbolicDerivLimit c U H l 0 :=
    hgap
  have he : 0 < e := lt_min (half_pos (sub_pos.mpr hgap')) (by norm_num)
  have he₁ : e < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hgapEv := (hllim.sub htlim).eventually_const_lt
    ((min_le_left _ _).trans_lt (half_lt_self (sub_pos.mpr hgap')) : e <
      sourceHyperbolicDerivLimit c U H l 0 - sourceHyperbolicDerivLimit c U H t 0)
  obtain ⟨E, hE, henergy⟩ := source_center_gap_energy_lower_bound e he he₁
  obtain ⟨k, hk, hgain⟩ := shifted_puzzle_radius_lower_bound M
  have hσ : 0 < 1 - Real.exp (-k * E) := by
    rw [sub_pos, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by nlinarith only [mul_pos hk hE])
  apply constant_source_image_mem_closedSingularSet_of_radius_lower_bound (l := l) hdown hh hG hl
    (horder'.mono fun n hn => ⟨by omega, hn.2.le⟩) hσ he
  filter_upwards [horder', hMheight, hgapEv, hh.2.2.2.1] with n hord hheightn hgapn hcharts
  have htl : t n ≤ l n := Nat.le_of_lt hord.1
  have hq : l n ≤ H.q n := hord.2.le
  have hnonnegative : 0 ≤ sourceHyperbolicDeriv c H n (t n) 0 := by
    have h₀ := (sourceTransition_on_disk c Γ m H n (t n) (htl.trans hq) hcharts.2.1
      (hcharts.2.2 _ le_rfl) (hcharts.2.2 _ (htl.trans hq))).2.2
    change 0 ≤ (1 - ‖(0 : ℂ)‖ ^ 2) * ‖deriv (sourceTransition c H n (t n)) 0‖ /
      (1 - ‖sourceTransition c H n (t n) 0‖ ^ 2)
    simp [h₀]
  refine ⟨by linarith only [hgapn, hnonnegative], ?_⟩
  have hEn := henergy hΓ hcharts.2.1 htl hq hcharts.2.2 hgapn.le
  have hshift : ∀ j ∈ Finset.Ico 1 (l n - i n),
      lagHeight c Γ (lagPoint c (H.x n) (H.q n) (l n)) (l n - i n) (m + i n) j =
      lagHeight c Γ (H.x n) (H.q n) m (i n + j) := by
    intro j hj
    have hjle := (Finset.mem_Ico.mp hj).2.le
    simp only [lagHeight, Specs.YeChenExp.CPuzzleDef.lagPiece,
      lagPoint_shifted (show i n ≤ l n by omega) hq hjle, Nat.add_assoc]
  apply hgain hΓ hcharts.2.1 (by omega : i n < l n) hq hheightn E hE
  calc
    E ≤ ∑ j ∈ Finset.Ico (i n + 1) (l n),
        (lagHeight c Γ (H.x n) (H.q n) m j).toReal ^ 2 := hEn
    _ = ∑ j ∈ Finset.Ico 1 (l n - i n),
        (lagHeight c Γ (lagPoint c (H.x n) (H.q n) (l n)) (l n - i n) (m + i n) j).toReal ^ 2 := by
      have hadd : l n - i n + i n = l n := by omega
      have hsum' := Finset.sum_Ico_add (fun j : ℕ =>
        (lagHeight c Γ (H.x n) (H.q n) m j).toReal ^ 2) 1 (l n - i n) (i n)
      rw [hadd, Nat.add_comm 1 (i n)] at hsum'
      rw [← hsum']
      exact Finset.sum_congr rfl fun j hj => by rw [hshift j hj]

/-- The positive-lag part of the singular-orbit scale estimate applies to
the shallower history, uniformly in the choice of the later lag. -/
private theorem constant_source_height_bounds
    (hscale : M141.singular_orbit_scale_type)
    {c μ Γ U r m H i p} (hh : IsSourceDiskHistory c μ Γ U r m H)
    (hG : IsSourceImageLimit c U r H i (fun _ => sphereFinite p)) :
    ∀ l : ℕ → ℕ, (∀ᶠ n in freeFilter U, i n + 1 < l n ∧ l n < H.q n) →
      ∃ M : ℝ, ∀ᶠ n in freeFilter U,
        ∀ j ∈ Finset.Ico 1 (l n - i n),
          (lagHeight c Γ (lagPoint c (H.x n) (H.q n) (l n)) (l n - i n) m j).toReal ≤ M := by
  obtain ⟨a, ha, hpositive⟩ := hh.2.2.2.2.2.1
  have hcenter := (tendsto_rescaled_mark_at_constant_source_image hh hG).norm.eventually_lt_const
    (lt_add_one ‖p‖)
  let C := ‖p‖ + 1
  let K := max 1 (C / a)
  have hK : 1 ≤ K := le_max_left _ _
  have hKa : C ≤ K * a := (div_le_iff₀ ha).mp (le_max_right _ _)
  obtain ⟨_, _, _, _, _, _, _, hheights⟩ := hscale c μ Γ hh.1 hh.2.1
  obtain ⟨M, hM, hbound⟩ := hheights K hK
  intro l hl
  refine ⟨M, ?_⟩
  filter_upwards [hl, hh.2.2.2.1, hpositive, hcenter] with n hn hadm hpos hc
  have hr := hh.2.2.1.1 n
  have hcenter' : ‖lagPoint c (H.x n) (H.q n) (i n)‖ ≤ (‖p‖ + 1) * r n := by
    change ‖lagPoint c (H.x n) (H.q n) (i n) / (r n : ℂ)‖ < ‖p‖ + 1 at hc
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at hc
    exact (div_lt_iff₀ hr).mp hc |>.le
  have hcompare {w : ℂ} {j : ℕ} (hw : ‖w‖ ≤ C * r n)
      (hj : 1 ≤ j) (hjq : j ≤ H.q n) :
      ‖w‖ ≤ K * ‖lagPoint c (H.x n) (H.q n) j‖ :=
    calc
      ‖w‖ ≤ C * r n := hw
      _ ≤ (K * a) * r n := mul_le_mul_of_nonneg_right hKa hr.le
      _ = K * (a * r n) := mul_assoc _ _ _
      _ ≤ K * ‖lagPoint c (H.x n) (H.q n) j‖ :=
        mul_le_mul_of_nonneg_left (hpos j hj hjq) (zero_le_one.trans hK)
  have htoReal {b : ℝ≥0∞} (hb : b ≤ ENNReal.ofReal M) : b.toReal ≤ M :=
    ENNReal.toReal_le_of_le_ofReal hM.le hb
  intro j hj
  have hji := Finset.mem_Ico.mp hj
  have hil : i n ≤ l n := by omega
  have hshift := puzzleAdmissible_shifted hh.2.1 hadm.2.1 hil hn.2.le
  apply htoReal (hbound _ _ _ _ hshift hji.1 hji.2.le (Or.inr hji.2) ?_).2
  change ‖lagPoint c (lagPoint c (H.x n) (H.q n) (l n)) (l n - i n) 0‖ ≤
    K * ‖lagPoint c (lagPoint c (H.x n) (H.q n) (l n)) (l n - i n) j‖
  rw [lagPoint_shifted hil hn.2.le (Nat.zero_le _), Nat.add_zero,
    lagPoint_shifted hil hn.2.le hji.2.le]
  exact hcompare hcenter'
    (by omega) (by omega)

private theorem source_center_bound_of_radial_decay
    (hradial : MRadialDecay.source_cap_radial_decay_type)
    {c μ Γ U r m H G₀ t} (hcap : HasForbiddenCap c μ Γ U r m H G₀)
    (ht : t ∈ Scales.effectiveTimes c U r)
    (horder : ∀ᶠ n in freeFilter U, 1 ≤ t n ∧ t n ≤ H.q n) :
    sourceHyperbolicDerivLimit c U H t 0 < 1 := by
  obtain ⟨ξ, hξ, s, hs, hs₁, _, hinj, hdisj⟩ := hcap.2.2
  obtain ⟨I, ρ, _, _, ζ, _, _, w, _, _, _, htall, _⟩ :=
    hradial c μ Γ U r m H G₀ hcap ξ hξ s hs hs₁ hinj hdisj
  obtain ⟨Ψ, _, _, _, _, _, _, _, hstrict⟩ := htall t ht horder
  exact hstrict

/-- Reduction to the earlier radial-decay and positive-lag height estimates.
Both estimates are explicit inputs to this intermediate result. -/
theorem constant_source_location_of_radial_decay_and_orbit_scale
    (hlate : MLateDerivatives.source_cap_late_derivatives_type)
    (hdown : MTimeSum.mem_effectiveTimes_of_le_type)
    (hsum : MTimeSum.sum_mem_effectiveTimes_type)
    (hradial : MRadialDecay.source_cap_radial_decay_type)
    (hscale : M141.singular_orbit_scale_type) :
    MConstantLocation.source_cap_constant_location_type := by
  intro c μ Γ U r m H G₀ hcap i p hi horder hG
  have hh := hcap.1
  have ht := effectiveTime_add_fixed hsum hh.1 hh.2.1.1 hh.2.2.1 hi 1
  have htorder : ∀ᶠ n in freeFilter U, 1 ≤ i n + 1 ∧ i n + 1 ≤ H.q n :=
    horder.mono fun _ hn => ⟨Nat.succ_pos _, hn.2⟩
  exact constant_source_image_mem_closedSingularSet_of_height_bounds hlate hdown hsum
    hcap hi hG (source_center_bound_of_radial_decay hradial hcap ht htorder)
    (by
      intro l hl
      obtain ⟨M, hM⟩ := constant_source_height_bounds hscale hh hG l hl
      exact ⟨M, hM.mono fun _ hn j hj _ => hn j hj⟩)


private theorem chart_growth_on_subdisk {χ : ℂ → ℂ} (hχ : UnivalentOn unitDisk χ)
    (hd : deriv χ 0 ≠ 0) {a : ℝ} (ha : a < 1) :
    ∀ z ∈ Metric.ball (0 : ℂ) a,
      ‖χ z - χ 0‖ ≤ ‖z‖ * ‖deriv χ 0‖ / (1 - a) ^ 2 := by
  let F := fun z => (χ z - χ 0) / deriv χ 0
  have hf : UnivalentOn unitDisk F := by
    refine ⟨⟨hχ.1.1, fun z hz => ((hχ.1.2 z hz).sub_const _).div_const _⟩, ?_⟩
    intro z hz w hw he
    exact hχ.2 hz hw (sub_left_inj.mp ((div_left_inj' hd).mp he))
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hf' : deriv F 0 = 1 := by
    rw [(((hχ.1.2 0 hzero).hasDerivAt.sub_const _).div_const _).deriv, div_self hd]
  intro z hz
  have hz' : ‖z‖ < a := by simpa [dist_zero_right] using hz
  have hzn : ‖z‖ < 1 := hz'.trans ha
  have hg := (koebe_growth F hf (by simp [F]) hf' z
    (Metric.mem_ball.mpr (by simpa [dist_zero_right] using hzn))).2
  change ‖(χ z - χ 0) / deriv χ 0‖ ≤ ‖z‖ / (1 - ‖z‖) ^ 2 at hg
  rw [norm_div] at hg
  have hp := norm_pos_iff.mpr hd
  have hden : (1 - a)^2 ≤ (1 - ‖z‖)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  calc
    ‖χ z - χ 0‖ ≤ (‖z‖ / (1 - ‖z‖) ^ 2) * ‖deriv χ 0‖ := (div_le_iff₀ hp).mp hg
    _ ≤ (‖z‖ / (1 - a) ^ 2) * ‖deriv χ 0‖ := by
      apply mul_le_mul_of_nonneg_right _ hp.le
      exact div_le_div₀ (by norm_num) le_rfl (by positivity) hden
    _ = ‖z‖ * ‖deriv χ 0‖ / (1 - a) ^ 2 := by ring

open private lagComponent lagPoint_mem from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth

private theorem lagRadius_eq_chart_deriv {c Γ x q m j χ ψ}
    (hΓ : PuzzleBoundary c Γ) (hadm : PuzzleAdmissible c Γ x q m) (hj : j ≤ q)
    (hpair : CHeightDef.IsLagRiemannPair c Γ x q m j χ ψ) :
    lagRadius c Γ x q m j = ‖deriv χ 0‖ := by
  obtain ⟨hR, hc⟩ := lagComponent hΓ hadm hj (lagPoint_mem hadm hj)
  have hp : BiholomorphicPair unitDisk (lagPiece c Γ x q m j) χ ψ := hpair.1
  exact conformalRadius_eq_norm_deriv hR (hc.symm ▸ hp) hpair.2

/-- If the chart at an intermediate lag fits in the inverse of a terminal
disk, its restriction lifts to every later puzzle chart over that disk. -/
private theorem center_derivative_lower_of_inverse_disk
    {c Γ r m H} {n i t l : ℕ} {a R : ℝ}
    (hΓ : PuzzleBoundary c Γ) (hr : 0 < r n)
    (hadm : PuzzleAdmissible c Γ (H.x n) (H.q n) m)
    (hit : i ≤ t) (htl : t ≤ l) (hlq : l ≤ H.q n)
    (hchart : ∀ j ≤ H.q n, CHeightDef.IsLagRiemannPair c Γ (H.x n) (H.q n) m j
      (H.chart n j) (H.invChart n j))
    (ha : 0 < a) (ha₁ : a < 1) (hR : 0 < R)
    (havoid : ∀ j < l - i, Exp.a c j ∉
      Metric.ball (lagPoint c (H.x n) (H.q n) i) R)
    (hsmall : 4 * r n * ‖deriv (sourceImage c r H n i) 0‖ <
      (1 - a) ^ 2 * R * sourceHyperbolicDeriv c H n t 0) :
    a * sourceHyperbolicDeriv c H n l 0 ≤ sourceHyperbolicDeriv c H n t 0 := by
  let y := fun j => lagPoint c (H.x n) (H.q n) j
  let F := fun j => (f c)^[j - i]
  let D := Metric.ball (y i) R
  let A := Metric.ball (0 : ℂ) a
  have hq := htl.trans hlq
  have hcenter : ∀ j, i ≤ j → j ≤ H.q n → F j (y j) = y i :=
    fun j hj hjq => iterate_lagPoint c (H.x n) hj hjq
  have hDt : y i ∈ D := Metric.mem_ball_self hR
  obtain ⟨P, hP, _, _⟩ := MarkedLog.exists_markedInverseBranch hΓ.1
    (ball_domain (y i) hR) (ball_simplyConnected (y i) hR)
    (fun j hj => havoid j (hj.trans_le (Nat.sub_le_sub_right htl i))) hDt
    (hcenter t hit hq)
  obtain ⟨Q, hQ, _, _⟩ := MarkedLog.exists_markedInverseBranch hΓ.1
    (ball_domain (y i) hR) (ball_simplyConnected (y i) hR) havoid hDt
    (hcenter l (hit.trans htl) hlq)
  have hderInv {j : ℕ} {J : ℂ → ℂ}
      (hJ : Specs.YeChenExp.MarkedLog.IsMarkedInverseBranch c D (j-i) (y i) (y j) J) :
      ‖deriv (F j) (y j)‖ * ‖deriv J (y i)‖ = 1 := by
    have heq : F j ∘ J =ᶠ[𝓝 (y i)] id :=
      Filter.mem_of_superset (Metric.ball_mem_nhds _ hR) hJ.2.2.2
    have he := heq.deriv_eq
    rw [deriv_comp _ (hasDerivAt_iterate c (j-i) _).differentiableAt
      (hJ.2.2.1.1.2 _ hDt), deriv_id, hJ.2.1] at he
    simpa [norm_mul] using congrArg norm he
  have hp := hderInv hP
  have hqinv := hderInv hQ
  have hz : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hza : (0 : ℂ) ∈ A := Metric.mem_ball_self ha
  have hAsub : A ⊆ unitDisk := Metric.ball_subset_ball ha₁.le
  have htchart := hchart t hq
  have hlchart := hchart l hlq
  have htRadius := lagRadius_eq_chart_deriv hΓ hadm hq htchart
  have hlRadius := lagRadius_eq_chart_deriv hΓ hadm hlq hlchart
  have heq (j : ℕ) (hij : i ≤ j) (hjq : j ≤ H.q n) :
      r n * ‖deriv (sourceImage c r H n i) 0‖ =
        (‖deriv (F j) (y j)‖ * lagRadius c Γ (H.x n) (H.q n) m j) *
        sourceHyperbolicDeriv c H n j 0 := by
    rw [sourceImage_deriv_norm_iterate hr hij hjq hchart,
      sourceImage_deriv_norm_eq_radius_mul_hyperbolicDeriv hΓ hr hadm hjq hchart]
    change r n * (‖deriv (F j) (y j)‖ * _) = _
    field_simp
  have hdt : 0 < sourceHyperbolicDeriv c H n t 0 := by
    by_contra! hbad
    have hmul := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ (1 - a) ^ 2 * R from mul_nonneg (sq_nonneg _) hR.le) hbad
    linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hr.le)
      (norm_nonneg (deriv (sourceImage c r H n i) 0))]
  have hfit : ‖deriv (H.chart n t) 0‖ / (1-a)^2 < R * ‖deriv P (y i)‖ / 4 := by
    have hp_pos : 0 < ‖deriv P (y i)‖ := by
      by_contra! h
      rw [le_antisymm h (norm_nonneg _), mul_zero] at hp
      norm_num at hp
    have hs := hsmall
    rw [mul_assoc (4 : ℝ), heq t hit hq, htRadius] at hs
    have hcancel := lt_of_mul_lt_mul_right (by simpa only [mul_assoc] using hs :
      (4 * (‖deriv (F t) (y t)‖ * ‖deriv (H.chart n t) 0‖)) *
        sourceHyperbolicDeriv c H n t 0 <
      ((1-a)^2 * R) * sourceHyperbolicDeriv c H n t 0) hdt.le
    apply (div_lt_iff₀ (sq_pos_of_pos (sub_pos.mpr ha₁))).mpr
    have hm := mul_lt_mul_of_pos_right hcancel hp_pos
    nlinarith only [hm, hp, show
      (4 * (‖deriv (F t) (y t)‖ * ‖deriv (H.chart n t) 0‖)) * ‖deriv P (y i)‖ =
        4 * ‖deriv (H.chart n t) 0‖ by
      rw [show (4 * (‖deriv (F t) (y t)‖ * ‖deriv (H.chart n t) 0‖)) * ‖deriv P (y i)‖ =
        4 * ‖deriv (H.chart n t) 0‖ * (‖deriv (F t) (y t)‖ * ‖deriv P (y i)‖) by ring,
        hp, mul_one]]
  have hmap : MapsTo (F t ∘ H.chart n t) A D := by
    intro z hzA
    have hg := chart_growth_on_subdisk ⟨htchart.1.1, htchart.1.2.2.2.2.1.injOn⟩
      (noncritical_of_pair htchart.1 hz) ha₁ z hzA
    have hball : H.chart n t z ∈ disk (P (y i)) (R * ‖deriv P (y i)‖ / 4) := by
      change dist (H.chart n t z) (P (y i)) < _
      rw [hP.2.1, ← show H.chart n t 0 = y t from htchart.2, dist_eq_norm]
      refine hg.trans_lt (lt_of_le_of_lt ?_ hfit)
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp (hAsub hzA)).le
    obtain ⟨v, hv, he⟩ := quarter P (y i) R hR hP.2.2.1 hball
    rw [comp_apply, ← he]
    rw [show F t (P v) = v from hP.2.2.2 hv]
    exact hv
  let K := Q ∘ F t ∘ H.chart n t
  have hK0 : K 0 = y l := by
    change Q (F t (H.chart n t 0)) = y l
    rw [htchart.2, hcenter t hit hq, hQ.2.1]
  have hKh : ∀ z ∈ A, DifferentiableAt ℂ K z := by
    intro z hzA
    exact (hQ.2.2.1.1.2 _ (hmap hzA)).comp z
      ((hasDerivAt_iterate c (t-i) _).differentiableAt.comp z
        (htchart.1.1.2 _ (hAsub hzA)))
  have hKmap : MapsTo K A (lagPiece c Γ (H.x n) (H.q n) m l) := by
    apply mapsTo_iff_image_subset.mpr
    apply ((convex_ball _ _).isPreconnected.image K
      (fun z h => (hKh z h).continuousAt.continuousWithinAt)).subset_connectedComponentIn
    · exact ⟨0, hza, hK0⟩
    · rintro w ⟨z, hzA, rfl⟩
      have hm := connectedComponentIn_subset _ _ (htchart.1.2.2.1 (hAsub hzA))
      change (f c)^[m + t] (H.chart n t z) ∉ Γ at hm
      have he : F l (K z) = F t (H.chart n t z) := hQ.2.2.2 (hmap hzA)
      change (f c)^[m + l] (K z) ∉ Γ
      rw [show m + l = (m+i) + (l-i) by omega, iterate_add_apply]
      change (f c)^[m+i] (F l (K z)) ∉ Γ
      rw [he]
      change (f c)^[m+i] ((f c)^[t-i] (H.chart n t z)) ∉ Γ
      rwa [← iterate_add_apply, show m+i+(t-i) = m+t by omega]
  let L := H.invChart n l ∘ K
  have hL0 : L 0 = 0 := by
    change H.invChart n l (K 0) = 0
    rw [hK0, ← show H.chart n l 0 = y l from hlchart.2]
    exact hlchart.1.2.2.2.2.1 hz
  have hLmap := hlchart.1.2.2.2.1.comp hKmap
  have hLd (z : ℂ) (hzA : z ∈ A) : DifferentiableAt ℂ L z :=
    (hlchart.1.2.1.2 _ (hKmap hzA)).comp z (hKh z hzA)
  have hSch := Complex.norm_deriv_le_div_of_mapsTo_ball
    (fun z hzA => (hLd z hzA).differentiableWithinAt)
    (show MapsTo L A (Metric.closedBall (L 0) 1) from by
      rw [hL0]
      exact hLmap.mono_right Metric.ball_subset_closedBall) ha
  have hKder : ‖deriv K 0‖ =
      ‖deriv Q (y i)‖ * ‖deriv (F t) (y t)‖ * ‖deriv (H.chart n t) 0‖ := by
    have hF : DifferentiableAt ℂ (F t) (H.chart n t 0) :=
      (hasDerivAt_iterate c (t-i) _).differentiableAt
    have hFt := hF.hasDerivAt.comp 0 (htchart.1.1.2 _ hz).hasDerivAt
    have hh := ((hQ.2.2.1.1.2 _ (hmap hza)).hasDerivAt.comp 0 hFt).deriv
    change deriv K 0 = deriv Q (F t (H.chart n t 0)) *
      (deriv (F t) (H.chart n t 0) * deriv (H.chart n t) 0) at hh
    rw [hh, show H.chart n t 0 = y t from htchart.2, hcenter t hit hq, norm_mul, norm_mul,
      mul_assoc]
  have hcomp : H.chart n l ∘ L =ᶠ[𝓝 0] K :=
    Filter.mem_of_superset (Metric.ball_mem_nhds _ ha) fun z hzA =>
      hlchart.1.2.2.2.2.2 (hKmap hzA)
  have hrad : ‖deriv K 0‖ = ‖deriv (H.chart n l) 0‖ * ‖deriv L 0‖ := by
    rw [← hcomp.deriv_eq, deriv_comp _ (hL0.symm ▸ hlchart.1.1.2 0 hz) (hLd 0 hza),
      hL0, norm_mul]
  have hle : a * (‖deriv (F t) (y t)‖ * lagRadius c Γ (H.x n) (H.q n) m t) ≤
      ‖deriv (F l) (y l)‖ * lagRadius c Γ (H.x n) (H.q n) m l := by
    have hs := (le_div_iff₀ ha).mp hSch
    have hm := mul_le_mul_of_nonneg_left hs
      (mul_nonneg (norm_nonneg (deriv (F l) (y l))) (norm_nonneg (deriv (H.chart n l) 0)))
    rw [htRadius, hlRadius]
    calc
      _ = (‖deriv (F l) (y l)‖ * ‖deriv K 0‖) * a := by
        rw [hKder]
        calc
          _ = (‖deriv (F l) (y l)‖ * ‖deriv Q (y i)‖) *
            (a * (‖deriv (F t) (y t)‖ * ‖deriv (H.chart n t) 0‖)) := by rw [hqinv, one_mul]
          _ = _ := by ring
      _ ≤ _ := by
        rw [hrad]
        simpa only [mul_assoc, mul_one] using hm
  have hlt : 0 < ‖deriv (F t) (y t)‖ * lagRadius c Γ (H.x n) (H.q n) m t := by
    rw [htRadius]
    exact mul_pos (norm_pos_iff.mpr ((iterate_conformal hΓ.1 (t-i)).2 _ (mem_univ _)))
      (norm_pos_iff.mpr (noncritical_of_pair htchart.1 hz))
  have hln : 0 ≤ sourceHyperbolicDeriv c H n l 0 := by
    have hh := (sourceTransition_on_disk c Γ m H n l hlq hadm (hchart _ le_rfl) hlchart).2.2
    change 0 ≤ (1 - ‖(0 : ℂ)‖ ^ 2) * ‖deriv (sourceTransition c H n l) 0‖ /
      (1 - ‖sourceTransition c H n l 0‖ ^ 2)
    simp [hh]
  apply le_of_mul_le_mul_left ?_ hlt
  calc
    _ = (a * (‖deriv (F t) (y t)‖ * lagRadius c Γ (H.x n) (H.q n) m t)) *
        sourceHyperbolicDeriv c H n l 0 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hle hln).trans_eq ((heq l (hit.trans htl) hlq).symm.trans
      (heq t hit hq))

/-- At a finite constant limit outside the closed singular set, every later
effective lag with a positive limiting center derivative has that derivative
at least one. This uses inverse continuation over the constant value. -/
theorem source_center_ge_one_of_constant_outside_singularSet
    (hlate : MLateDerivatives.source_cap_late_derivatives_type)
    (hdown : MTimeSum.mem_effectiveTimes_of_le_type)
    {c μ Γ U r m H G₀ i p t}
    (hcap : HasForbiddenCap c μ Γ U r m H G₀)
    (hG : IsSourceImageLimit c U r H i (fun _ => sphereFinite p))
    (hp : p ∉ closedSingularSet c U r)
    (ht : t ∈ Scales.effectiveTimes c U r)
    (hit : ∀ᶠ n in freeFilter U, 1 ≤ t n ∧ i n ≤ t n)
    (hpos : 0 < sourceHyperbolicDerivLimit c U H t 0) :
    1 ≤ sourceHyperbolicDerivLimit c U H t 0 := by
  let L := sourceHyperbolicDerivLimit c U H t 0
  by_contra! hlt
  let a := (L + 1) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  have ha₁ : a < 1 := by dsimp [a]; linarith
  have hLa : L < a := by dsimp [a]; linarith
  -- Use the same cutoff selection argument at the larger threshold L / a
  -- to obtain a strict gap even after restricting the source chart.
  obtain ⟨δ', _, horder', hl', hgap'⟩ :=
    exists_cutoff_with_larger_center_derivative_above hlate hcap ht
      (show L / a < 1 from (div_lt_one ha).mpr hLa)
  let l := cutoffTime c r (δ' : ℝ)
  have hh := hcap.1
  have hz : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have htpos : ∀ᶠ n in freeFilter U, 1 ≤ t n ∧ t n ≤ H.q n :=
    (hit.and horder').mono fun _ hn => ⟨hn.1.1, hn.2.1.trans hn.2.2.le⟩
  have hlpos : ∀ᶠ n in freeFilter U, 1 ≤ l n ∧ l n ≤ H.q n :=
    (hit.and horder').mono fun _ hn => ⟨hn.1.1.trans hn.2.1, hn.2.2.le⟩
  have htlim := tendsto_sourceHyperbolicDeriv c μ Γ U r m H hh t htpos 0 hz
  have hllim := tendsto_sourceHyperbolicDeriv c μ Γ U r m H hh l hlpos 0 hz
  have hgapEv := htlim.eventually_lt (hllim.const_mul a)
    (show L < a * sourceHyperbolicDerivLimit c U H l 0 by
      simpa only [mul_comm a] using (div_lt_iff₀ ha).mp hgap')
  obtain ⟨ε, hε, hD⟩ := eventually_disk_at_constant_source_image hdown hh hG hp hl'
  have htEv := htlim.eventually_const_lt (half_lt_self hpos)
  have hd := sourceImage_finite_deriv_limit (G := fun _ => p) hh hG
  have hnorm : Tendsto (fun n => ‖deriv (sourceImage c r H n (i n)) 0‖)
      (freeFilter U) (𝓝 0) := by
    simpa using ((hd.2.2 isCompact_singleton (singleton_subset_iff.mpr hz)).2.tendsto_at
      (mem_singleton (0 : ℂ))).norm
  let d := (1 - a) ^ 2 * ε * (L / 2) / 4
  have hdpos : 0 < d := by
    dsimp [d]
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos (sub_pos.mpr ha₁)) hε)
      (half_pos hpos)) (by norm_num)
  have hbad : ∀ᶠ n in freeFilter U, False := by
    filter_upwards [hit, horder', hgapEv, hD, htEv, hnorm.eventually_lt_const hdpos,
      hh.2.2.2.1] with n hni hnl hng hnD hnt hnd hcharts
    have hr := hh.2.2.1.1 n
    have hsmall : 4 * r n * ‖deriv (sourceImage c r H n (i n)) 0‖ <
        (1 - a) ^ 2 * (ε * r n) * sourceHyperbolicDeriv c H n (t n) 0 := by
      have h₁ := mul_lt_mul_of_pos_left hnd (mul_pos (by norm_num : (0 : ℝ) < 4) hr)
      have h₂ := mul_lt_mul_of_pos_left hnt
        (mul_pos (sq_pos_of_pos (sub_pos.mpr ha₁)) (mul_pos hε hr))
      dsimp [d] at h₁
      calc
        _ < (1 - a) ^ 2 * (ε * r n) * (L / 2) := by
          convert h₁ using 1
          ring
        _ < _ := h₂
    have hle := center_derivative_lower_of_inverse_disk hh.2.1 hr hcharts.2.1
      hni.2 hnl.1 hnl.2.le hcharts.2.2 ha ha₁ (mul_pos hε hr)
      (fun j hj => hnD.2 j (by omega)) hsmall
    exact (not_lt_of_ge hle) hng
  have : (freeFilter U).NeBot := U.1.neBot
  obtain ⟨_, hn⟩ := hbad.exists
  exact hn

open private planeGreen_swap_domain from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRestrict
open private B_positive from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth

/-- A high height at a lag requires a small center derivative at the next lag
when a terminal disk avoids the finite singular orbit. -/
private theorem height_le_of_center_deriv_succ
    {c Γ r m H} {n j : ℕ} {ε d M : ℝ} (hΓ : PuzzleBoundary c Γ)
    (hr : 0 < r n) (hadm : PuzzleAdmissible c Γ (H.x n) (H.q n) m)
    (hj : j < H.q n)
    (hchart : ∀ k ≤ H.q n, CHeightDef.IsLagRiemannPair c Γ (H.x n) (H.q n) m k
      (H.chart n k) (H.invChart n k))
    (hε : 0 < ε) (hd : 0 < d)
    (havoid : ∀ k ≤ j, Exp.a c k ∉
      Metric.ball (lagPoint c (H.x n) (H.q n) 0) (ε * r n))
    (hg : ‖deriv (sourceImage c r H n 0) 0‖ ≤ M)
    (hnext : d ≤ sourceHyperbolicDeriv c H n (j + 1) 0) :
    (lagHeight c Γ (H.x n) (H.q n) m j).toReal ≤ max 2 (16 * M / (ε * d)) := by
  let u := (lagHeight c Γ (H.x n) (H.q n) m j).toReal
  by_cases hu : u ≤ 2
  · exact hu.trans (le_max_left ..)
  have hu' : 0 < u := by linarith
  let y := lagPoint c (H.x n) (H.q n) j
  let w := lagPoint c (H.x n) (H.q n) 0
  let V := lagPiece c Γ (H.x n) (H.q n) m j
  let ρ := lagRadius c Γ (H.x n) (H.q n) m j
  let F := (f c)^[j]
  let D := Metric.ball w (ε * r n)
  obtain ⟨hVo, hVs, hVp, hy⟩ := lag_piece_data hΓ hadm hj.le
  have hhy : IsRiemannComponent V y := isRiemannComponent_of_domain hVo hVs hVp hy
  have hV : connectedComponentIn V y = V :=
    hVs.isPathConnected.isConnected.isPreconnected.connectedComponentIn hy
  have hyne : y ≠ 0 := by
    exact iterate_ne_zero hΓ.1 (by omega : 0 < H.q n - j) (H.x n)
  have h0 : (0 : ℂ) ∈ V := by
    by_contra h0
    have hzero : (0 : ℂ) ∉ connectedComponentIn V y := fun h => h0 (connectedComponentIn_subset _ _ h)
    have he : u = 0 := by
      change planeGreen V 0 y = 0
      rw [planeGreen_swap_domain hVo hVs hVp hy]
      exact planeGreen_zero hzero
    exact hu'.ne' he
  have hχ := hchart j hj.le
  let z := H.invChart n j 0
  have hz : z ∈ unitDisk := hχ.1.2.2.2.1 h0
  have hχz : H.chart n j z = 0 := hχ.1.2.2.2.2.2 h0
  have hχ₀ : H.chart n j 0 = y := hχ.2
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr fun he => hyne (hχ₀.symm.trans (he ▸ hχz))
  have he : ‖z‖ = Real.exp (-u) := by
    have hh : u = -Real.log ‖z‖ := by
      change planeGreen V 0 y = _
      rw [planeGreen_swap_domain hVo hVs hVp hy]
      exact planeGreen_eq_riemann hhy (hV.symm ▸ hχ.1) hχ₀ (hV.symm ▸ h0) (Ne.symm hyne)
    rw [hh, neg_neg, Real.exp_log hzn]
  have hzhalf : z ∈ Metric.ball (0 : ℂ) (1 / 2) := by
    rw [mem_ball_zero_iff, he, Real.exp_neg]
    apply (inv_lt_comm₀ (Real.exp_pos _) (by norm_num)).mpr
    simpa using (show (2 : ℝ) < Real.exp u from
      (show (2 : ℝ) < u + 1 by linarith).trans_le (Real.add_one_le_exp u))
  have hmark : F y = w := by
    have h := iterate_lagPoint c (H.x n) (i := 0) (j := j) (Nat.zero_le j) hj.le
    simpa using h
  have hD : w ∈ D := Metric.mem_ball_self (mul_pos hε hr)
  obtain ⟨P, hP, hPzero, _⟩ := MarkedLog.exists_markedInverseBranch hΓ.1
    (ball_domain w (mul_pos hε hr)) (ball_simplyConnected w (mul_pos hε hr))
    (fun k hk => havoid k hk.le) hD hmark
  have hPx : (0 : ℂ) ∉ P '' D := by
    rintro ⟨v, hv, hv₀⟩
    exact hPzero (havoid j le_rfl) v hv hv₀
  have hquarter := quarter P w (ε * r n) (mul_pos hε hr) hP.2.2.1
  have hlo : ε * r n * ‖deriv P w‖ / 4 ≤ ‖y‖ := by
    by_contra! hlt
    apply hPx
    apply hquarter
    change dist (0 : ℂ) (P w) < _
    rw [hP.2.1, dist_zero_left]
    exact hlt
  have hder : ‖deriv F y‖ * ‖deriv P w‖ = 1 := by
    have he : F ∘ P =ᶠ[𝓝 w] id :=
      Filter.mem_of_superset (Metric.ball_mem_nhds _ (mul_pos hε hr)) hP.2.2.2
    have hd := he.deriv_eq
    rw [deriv_comp _ (hasDerivAt_iterate c j _).differentiableAt
      (hP.2.2.1.1.2 _ hD), deriv_id, hP.2.1] at hd
    simpa [norm_mul] using congrArg norm hd
  have hyupper : ‖y‖ ≤ 4 * Real.exp (-u) * ρ := by
    have hgrow := chart_growth_on_subdisk
      ⟨hχ.1.1, hχ.1.2.2.2.2.1.injOn⟩
      (noncritical_of_pair hχ.1 (Metric.mem_ball_self zero_lt_one)) (by norm_num) z hzhalf
    rw [hχz, hχ₀, zero_sub, norm_neg, he, ← lagRadius_eq_chart_deriv hΓ hadm hj.le hχ] at hgrow
    convert hgrow using 1
    ring
  have hderiv : r n * ‖deriv (sourceImage c r H n 0) 0‖ =
      ‖deriv F y‖ * ρ * sourceHyperbolicDeriv c H n j 0 := by
    rw [sourceImage_deriv_norm_iterate hr (Nat.zero_le j) hj.le hchart,
      sourceImage_deriv_norm_eq_radius_mul_hyperbolicDeriv hΓ hr hadm hj.le hchart,
      Nat.sub_zero]
    change r n * (_ * (ρ * _ / r n)) = _ * ρ * _
    calc
      r n * (‖deriv F y‖ * (ρ * sourceHyperbolicDeriv c H n j 0 / r n)) =
          ‖deriv F y‖ * (ρ * sourceHyperbolicDeriv c H n j 0) := by
        rw [← mul_assoc, mul_comm (r n) ‖deriv F y‖, mul_assoc, mul_div_cancel₀ _ hr.ne']
      _ = _ := by ring
  have hprod := sourceHyperbolicDeriv_zero_mul_product hΓ hadm
    (Nat.le_succ j) (Nat.succ_le_of_lt hj) hchart
  rw [Nat.Ico_succ_singleton, Finset.prod_singleton] at hprod
  change _ = CLossDef.B u * _ at hprod
  have hB : u * Real.exp (-u) ≤ CLossDef.B u := by
    have hs : Real.sinh u ≤ Real.exp u := by
      rw [Real.sinh_eq]
      linarith only [Real.exp_pos u, Real.exp_pos (-u)]
    rw [CLossDef.B, ite_eq_right hu'.ne', Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hu'.le (Real.sinh_pos_iff.mpr hu') hs
  have hδ : ε * r n ≤ 16 * Real.exp (-u) * (‖deriv F y‖ * ρ) := by
    have h := mul_le_mul_of_nonneg_left (hlo.trans hyupper) (norm_nonneg (deriv F y))
    calc
      _ = 4 * (‖deriv F y‖ * (ε * r n * ‖deriv P w‖ / 4)) := by
        linear_combination -ε * r n * hder
      _ ≤ 4 * (‖deriv F y‖ * (4 * Real.exp (-u) * ρ)) := by gcongr
      _ = _ := by ring
  have hstepLower : u * Real.exp (-u) * d ≤ sourceHyperbolicDeriv c H n j 0 := by
    rw [hprod]
    exact mul_le_mul hB hnext hd.le (B_positive _ hu'.le).le
  have henergy : ε * d * u ≤ 16 * M := by
    have h := mul_le_mul_of_nonneg_right hδ (mul_nonneg hd.le hu'.le)
    have hk : 0 ≤ ‖deriv F y‖ * ρ :=
      mul_nonneg (norm_nonneg _) (by
        dsimp [ρ]
        rw [lagRadius_eq_chart_deriv hΓ hadm hj.le hχ]
        exact norm_nonneg _)
    have h' := mul_le_mul_of_nonneg_left hstepLower hk
    have h'' := mul_le_mul_of_nonneg_left hg hr.le
    apply le_of_mul_le_mul_left ?_ hr
    calc
      r n * (ε * d * u) = (ε * r n) * (d * u) := by ring
      _ ≤ _ := h
      _ = 16 * ((‖deriv F y‖ * ρ) * (u * Real.exp (-u) * d)) := by ring
      _ ≤ 16 * ((‖deriv F y‖ * ρ) * sourceHyperbolicDeriv c H n j 0) := by gcongr
      _ = 16 * (r n * ‖deriv (sourceImage c r H n 0) 0‖) := by rw [hderiv]
      _ ≤ 16 * (r n * M) := by gcongr
      _ = _ := by ring
  exact ((le_div_iff₀ (mul_pos hε hd)).mpr (by linarith only [henergy])).trans (le_max_right ..)

/-- Inverse continuation at the terminal point controls the predecessor of
the first crossing of a positive center-derivative threshold. Together with
continuation at the finite constant, this removes the shifted height bound. -/
theorem constant_source_location_of_strict_center
    (hlate : MLateDerivatives.source_cap_late_derivatives_type)
    (hdown : MTimeSum.mem_effectiveTimes_of_le_type)
    {c μ Γ U r m H G₀ i p}
    (hcap : HasForbiddenCap c μ Γ U r m H G₀)
    (hi : i ∈ Scales.effectiveTimes c U r)
    (hi₁ : ∀ᶠ n in freeFilter U, 1 ≤ i n)
    (hG : IsSourceImageLimit c U r H i (fun _ => sphereFinite p))
    (hstrict : sourceHyperbolicDerivLimit c U H i 0 < 1) :
    p ∈ closedSingularSet c U r := by
  classical
  have : (freeFilter U).NeBot := U.1.neBot
  by_contra hp
  let L := sourceHyperbolicDerivLimit c U H i 0
  let d := (max L 0 + 1) / 2
  have hd : 0 < d := by
    have h := le_max_right L 0
    dsimp [d]
    linarith
  have hd₁ : d < 1 := by
    have h : max L 0 < 1 := max_lt hstrict zero_lt_one
    dsimp [d]
    linarith
  have hLd : L < d := by
    have h := le_max_left L 0
    have h' : max L 0 < 1 := max_lt hstrict zero_lt_one
    dsimp [d]
    linarith
  obtain ⟨δ, _, hord, hl, hdl⟩ :=
    exists_cutoff_with_larger_center_derivative_above hlate hcap hi hd₁
  let l := cutoffTime c r (δ : ℝ)
  have hh := hcap.1
  have hz : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hib : ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ H.q n := (hi₁.and hord).mono fun _ hn => ⟨hn.1, hn.2.1.trans hn.2.2.le⟩
  have hlb : ∀ᶠ n in freeFilter U, 1 ≤ l n ∧ l n ≤ H.q n := (hi₁.and hord).mono fun _ hn => ⟨hn.1.trans hn.2.1, hn.2.2.le⟩
  have hilim := tendsto_sourceHyperbolicDeriv c μ Γ U r m H hh i hib 0 hz
  have hllim := tendsto_sourceHyperbolicDeriv c μ Γ U r m H hh l hlb 0 hz
  let P := fun n j => i n ≤ j ∧ d < sourceHyperbolicDeriv c H n j 0
  let first := fun n => if h : ∃ j, P n j then Nat.find h else i n
  let t := fun n => first n - 1
  have hcross : ∀ᶠ n in freeFilter U,
      i n ≤ t n ∧ t n + 1 ≤ l n ∧
        sourceHyperbolicDeriv c H n (t n) 0 ≤ d ∧
        d < sourceHyperbolicDeriv c H n (t n + 1) 0 := by
    filter_upwards [hord, hilim.eventually_lt_const hLd, hllim.eventually_const_lt hdl] with n ho hlow hhigh
    have hex : ∃ j, P n j := ⟨l n, ho.1, hhigh⟩
    have hmin := Nat.find_spec hex
    have hle := Nat.find_min' hex (show P n (l n) from ⟨ho.1, hhigh⟩)
    have hlt : i n < Nat.find hex :=
      lt_of_le_of_ne hmin.1 fun he => (not_lt_of_ge hlow.le) (he ▸ hmin.2)
    have ht₀ : i n ≤ Nat.find hex - 1 := by omega
    have hts : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    have htlt : Nat.find hex - 1 < Nat.find hex := by omega
    have hbelow := Nat.find_min hex htlt
    have hn : t n = Nat.find hex - 1 := by simp [t, first, dite_eq_left hex]
    rw [hn, hts]
    refine ⟨ht₀, hle, le_of_not_gt fun h => hbelow ⟨ht₀, h⟩, hmin.2⟩
  have ht : t ∈ Scales.effectiveTimes c U r :=
    hdown c U r t l (hcross.mono fun _ hn => Nat.le_of_succ_le hn.2.1) hl
  have htord : ∀ᶠ n in freeFilter U, 1 ≤ t n ∧ t n ≤ H.q n := by
    filter_upwards [hcross, hi₁, hord] with n h₁ h₂ h₃
    exact ⟨h₂.trans h₁.1, (Nat.le_of_succ_le h₁.2.1).trans h₃.2.le⟩
  have htlim := tendsto_sourceHyperbolicDeriv c μ Γ U r m H hh t htord 0 hz
  have htupper := le_of_tendsto htlim (hcross.mono fun _ hn => hn.2.2.1)
  have hG₀ := sourceImage_finite_limit hh hcap.2.1.2.1
  have hmark : Tendsto (fun n => lagPoint c (H.x n) (H.q n) 0 / (r n : ℂ))
      (freeFilter U) (𝓝 (G₀ 0)) := by
    have hlim := ((hG₀.2.2 isCompact_singleton (singleton_subset_iff.mpr hz)).2).tendsto_at
      (mem_singleton (0 : ℂ))
    apply hlim.congr'
    filter_upwards [hh.2.2.2.1] with n hn
    exact sourceImage_mark (hn.2.2 _ le_rfl)
  have hzero : G₀ 0 ∉ closedSingularSet c U r := fun h =>
    (disjoint_left.mp hcap.2.1.2.2) (mem_image_of_mem G₀ hz) h
  obtain ⟨ε, hε, hD⟩ := eventually_disk_at_finite_mark hdown hh
    (i := fun _ => 0) hmark hzero hl
  let M := ‖deriv G₀ 0‖ + 1
  have hconv := sourceImage_finite_deriv_limit hh hcap.2.1.2.1
  have hlim := (((hconv.2.2 isCompact_singleton (singleton_subset_iff.mpr hz)).2).tendsto_at
    (mem_singleton (0 : ℂ))).norm
  have hg := hlim.eventually_lt_const (lt_add_one ‖deriv G₀ 0‖)
  let A := max 2 (16 * M / (ε * d))
  have hA : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_left ..)
  obtain ⟨C, hC, hquad⟩ := loss_le_quadratic
  let b := Real.exp (-(C * A ^ 2))
  have hb : 0 < b := Real.exp_pos _
  have hlower : ∀ᶠ n in freeFilter U, b * d ≤ sourceHyperbolicDeriv c H n (t n) 0 := by
    filter_upwards [hcross, hord, hD, hg, hh.2.2.2.1] with n hc ho hDn hgn hcharts
    have hj : t n < H.q n := lt_of_lt_of_le (Nat.lt_of_succ_le hc.2.1) ho.2.le
    have hu := height_le_of_center_deriv_succ hh.2.1 (hh.2.2.1.1 n) hcharts.2.1 hj hcharts.2.2
      hε hd (fun k hk => hDn.2 k (hk.trans (Nat.le_of_succ_le hc.2.1))) hgn.le hc.2.2.2.le
    let u := (lagHeight c Γ (H.x n) (H.q n) m (t n)).toReal
    have hu₀ : 0 ≤ u := ENNReal.toReal_nonneg
    have hB : b ≤ CLossDef.B u := by
      have hq := (hquad u hu₀).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu₀ hu 2) hC.le)
      have he : Real.exp (-CLossDef.H u) = CLossDef.B u := by
        change Real.exp (-(-Real.log (CLossDef.B u))) = _
        rw [neg_neg, Real.exp_log (B_positive _ hu₀)]
      rw [← he]
      exact Real.exp_le_exp.mpr (neg_le_neg hq)
    have hprod := sourceHyperbolicDeriv_zero_mul_product hh.2.1 hcharts.2.1
      (Nat.le_succ (t n)) (Nat.succ_le_of_lt hj) hcharts.2.2
    rw [Nat.Ico_succ_singleton, Finset.prod_singleton] at hprod
    rw [hprod]
    exact mul_le_mul hB hc.2.2.2.le hd.le (B_positive _ hu₀).le
  have htpositive : 0 < sourceHyperbolicDerivLimit c U H t 0 :=
    (mul_pos hb hd).trans_le (ge_of_tendsto htlim hlower)
  have hge := source_center_ge_one_of_constant_outside_singularSet hlate hdown hcap hG hp ht
    ((htord.and hcross).mono fun _ hn => ⟨hn.1.1, hn.2.1⟩) htpositive
  exact (not_le_of_gt hd₁) (hge.trans htupper)

/-- A finite constant limit outside the closed singular set can only occur
when the limiting center derivative at its lag is exactly one. -/
theorem source_center_eq_one_of_constant_outside_singularSet
    (hlate : MLateDerivatives.source_cap_late_derivatives_type)
    (hdown : MTimeSum.mem_effectiveTimes_of_le_type)
    {c μ Γ U r m H G₀ i p}
    (hcap : HasForbiddenCap c μ Γ U r m H G₀)
    (hi : i ∈ Scales.effectiveTimes c U r)
    (hiord : ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n < H.q n)
    (hG : IsSourceImageLimit c U r H i (fun _ => sphereFinite p))
    (hp : p ∉ closedSingularSet c U r) :
    sourceHyperbolicDerivLimit c U H i 0 = 1 := by
  have : (freeFilter U).NeBot := U.1.neBot
  have hh := hcap.1
  have hz : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hb : ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ H.q n :=
    hiord.mono fun _ hn => ⟨hn.1, hn.2.le⟩
  have hlim := tendsto_sourceHyperbolicDeriv c μ Γ U r m H hh i hb 0 hz
  have hfinite : ∀ᶠ n in freeFilter U, sourceHyperbolicDeriv c H n (i n) 0 ≤ 1 := by
    filter_upwards [hb, hh.2.2.2.1] with n hn hc
    rw [sourceHyperbolicDeriv_zero_eq_product hh.2.1 hc.2.1 hn.2 hc.2.2]
    apply Finset.prod_le_one₀
    · exact fun _ _ => (B_positive _ ENNReal.toReal_nonneg).le
    · intro j _
      let u := (lagHeight c Γ (H.x n) (H.q n) m j).toReal
      change CLossDef.B u ≤ 1
      by_cases hu : u = 0
      · simp [CLossDef.B, hu]
      · have hpos : 0 < u := ENNReal.toReal_nonneg.lt_of_ne (Ne.symm hu)
        rw [CLossDef.B, ite_eq_right hu, div_le_one (Real.sinh_pos_iff.mpr hpos)]
        exact Real.self_le_sinh_iff.mpr hpos.le
  refine le_antisymm (le_of_tendsto hlim hfinite) (le_of_not_gt fun hstrict => hp ?_)
  exact constant_source_location_of_strict_center hlate hdown hcap hi
    (hiord.mono fun _ hn => hn.1) hG hstrict

/-- Reduction to the earlier strict center bound, supplied by the radial
decay estimate. No singular-orbit scale estimate is needed. -/
theorem constant_source_location_of_radial_decay
    (hlate : MLateDerivatives.source_cap_late_derivatives_type)
    (hdown : MTimeSum.mem_effectiveTimes_of_le_type)
    (hradial : MRadialDecay.source_cap_radial_decay_type) :
    MConstantLocation.source_cap_constant_location_type := by
  intro c μ Γ U r m H G₀ hcap i p hi horder hG
  have hb : ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ H.q n :=
    horder.mono fun _ hn => ⟨hn.1, hn.2.le⟩
  exact constant_source_location_of_strict_center hlate hdown hcap hi
    (horder.mono fun _ hn => hn.1) hG (source_center_bound_of_radial_decay hradial hcap hi hb)


private def truncateSource (c : ℂ) (H : SourceDiskData) (i : ℕ → ℕ) : SourceDiskData :=
  ⟨fun n => lagPoint c (H.x n) (H.q n) (i n), i, H.chart, H.invChart⟩

private theorem truncateSource_mark {c H i n j} (hi : i n ≤ H.q n) (hj : j ≤ i n) :
    lagPoint c ((truncateSource c H i).x n) (i n) j =
      lagPoint c (H.x n) (H.q n) j := by
  simpa [truncateSource] using (lagPoint_shifted (c := c) (x := H.x n) (i := 0) (l := i n)
    (q := H.q n) (j := j) (Nat.zero_le _) hi (by simpa using hj))

private theorem truncateSource_width {c Γ m H i n t}
    (hi : i n ≤ H.q n) (ht : t ≤ i n) :
    CWidthDef.relativeWidth c Γ ((truncateSource c H i).x n) (i n) m t =
      CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m t := by
  have h (j : ℕ) (hj : j ≤ i n) :
      CHeightDef.lagHeight c Γ ((truncateSource c H i).x n) (i n) m j =
        CHeightDef.lagHeight c Γ (H.x n) (H.q n) m j := by
    unfold CHeightDef.lagHeight CPuzzleDef.lagPiece
    rw [show CPuzzleDef.lagPoint c ((truncateSource c H i).x n) (i n) j =
      CPuzzleDef.lagPoint c (H.x n) (H.q n) j from truncateSource_mark hi hj]
  unfold CWidthDef.relativeWidth
  rw [h 0 (Nat.zero_le _)]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [h j ((Finset.mem_Ico.mp hj).2.le.trans ht)]

private theorem truncateSource_width_factor {c Γ m H n i}
    (hΓ : PuzzleBoundary c Γ) (hi : 1 ≤ i)
    (hadm : PuzzleAdmissible c Γ (H.x n) (H.q n) m) (hiq : i ≤ H.q n)
    (hchart : ∀ j ≤ H.q n, CHeightDef.IsLagRiemannPair c Γ (H.x n) (H.q n) m j
      (H.chart n j) (H.invChart n j)) :
    CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (H.q n) =
      CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m i *
        sourceHyperbolicDeriv c H n i 0 := by
  rw [sourceHyperbolicDeriv_zero_eq_product hΓ hadm hiq hchart]
  unfold CWidthDef.relativeWidth
  rw [mul_assoc]
  congr 1
  exact (Finset.prod_Ico_consecutive
    (fun j => CLossDef.B (CHeightDef.lagHeight c Γ (H.x n) (H.q n) m j).toReal) hi hiq).symm

open private relativeWidth_nonneg from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth

private theorem truncateSource_history {c μ Γ U r m H i}
    (hh : IsSourceDiskHistory c μ Γ U r m H)
    (hi : ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ H.q n)
    (hLim : Tendsto (fun n => sourceHyperbolicDeriv c H n (i n) 0) (freeFilter U) (𝓝 1)) :
    IsSourceDiskHistory c μ Γ U r m (truncateSource c H i) := by
  have hdata := hh.2.2.2.1
  have hΓ := hh.2.1
  refine ⟨hh.1, hΓ, hh.2.2.1, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hi, hdata] with n hn ho
    refine ⟨hn.1, ?_, ?_⟩
    · intro j hj
      change lagPoint c ((truncateSource c H i).x n) (i n) j ∉ puzzleBoundaryAt c Γ (m+j)
      rw [truncateSource_mark hn.2 hj]
      exact ho.2.1 j (hj.trans hn.2)
    · intro j hj
      change CHeightDef.IsLagRiemannPair c Γ ((truncateSource c H i).x n) (i n) m j
        (H.chart n j) (H.invChart n j)
      unfold CHeightDef.IsLagRiemannPair CPuzzleDef.lagPiece
      rw [show CPuzzleDef.lagPoint c ((truncateSource c H i).x n) (i n) j =
        CPuzzleDef.lagPoint c (H.x n) (H.q n) j from truncateSource_mark hn.2 hj]
      exact ho.2.2 j (hj.trans hn.2)
  · obtain ⟨⟨C, hC, hupper⟩, D, hD, hlower⟩ := hh.2.2.2.2.1
    refine ⟨⟨C, hC, ?_⟩, D, hD, ?_⟩
    · filter_upwards [hi, hupper] with n hn hu
      change ‖lagPoint c ((truncateSource c H i).x n) (i n) 0‖ ≤ C * r n
      rwa [truncateSource_mark hn.2 (Nat.zero_le _)]
    · filter_upwards [hi, hlower] with n hn hu
      change r n ≤ D * ‖lagPoint c ((truncateSource c H i).x n) (i n) 0‖
      rwa [truncateSource_mark hn.2 (Nat.zero_le _)]
  · obtain ⟨d, hd, hlow⟩ := hh.2.2.2.2.2.1
    refine ⟨d, hd, ?_⟩
    filter_upwards [hi, hlow] with n hn hu j hj hj'
    change d * r n ≤ ‖lagPoint c ((truncateSource c H i).x n) (i n) j‖
    rw [truncateSource_mark hn.2 hj']
    exact hu j hj (hj'.trans hn.2)
  · obtain ⟨⟨C, hC, hupper⟩, D, hD, hlower⟩ := hh.2.2.2.2.2.2
    have hLimlo := hLim.eventually_const_lt (show (1/2 : ℝ) < 1 by norm_num)
    have hLimhi := hLim.eventually_lt_const (show (1 : ℝ) < 2 by norm_num)
    refine ⟨⟨2*C, by positivity, ?_⟩, 2*D, by positivity, ?_⟩
    · filter_upwards [hi, hdata, hupper, hLimlo] with n hn ho hu hLimn
      change CWidthDef.relativeWidth c Γ ((truncateSource c H i).x n) (i n) m (i n) ≤ 2*C*1
      rw [truncateSource_width hn.2 le_rfl]
      rw [truncateSource_width_factor hΓ hn.1 ho.2.1 hn.2 ho.2.2] at hu
      have hw : 0 ≤ CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (i n) :=
        relativeWidth_nonneg c Γ (H.x n) (H.q n) m (i n)
      change (1/2 : ℝ) < sourceHyperbolicDeriv c H n (i n) 0 at hLimn
      nlinarith only [hu, mul_le_mul_of_nonneg_left hLimn.le hw]
    · filter_upwards [hi, hdata, hlower, hLimhi] with n hn ho hu hLimn
      change 1 ≤ 2*D*CWidthDef.relativeWidth c Γ ((truncateSource c H i).x n) (i n) m (i n)
      rw [truncateSource_width hn.2 le_rfl]
      rw [truncateSource_width_factor hΓ hn.1 ho.2.1 hn.2 ho.2.2] at hu
      have hw : 0 ≤ CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (i n) :=
        relativeWidth_nonneg c Γ (H.x n) (H.q n) m (i n)
      change sourceHyperbolicDeriv c H n (i n) 0 < 2 at hLimn
      calc
        1 ≤ D * (CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (i n) *
          sourceHyperbolicDeriv c H n (i n) 0) := hu
        _ ≤ D * (CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (i n) * 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLimn.le hw) hD.le
        _ = _ := by ring

private theorem truncateSource_tail {c μ Γ U r m H i}
    (hh : IsSourceDiskHistory c μ Γ U r m H)
    (hi : ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ H.q n)
    (hLim : Tendsto (fun n => sourceHyperbolicDeriv c H n (i n) 0) (freeFilter U) (𝓝 1))
    (htail : MWidthTail.WidthTailStable U c Γ true H.x H.q (fun _ => m) r) :
    MWidthTail.WidthTailStable U c Γ true (truncateSource c H i).x i (fun _ => m) r := by
  intro t ht hb
  have ho := htail t (by filter_upwards [ht, hi] with n htn hin
                         exact ⟨htn.1, htn.2.trans hin.2⟩) hb
  have hd := ho.div hLim one_ne_zero
  rw [div_one] at hd
  apply hd.congr'
  filter_upwards [hi, ht, hh.2.2.2.1,
    hLim.eventually_const_lt (show (0 : ℝ) < 1 from zero_lt_one)] with n hn ht ho hpos
  change (CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (H.q n) /
    CWidthDef.relativeWidth c Γ (H.x n) (H.q n) m (t n)) /
    sourceHyperbolicDeriv c H n (i n) 0 =
    CWidthDef.relativeWidth c Γ ((truncateSource c H i).x n) (i n) m (i n) /
      CWidthDef.relativeWidth c Γ ((truncateSource c H i).x n) (i n) m (t n)
  rw [truncateSource_width hn.2 le_rfl, truncateSource_width hn.2 ht.2,
    truncateSource_width_factor hh.2.1 hn.1 ho.2.1 hn.2 ho.2.2, div_right_comm,
    mul_div_cancel_right₀ _ (ne_of_gt hpos)]


private theorem transition_tendsto_rotation {c μ Γ U r m H} {i : ℕ → ℕ}
    (hh : IsSourceDiskHistory c μ Γ U r m H)
    (hi : ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ H.q n)
    (hLim : Tendsto (fun n => sourceHyperbolicDeriv c H n (i n) 0) (freeFilter U) (𝓝 1)) :
    ∃ a : ℂ, ‖a‖ = 1 ∧
      TendstoLocallyUniformlyOn (fun n => sourceTransition c H n (i n))
        (fun z => a * z) (freeFilter U) unitDisk := by
  let T := fun n => sourceTransition c H n (i n)
  have hT : ∀ᶠ n in freeFilter U,
      HolomorphicOn unitDisk (T n) ∧ MapsTo (T n) unitDisk unitDisk ∧ T n 0 = 0 := by
    filter_upwards [hi, hh.2.2.2.1] with n hn ho
    exact sourceTransition_on_disk c Γ m H n (i n) hn.2 ho.2.1
      (ho.2.2 _ le_rfl) (ho.2.2 _ hn.2)
  have hD := ball_domain (0 : ℂ) zero_lt_one
  have hz : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  obtain ⟨G, hG⟩ := spherical_ultralimit_of_bounded U (fun _ => unitDisk) unitDisk T hD
    (hT.mono fun _ hn => hn.1) (by
      intro K _ hk
      exact ⟨1, hT.mono fun n hn => ⟨hk, fun x hx =>
        (mem_ball_zero_iff.mp (hn.2.1 (hk hx))).le⟩⟩)
  let : (freeFilter U).NeBot := U.1.neBot
  have horigin : G 0 = sphereFinite 0 := by
    by_contra hne
    have hd : 0 < Chordal.chordal (G 0) (sphereFinite 0) := by
      exact lt_of_le_of_ne (Chordal.chordal_nonneg _ _)
        (Ne.symm fun he => hne ((Chordal.chordal_eq_zero_iff _ _).mp he))
    have hev := (hG {0} isCompact_singleton (singleton_subset_iff.mpr hz)).2 _ hd
    obtain ⟨n, hn, hn'⟩ := (hev.and hT).exists
    exact (lt_irrefl _) (by
      simpa only [Function.comp_apply, hn'.2.2] using hn 0 (mem_singleton 0))
  obtain hG' | hInf := finite_spherical_ultralimit U _ unitDisk T G hD
    (hT.mono fun _ hn => hn.1) hG
  · let P := scalarFinitePart G
    have hconv : TendstoLocallyUniformlyOn T P (freeFilter U) unitDisk :=
      (tendstoLocallyUniformlyOn_iff_forall_isCompact (show IsOpen unitDisk from Metric.isOpen_ball)).2
        (fun _ hkd hk => (hG'.2.2.2 hk hkd).2)
    have hP0 : P 0 = 0 := by
      change scalarFinitePart G 0 = 0
      simp [scalarFinitePart, horigin, finiteCoordinate_sphereFinite]
    have hPmap : MapsTo P unitDisk unitDisk := by
      intro z hzd
      apply mem_ball_zero_iff.mpr
      apply lt_of_le_of_lt _ (mem_ball_zero_iff.mp hzd)
      apply le_of_tendsto (hconv.tendsto_at hzd).norm
      exact hT.mono fun _ hn => Schwarz.norm_le_norm _ hn.1 hn.2.1 hn.2.2 z hzd
    have hder := (hconv.deriv (hT.mono fun _ hn z hz => (hn.1.2 z hz).differentiableWithinAt)
      Metric.isOpen_ball).tendsto_at hz
    have hnorm : Tendsto (fun n => ‖deriv (T n) 0‖) (freeFilter U) (𝓝 1) := by
      apply hLim.congr'
      filter_upwards [hT] with n hn
      change (1 - ‖(0 : ℂ)‖ ^ 2) * ‖deriv (T n) 0‖ /
        (1 - ‖T n 0‖ ^ 2) = _
      simp [hn.2.2]
    obtain ⟨a, ha, hP⟩ := Schwarz.rotation_of_norm_deriv_eq_one P hG'.2.1 hPmap hP0
      (tendsto_nhds_unique hder.norm hnorm)
    exact ⟨a, ha, hconv.congr_right hP⟩
  · exact (OnePoint.coe_ne_infty 0 (horigin ▸ hInf hz)).elim

private theorem truncateSource_image {c Γ m r H i n t}
    (hi : i n ≤ H.q n) (ht : t ≤ i n)
    (hadm : PuzzleAdmissible c Γ (H.x n) (H.q n) m)
    (hc : ∀ j ≤ H.q n, CHeightDef.IsLagRiemannPair c Γ (H.x n) (H.q n) m j
      (H.chart n j) (H.invChart n j)) :
    EqOn (sourceImage c r H n t)
      (sourceImage c r (truncateSource c H i) n t ∘ sourceTransition c H n (i n))
      unitDisk := by
  intro z hz
  have hcharts := (hc _ hi).1
  have hy : (f c)^[H.q n - i n] (H.chart n (H.q n) z) ∈
      lagPiece c Γ (H.x n) (H.q n) m (i n) := by
    have he : m + i n + (H.q n - i n) = m + H.q n := by omega
    have hd : PuzzlePieceDefined c Γ (m + i n + (H.q n - i n)) (H.x n) := by
      rw [he]
      simpa [lagPoint, CPuzzleDef.lagPoint] using hadm _ le_rfl
    apply puzzlePiece_mapsTo hd
    rw [he]
    simpa [lagPiece, CPuzzleDef.lagPiece, CPuzzleDef.lagPoint] using (hc _ le_rfl).1.2.2.1 hz
  change (f c)^[H.q n - t] (H.chart n (H.q n) z) / (r n : ℂ) =
    (f c)^[i n - t] (H.chart n (i n) (H.invChart n (i n)
      ((f c)^[H.q n - i n] (H.chart n (H.q n) z)))) / (r n : ℂ)
  rw [hcharts.2.2.2.2.2 hy, ← iterate_add_apply, show i n - t + (H.q n - i n) = H.q n - t by omega]

private theorem preimage_near_of_close_to_id {V : Set ℂ} {P : ℂ → ℂ} {z : ℂ} {δ : ℝ}
    (hP : HolomorphicOn V P) (hδ : 0 < δ) (hball : Metric.closedBall z δ ⊆ V)
    (hnear : ∀ w ∈ Metric.sphere z δ, dist (P w) w < δ) :
    ∃ w ∈ Metric.ball z δ, P w = z := by
  let F : ℂ → ℂ := fun w => w - z
  let Q : ℂ → ℂ := fun w => P w - z
  have hF : HolomorphicOn V F := ⟨hP.1, fun w _ => (differentiableAt_id.sub_const z)⟩
  have hQ : HolomorphicOn V Q := ⟨hP.1, fun w hw => (hP.2 w hw).sub_const z⟩
  obtain ⟨_, s, t, hs, ht, he⟩ :=
    Rouche.circle V z δ F Q hδ hF hQ hball (by
      intro w hw
      have hd := Metric.mem_sphere.mp hw
      change ‖P w - z - (w - z)‖ < ‖w - z‖
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, hd]
      exact hnear w hw)
  have hs' : s = {z} := by
    ext w
    simp only [hs, Finset.mem_singleton, F, sub_eq_zero]
    exact ⟨And.right, fun h => h ▸ ⟨Metric.mem_ball_self hδ, rfl⟩⟩
  by_contra! hn
  have ht' : t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
    intro w hw
    exact hn w ((ht w).mp hw).1 (sub_eq_zero.mp ((ht w).mp hw).2))
  simp [hs', ht', F, analyticOrderNatAt] at he


open private sphereMetric sphere_dist from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalUltra

private theorem sourceImageLimit_of_finite_convergence {c U r H t G}
    (ht : ∀ᶠ n in freeFilter U, t n ≤ H.q n)
    (h : TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (t n))
      G (freeFilter U) unitDisk) :
    IsSourceImageLimit c U r H t (sphereFinite ∘ G) := by
  let := sphereMetric
  refine ⟨ht, ?_⟩
  have hf : UniformContinuous sphereFinite := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε hε
    refine ⟨ε, hε, fun x y hxy => ?_⟩
    rw [sphere_dist]
    rw [Chordal.chordal_finite]
    have h (z : ℂ) : 1 ≤ Real.sqrt (1 + ‖z‖ ^ 2) := by
      rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by positivity)]
      nlinarith [sq_nonneg ‖z‖]
    exact (div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le (h x) (h y))).trans_lt
      (by simpa [dist_eq_norm] using hxy)
  have hc := hf.comp_tendstoLocallyUniformlyOn h
  intro K hK hKD ε hε
  have hu := (tendstoLocallyUniformlyOn_iff_forall_isCompact (show IsOpen unitDisk from Metric.isOpen_ball)).mp
    hc K hKD hK
  exact (Metric.tendstoUniformlyOn_iff.mp hu ε hε).mono fun n hn z hz => by
    simpa only [Function.comp_apply, sphere_dist, dist_comm] using hn z hz

private theorem finite_source_locallyUniform {c μ Γ U r m H t G}
    (hh : IsSourceDiskHistory c μ Γ U r m H)
    (h : IsSourceImageLimit c U r H t (sphereFinite ∘ G)) :
    TendstoLocallyUniformlyOn (fun n => sourceImage c r H n (t n))
      G (freeFilter U) unitDisk :=
  (tendstoLocallyUniformlyOn_iff_forall_isCompact (show IsOpen unitDisk from Metric.isOpen_ball)).mpr
    fun _ hKD hK => ((sourceImage_finite_limit hh h).2.2 hK hKD).2

private theorem locallyUniform_precompose_disk {l : Filter ℕ} {F : ℕ → ℂ → ℂ} {G A : ℂ → ℂ}
    (h : TendstoLocallyUniformlyOn F G l unitDisk)
    (hA : Continuous A) (hm : MapsTo A unitDisk unitDisk) :
    TendstoLocallyUniformlyOn (fun n => F n ∘ A) (G ∘ A) l unitDisk := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (show IsOpen unitDisk from Metric.isOpen_ball)] at h ⊢
  intro K hKD hK
  have ht := h (A '' K) (image_subset_iff.mpr (hm.mono_left hKD)) (hK.image hA)
  rw [Metric.tendstoUniformlyOn_iff] at ht ⊢
  exact fun ε he => (ht ε he).mono fun n hn z hz => hn (A z) (mem_image_of_mem _ hz)

private theorem locallyUniform_transfer_back {l : Filter ℕ} {F Y P : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    (hG : ContinuousOn G unitDisk)
    (hF : TendstoLocallyUniformlyOn F G l unitDisk)
    (hP : TendstoLocallyUniformlyOn P id l unitDisk)
    (hhol : ∀ᶠ n in l, HolomorphicOn unitDisk (P n))
    (heq : ∀ᶠ n in l, EqOn (F n) (Y n ∘ P n) unitDisk) :
    TendstoLocallyUniformlyOn Y G l unitDisk := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (show IsOpen unitDisk from Metric.isOpen_ball)] at hF hP ⊢
  intro K hKD hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hsub⟩ := hK.exists_cthickening_subset_open Metric.isOpen_ball hKD
  have hK₀ := hK.cthickening (r := δ₀)
  have hKC : K ⊆ Metric.cthickening δ₀ K := Metric.self_subset_cthickening K
  obtain ⟨d, hd, hud⟩ := Metric.uniformContinuousOn_iff.mp
    (hK₀.uniformContinuousOn_of_continuous (hG.mono hsub)) (ε/2) (half_pos hε)
  let δ := min δ₀ (d / 2)
  have hδ : 0 < δ := lt_min hδ₀ (half_pos hd)
  have hδ₀' : δ ≤ δ₀ := min_le_left _ _
  have hδd : δ < d := (min_le_right _ _).trans_lt (half_lt_self hd)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hF _ hsub hK₀) _ (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp (hP _ hsub hK₀) _ hδ, hhol, heq]
    with n hf hp hpn he z hz
  have hball : Metric.closedBall z δ ⊆ Metric.cthickening δ₀ K := by
    intro w hw
    exact Metric.mem_cthickening_of_dist_le w z δ₀ K hz ((Metric.mem_closedBall.mp hw).trans hδ₀')
  obtain ⟨w, hw, hwP⟩ := preimage_near_of_close_to_id hpn hδ (hball.trans hsub)
    (fun w hw => by
      simpa only [id_eq, dist_comm] using hp w (hball (Metric.sphere_subset_closedBall hw)))
  have hw' := hball (Metric.ball_subset_closedBall hw)
  have hwf := he (hsub hw')
  change F n w = Y n (P n w) at hwf
  rw [hwP] at hwf
  have ht := hud z (hKC hz) w hw' (by
    rw [dist_comm]
    exact (Metric.mem_ball.mp hw).trans hδd)
  rw [← hwf]
  exact (dist_triangle _ (G w) _).trans_lt (by linarith [hf w hw'])

private theorem locallyUniform_transfer_forward {l : Filter ℕ} {F Y P : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    (hG : ContinuousOn G unitDisk)
    (hY : TendstoLocallyUniformlyOn Y G l unitDisk)
    (hP : TendstoLocallyUniformlyOn P id l unitDisk)
    (heq : ∀ᶠ n in l, EqOn (F n) (Y n ∘ P n) unitDisk) :
    TendstoLocallyUniformlyOn F G l unitDisk := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (show IsOpen unitDisk from Metric.isOpen_ball)] at hY hP ⊢
  intro K hKD hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ₀, hδ₀, hsub⟩ := hK.exists_cthickening_subset_open Metric.isOpen_ball hKD
  have hK₀ := hK.cthickening (r := δ₀)
  have hKC : K ⊆ Metric.cthickening δ₀ K := Metric.self_subset_cthickening K
  obtain ⟨d, hd, hud⟩ := Metric.uniformContinuousOn_iff.mp
    (hK₀.uniformContinuousOn_of_continuous (hG.mono hsub)) (ε/2) (half_pos hε)
  let δ := min δ₀ d
  have hδ : 0 < δ := lt_min hδ₀ hd
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hY _ hsub hK₀) _ (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp (hP _ hsub hK₀) _ hδ, heq] with n hy hp he z hz
  have hnear : dist (P n z) z < δ := by
    simpa only [id_eq, dist_comm] using hp z (hKC hz)
  have hpz : P n z ∈ Metric.cthickening δ₀ K := by
    exact Metric.mem_cthickening_of_dist_le _ _ _ _ hz (hnear.le.trans (min_le_left _ _))
  have ht := hud z (hKC hz) (P n z) hpz (by
    rw [dist_comm]
    exact hnear.trans_le (min_le_right _ _))
  rw [he (hKD hz)]
  change dist (G z) (Y n (P n z)) < ε
  exact (dist_triangle _ (G (P n z)) _).trans_lt (by linarith [hy (P n z) hpz])


private theorem rotation_maps_ball {a : ℂ} (ha : ‖a‖ = 1) (z : ℂ) (s : ℝ) :
    MapsTo (fun w => a * w) (Metric.ball z s) (Metric.ball (a * z) s) := by
  intro w hw
  simpa only [Metric.mem_ball, dist_eq_norm, ← mul_sub, norm_mul, ha, one_mul] using hw

private theorem rotation_maps_disk {a : ℂ} (ha : ‖a‖ = 1) :
    MapsTo (fun w => a * w) unitDisk unitDisk := by
  change MapsTo (fun w => a * w) (Metric.ball 0 1) (Metric.ball 0 1)
  simpa only [mul_zero] using rotation_maps_ball ha 0 1

private theorem truncateSource_cap {c μ Γ U r m H G₀} {i : ℕ → ℕ}
    (hcap : HasForbiddenCap c μ Γ U r m H G₀)
    (hi : ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ H.q n)
    (hLim : Tendsto (fun n => sourceHyperbolicDeriv c H n (i n) 0) (freeFilter U) (𝓝 1)) :
    ∃ J₀, HasForbiddenCap c μ Γ U r m (truncateSource c H i) J₀ := by
  let H' := truncateSource c H i
  have hh := hcap.1
  have hh' : IsSourceDiskHistory c μ Γ U r m H' := truncateSource_history hh hi hLim
  obtain ⟨a, ha, hrot⟩ := transition_tendsto_rotation hh hi hLim
  have ha₀ : a ≠ 0 := by
    intro h
    simp [h] at ha
  have hb : ‖a⁻¹‖ = 1 := by rw [norm_inv, ha, inv_one]
  let R : ℂ → ℂ := fun z => a * z
  let S : ℂ → ℂ := fun z => a⁻¹ * z
  have hRS (z : ℂ) : R (S z) = z := by simp [R, S, ha₀]
  have hSR (z : ℂ) : S (R z) = z := by simp [R, S, ha₀]
  have hRm : MapsTo R unitDisk unitDisk := rotation_maps_disk ha
  have hSm : MapsTo S unitDisk unitDisk := rotation_maps_disk hb
  have hRc : Continuous R := continuous_const.mul continuous_id
  have hSc : Continuous S := continuous_const.mul continuous_id
  have hSdiff : Differentiable ℂ S := fun z =>
    ((hasDerivAt_id z).const_mul a⁻¹).differentiableAt
  let P := fun n => S ∘ sourceTransition c H n (i n)
  have hP : TendstoLocallyUniformlyOn P id (freeFilter U) unitDisk := by
    have hSu : UniformContinuous S := by
      apply (show Isometry S from ?_).uniformContinuous
      intro x y
      rw [edist_dist, edist_dist]
      apply congr_arg ENNReal.ofReal
      change dist (a⁻¹ * x) (a⁻¹ * y) = dist x y
      rw [dist_eq_norm, ← mul_sub, norm_mul, hb, one_mul, ← dist_eq_norm]
    exact (hSu.comp_tendstoLocallyUniformlyOn hrot).congr_right (fun z _ => hSR z)
  have hPh : ∀ᶠ n in freeFilter U, HolomorphicOn unitDisk (P n) := by
    filter_upwards [hi, hh.2.2.2.1] with n hn ho
    have hΨ := (sourceTransition_on_disk c Γ m H n (i n) hn.2 ho.2.1
      (ho.2.2 _ le_rfl) (ho.2.2 _ hn.2)).1
    exact ⟨hΨ.1, fun z hz => (hSdiff _).comp z (hΨ.2 z hz)⟩
  have hmatch (t : ℕ → ℕ) (ht : ∀ᶠ n in freeFilter U, t n ≤ i n) :
      ∀ᶠ n in freeFilter U, EqOn (sourceImage c r H n (t n))
        ((sourceImage c r H' n (t n) ∘ R) ∘ P n) unitDisk := by
    filter_upwards [hi, ht, hh.2.2.2.1] with n hn ht ho z hz
    simpa only [P, Function.comp_apply, hRS] using
      truncateSource_image (r := r) hn.2 ht ho.2.1 ho.2.2 hz
  have oldConv := finite_source_locallyUniform hh hcap.2.1.2.1
  have oldHol := (sourceImage_finite_limit hh hcap.2.1.2.1).1
  have hY := locallyUniform_transfer_back (fun z hz => (oldHol.2 z hz).continuousAt.continuousWithinAt)
    oldConv hP hPh (hmatch (fun _ => 0) (Eventually.of_forall fun _ => Nat.zero_le _))
  let J₀ := G₀ ∘ S
  have hJconv : TendstoLocallyUniformlyOn (fun n => sourceImage c r H' n 0)
      J₀ (freeFilter U) unitDisk := by
    apply (locallyUniform_precompose_disk hY hSc hSm).congr
    intro n z _
    simp only [Function.comp_apply, hRS]
  have hJlim := sourceImageLimit_of_finite_convergence
    (H := H') (t := fun _ => 0) (Eventually.of_forall fun _ => Nat.zero_le _) hJconv
  have hSsur : S '' unitDisk = unitDisk := by
    refine subset_antisymm hSm.image_subset ?_
    intro z hz
    exact ⟨R z, hRm hz, hSR z⟩
  have havoid : Disjoint (J₀ '' unitDisk) (closedSingularSet c U r) := by
    change Disjoint ((G₀ ∘ S) '' unitDisk) _
    have him : G₀ '' (S '' unitDisk) = (G₀ ∘ S) '' unitDisk := image_image G₀ S unitDisk
    rw [← him, hSsur]
    exact hcap.2.1.2.2
  refine ⟨J₀, hh', ⟨truncateSource_tail hh hi hLim hcap.2.1.1, hJlim, havoid⟩, ?_⟩
  obtain ⟨ξ, hξ, s, hs, hs', hG₀, hfamily, hdisj⟩ := hcap.2.2
  have hξ' : R ξ ∈ Base.T := by
    change dist (a * ξ) 0 = 1
    change dist ξ 0 = 1 at hξ
    simpa only [dist_zero_right, norm_mul, ha, one_mul] using hξ
  let E := unitDisk ∩ disk ξ s
  let E' := unitDisk ∩ disk (R ξ) s
  have hRE : MapsTo R E E' :=
    fun z hz => ⟨hRm hz.1, rotation_maps_ball ha ξ s hz.2⟩
  have hSE : MapsTo S E' E := by
    intro z hz
    refine ⟨hSm hz.1, ?_⟩
    have hp := rotation_maps_ball hb (R ξ) s hz.2
    change S z ∈ Metric.ball (S (R ξ)) s at hp
    rwa [hSR] at hp
  have hRimage : R '' E = E' := subset_antisymm hRE.image_subset
    (fun z hz => ⟨S z, hSE hz, hRS z⟩)
  have htransfer (t : ℕ → ℕ) (J : ℂ → ℂ)
      (ht : MCap.IsNonconstantEffectiveSourceImageLimit c U r H' t J) :
      MCap.IsNonconstantEffectiveSourceImageLimit c U r H t (J ∘ R) := by
    have ht' : ∀ᶠ n in freeFilter U, t n < H.q n := by
      filter_upwards [ht.2.1, hi] with n hn ho
      exact hn.trans_le ho.2
    have hJ := sourceImage_finite_limit hh' ht.2.2.1
    have hJc : ContinuousOn J unitDisk :=
      fun z hz => (hJ.1.2 z hz).continuousAt.continuousWithinAt
    have hJR : ContinuousOn (J ∘ R) unitDisk := hJc.comp hRc.continuousOn hRm
    have hconv := locallyUniform_transfer_forward hJR
      (locallyUniform_precompose_disk (finite_source_locallyUniform hh' ht.2.2.1) hRc hRm)
      hP (hmatch t (ht.2.1.mono fun _ hn => hn.le))
    refine ⟨ht.1, ht', sourceImageLimit_of_finite_convergence (ht'.mono fun _ hn => hn.le) hconv, ?_⟩
    obtain ⟨z, hz, w, hw, hne⟩ := ht.2.2.2
    exact ⟨S z, hSm hz, S w, hSm hw, by simpa only [Function.comp_apply, hRS] using hne⟩
  have hUniv (J : ℂ → ℂ) (hJ : Base.UnivalentOn E (J ∘ R)) :
      Base.UnivalentOn E' J := by
    have hJ' : EqOn ((J ∘ R) ∘ S) J E' := fun z _ => by simp only [Function.comp_apply, hRS]
    refine ⟨⟨Metric.isOpen_ball.inter Metric.isOpen_ball, ?_⟩, ?_⟩
    · intro z hz
      apply ((hJ.1.2 _ (hSE hz)).comp z (hSdiff z)).congr_of_eventuallyEq
      exact Filter.mem_of_superset
        ((Metric.isOpen_ball.inter Metric.isOpen_ball).mem_nhds hz)
        (fun _ hw => (hJ' hw).symm)
    · intro z hz w hw he
      have h := hJ.2 (hSE hz) (hSE hw) ((hJ' hz).trans (he.trans (hJ' hw).symm))
      exact (hRS z).symm.trans ((congrArg R h).trans (hRS w))
  refine ⟨R ξ, hξ', s, hs, hs', ?_, ?_, ?_⟩
  · change Base.UnivalentOn E' (G₀ ∘ S)
    refine ⟨⟨Metric.isOpen_ball.inter Metric.isOpen_ball, fun z hz =>
      (hG₀.1.2 _ (hSE hz)).comp z (hSdiff z)⟩, ?_⟩
    intro z hz w hw he
    have h := hG₀.2 (hSE hz) (hSE hw) he
    exact (hRS z).symm.trans ((congrArg R h).trans (hRS w))
  · intro t J ht
    exact hUniv J (hfamily t (J ∘ R) (htransfer t J ht))
  · intro t u J L ht hu hne
    have hd := hdisj t u (J ∘ R) (L ∘ R) (htransfer t J ht) (htransfer u L hu) hne
    change Disjoint ((J ∘ R) '' E) ((L ∘ R) '' E) at hd
    change Disjoint (J '' E') (L '' E')
    rw [← hRimage, image_image, image_image]
    exact hd

/-- Truncating at a rotation limit preserves the cap and is incompatible with
the cutoff ordering for an effective history length. -/
private theorem source_center_lt_one_of_late_cutoffs
    (hlate : MLateDerivatives.source_cap_late_derivatives_type)
    {c μ Γ U r m H G₀} {i : ℕ → ℕ}
    (hcap : HasForbiddenCap c μ Γ U r m H G₀)
    (hi : i ∈ Scales.effectiveTimes c U r)
    (hiord : ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ H.q n) :
    sourceHyperbolicDerivLimit c U H i 0 < 1 := by
  let : (freeFilter U).NeBot := U.1.neBot
  have hh := hcap.1
  have hz : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
  have hlim := tendsto_sourceHyperbolicDeriv c μ Γ U r m H hh i hiord 0 hz
  have hbound : ∀ᶠ n in freeFilter U, sourceHyperbolicDeriv c H n (i n) 0 ≤ 1 := by
    filter_upwards [hiord, hh.2.2.2.1] with n hn ho
    obtain ⟨hhol, hm, h0⟩ := sourceTransition_on_disk c Γ m H n (i n) hn.2 ho.2.1
      (ho.2.2 _ le_rfl) (ho.2.2 _ hn.2)
    have hd := Schwarz.norm_deriv_zero_le_one _ hhol hm h0
    change (1 - ‖(0 : ℂ)‖ ^ 2) * ‖deriv (sourceTransition c H n (i n)) 0‖ /
      (1 - ‖sourceTransition c H n (i n) 0‖ ^ 2) ≤ 1
    simpa only [h0, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, one_mul, div_one] using hd
  by_contra! hge
  have he := le_antisymm (le_of_tendsto hlim hbound) hge
  rw [he] at hlim
  obtain ⟨J, hJ⟩ := truncateSource_cap hcap hiord hlim
  obtain ⟨δ, _, hδ, _, _⟩ :=
    exists_cutoff_with_larger_center_derivative_above hlate hJ hi (show (0 : ℝ) < 1 from zero_lt_one)
  obtain ⟨n, hn⟩ := hδ.exists
  exact (not_lt_of_ge hn.1) hn.2

/-- Conditional derivation of the constant-location statement from the
late-cutoff estimate and downward closure of effective times. -/
theorem source_cap_constant_location_conditional
    (hlate : MLateDerivatives.source_cap_late_derivatives_type)
    (hdown : MTimeSum.mem_effectiveTimes_of_le_type) :
    MConstantLocation.source_cap_constant_location_type := by
  intro c μ Γ U r m H G₀ hcap i p hi horder hG
  have hiord : ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ H.q n :=
    horder.mono fun _ hn => ⟨hn.1, hn.2.le⟩
  exact constant_source_location_of_strict_center hlate hdown hcap hi
    (hiord.mono fun _ hn => hn.1) hG (source_center_lt_one_of_late_cutoffs hlate hcap hi hiord)

end YeChenExp

theorem _root_.«YeChenExp».«source_cap_constant_location» : _root_.«Specs».«YeChenExp».«MConstantLocation».«source_cap_constant_location_type» :=
  @_root_.«YeChenExp».«source_cap_constant_location_conditional» (@_root_.«YeChenExp».«source_cap_late_derivatives») (@_root_.«YeChenExp».«mem_effectiveTimes_of_le»)
