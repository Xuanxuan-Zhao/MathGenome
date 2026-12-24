import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CSlope
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPoissonMeasure
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
import Mathlib.Analysis.Complex.Convex

noncomputable section

open Filter Set Metric Function D12Complex InnerProductSpace
open scoped Topology
open Specs.YeChenExp.CSlope
open Specs.YeChenExp.CReturnDef
open Specs.YeChenExp.CAnnulusDef

namespace YeChenExp

open private rectangle_compact rectangle_convex compact_in_rectangle from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CReturnTimes
open private annulusTime_lt from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSlices

/-- No marked fixed point of the return can occur in a prescribed compact
rectangle in any of the iterate charts. -/
theorem sliceCharts_avoid_fixedPoint
    {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b : ℝ}
    {c : ι → ℂ} (hData : ReturnData l f I chart p q a b)
    (hc : ∀ᶠ i in l.toFilter, (f^[p i]) (c i) = c i)
    {s t d e : ℝ} (hK : returnRectangle s t d e ⊆ returnStrip I) :
    ∀ᶠ i in l.toFilter, ∀ j : ℤ, ∀ z ∈ returnRectangle s t d e,
      annulusIterateChart f (chart i) (p i) (q i) j z ≠ c i := by
  obtain ⟨hf, _, hIo, hIne, hIord, ha, hb, hpos, hcharts, hp, hq, hov⟩ := hData
  obtain ⟨s', t', d', e', hWide, hsub, _, hdom, hlim⟩ :=
    hp (rectangle_compact s t d e) hK
  have hUniv := returnIterates_univalent l f I chart p q a b hf hIo hIord hcharts hp hq
    1 zero_lt_one s' t' d' e' hWide
  filter_upwards [hpos, hdom, Metric.tendstoUniformlyOn_iff.mp hlim a ha, hUniv, hc]
    with i hpi hdi hli hUi hci
  obtain ⟨N, hN, hUniv⟩ := hUi
  intro j z hz heq
  let n := annulusTime (p i) (q i) j
  let w := returnMap f (chart i) (interior (returnRectangle s' t' d' e')) (p i) z
  have hn : n < returnTime (p i) (q i) :=
    annulusTime_lt (Nat.add_pos_left hpi.1 _) j
  have hn' : (n : ℝ) ≤ 1 * (returnTime (p i) (q i) : ℝ) := by
    rw [one_mul]
    exact_mod_cast hn.le
  have hw := returnMap_spec (hdi hz)
  have hzN := hN (interior_subset (hsub hz))
  have hwN := hN (interior_subset hw.1)
  have hEq : (f^[n]) (chart i w) = (f^[n]) (chart i z) := by
    change (f^[n]) (chart i z) = c i at heq
    rw [hw.2, ← iterate_add_apply, Nat.add_comm, iterate_add_apply, heq, hci]
  have hsame : w = z := (hUniv n hn').2 hwN hzN hEq
  have hbad := hli z hz
  change dist (z + (a : ℂ) * Complex.I) w < a at hbad
  rw [hsame, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at hbad
  exact (lt_irrefl a) hbad

private theorem inwardHalfPlane_isDomain {x σ : ℝ} (hs : σ = 1 ∨ σ = -1) :
    IsDomain (inwardHalfPlane x σ) := by
  have ho : IsOpen (inwardHalfPlane x σ) :=
    isOpen_lt continuous_const (by unfold inwardDistance; fun_prop)
  have hn : (inwardHalfPlane x σ).Nonempty := by
    refine ⟨((x + σ : ℝ) : ℂ), ?_⟩
    change 0 < σ * (((x + σ : ℝ) : ℂ).re - x)
    rcases hs with rfl | rfl <;> simp
  refine ⟨hn, ho, ?_⟩
  have hcv : Convex ℝ (inwardHalfPlane x σ) := by
    rcases hs with rfl | rfl
    · convert convex_halfSpace_re_gt x using 1
      ext z
      simp [inwardHalfPlane, inwardDistance, sub_pos]
    · convert convex_halfSpace_re_lt x using 1
      ext z
      simp [inwardHalfPlane, inwardDistance]
  exact hcv.isPreconnected

private theorem inward_mark {x σ : ℝ} (hs : σ = 1 ∨ σ = -1) :
    inwardDistance x σ ((x + σ : ℝ) : ℂ) = 1 := by
  rcases hs with rfl | rfl <;> simp [inwardDistance]

/-- The compactness step applies to a family whose index of slice is allowed to
vary with the ultrafilter index. -/
private theorem harmonic_slice_limit
    {ι : Type} (l : Ultrafilter ι) {x σ : ℝ} (hs : σ = 1 ∨ σ = -1)
    (W : ι → Set ℂ) (u : ι → ℂ → ℝ)
    (hex : ∀ K : Set ℂ, IsCompact K → K ⊆ inwardHalfPlane x σ →
      ∀ᶠ i in l.toFilter, K ⊆ W i)
    (hh : ∀ i, HarmonicOn (W i) (u i) ∧ ∀ z ∈ W i, 0 ≤ u i z)
    (hmark : ∀ᶠ i in l.toFilter, u i ((x + σ : ℝ) : ℂ) ≤ 1)
    (hsmall : ∀ ζ : ℂ, ζ.re = x → ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ z ∈ inwardHalfPlane x σ, dist z ζ < δ → ∀ᶠ i in l.toFilter, u i z ≤ ε) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ inwardHalfPlane x σ →
      ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ z ∈ K,
        ‖u i z - u i ((x + σ : ℝ) : ℂ) * inwardDistance x σ z‖ < ε ∧
        ‖fderiv ℝ (u i) z - fderiv ℝ
          (fun w => u i ((x + σ : ℝ) : ℂ) * inwardDistance x σ w) z‖ < ε := by
  let H := inwardHalfPlane x σ
  let m : ℂ := ((x + σ : ℝ) : ℂ)
  have hH := inwardHalfPlane_isDomain (x := x) hs
  have hm : m ∈ H := by
    change 0 < inwardDistance x σ m
    rw [inward_mark hs]
    norm_num
  obtain ⟨v, hv, hv₀, hlim, hlim'⟩ :=
    harmonic_ultrafilter_compactness l H W u m 1 hH hm hex hh hmark
  have hpt {z : ℂ} (hz : z ∈ H) : Tendsto (fun i => u i z) l.toFilter (𝓝 (v z)) :=
    hlim.tendsto_at hz
  have hboundary (ζ : ℂ) (hζ : ζ.re = x) : Tendsto v (𝓝[H] ζ) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := hsmall ζ hζ (ε / 2) (by positivity)
    refine ⟨δ, hδ, ?_⟩
    intro z hz hdist
    have hz₀ := hv₀ z hz
    have hz₁ := le_of_tendsto (hpt hz) (hd z hz hdist)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hz₀]
    linarith
  have hs' : σ ∈ ({-1, 1} : Set ℝ) := by rcases hs with rfl | rfl <;> simp
  obtain ⟨k, hk, hkv⟩ := vertical_half_plane_harmonic x σ hs' v hv hv₀ hboundary
  have hvm : v m = k := by
    exact (hkv m hm).trans (by change k * inwardDistance x σ m = k; rw [inward_mark hs, mul_one])
  have hhlimK := (tendstoLocallyUniformlyOn_iff_forall_isCompact hH.2.1).mp hlim
  have hhlimK' := (tendstoLocallyUniformlyOn_iff_forall_isCompact hH.2.1).mp hlim'
  intro K hK hKH ε hε
  obtain ⟨M, hM⟩ := (hK.image (show Continuous (inwardDistance x σ) by unfold inwardDistance; fun_prop)).isBounded.exists_norm_le
  let N := max 1 (max M ‖(σ • Complex.reCLM : ℂ →L[ℝ] ℝ)‖)
  have hN : 0 < N := zero_lt_one.trans_le (le_max_left ..)
  have hMN : M ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hDN : ‖(σ • Complex.reCLM : ℂ →L[ℝ] ℝ)‖ ≤ N :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hfd (b : ℝ) (z : ℂ) :
      HasFDerivAt (fun w => b * inwardDistance x σ w) (b • (σ • Complex.reCLM)) z := by
    unfold inwardDistance
    have h₀ : HasFDerivAt (fun w : ℂ => w.re - x) Complex.reCLM z := by
      change HasFDerivAt ((Complex.reCLM : ℂ → ℝ) - fun _ => x) Complex.reCLM z
      simpa only [sub_zero] using Complex.reCLM.hasFDerivAt.sub (hasFDerivAt_const x z)
    have h₁ : HasFDerivAt (fun w : ℂ => σ * (w.re - x)) (σ • Complex.reCLM) z :=
      h₀.const_mul σ
    exact h₁.const_mul b
  have hfv (z : ℂ) (hz : z ∈ H) :
      fderiv ℝ v z = k • (σ • Complex.reCLM) := by
    have he : (fun w => k * inwardDistance x σ w) =ᶠ[𝓝 z] v := by
      filter_upwards [hH.2.1.mem_nhds hz] with w hw
      exact (hkv w hw).symm
    exact ((hfd k z).congr_of_eventuallyEq he.symm).fderiv
  have hbnd := Metric.tendsto_nhds.mp (hpt hm) (ε / (2 * N)) (by positivity)
  have heps : 0 < ε / 2 := by positivity
  have hKval := Metric.tendstoUniformlyOn_iff.mp (hhlimK K hKH hK) (ε / 2) heps
  have hKder := Metric.tendstoUniformlyOn_iff.mp (hhlimK' K hKH hK) (ε / 2) heps
  filter_upwards [hKval, hKder, hbnd]
    with i hi hd hb
  have hc : ‖u i m - k‖ < ε / (2 * N) := by
    simpa only [dist_eq_norm, hvm] using hb
  have mulBound {n : ℝ} (hn : 0 ≤ n) (hnN : n ≤ N) :
      ‖u i m - k‖ * n ≤ ε / 2 := by
    calc
      _ ≤ (ε / (2 * N)) * N :=
        mul_le_mul hc.le hnN hn (by positivity)
      _ = ε / 2 := by field_simp
  intro z hz
  have hzH := hKH hz
  constructor
  · calc
      _ = ‖(u i z - v z) + (k - u i m) * inwardDistance x σ z‖ := by
        rw [show v z = k * inwardDistance x σ z from hkv z hzH]; congr 1; ring
      _ ≤ ‖u i z - v z‖ + ‖(k - u i m) * inwardDistance x σ z‖ := norm_add_le ..
      _ < ε := by
        rw [norm_mul, norm_sub_rev k]
        have h := mulBound (norm_nonneg (inwardDistance x σ z))
          ((hM _ ⟨z, hz, rfl⟩).trans hMN)
        have he : ‖u i z - v z‖ < ε / 2 := by
          simpa only [dist_eq_norm, norm_sub_rev] using hi z hz
        linarith
  · rw [(hfd (u i m) z).fderiv]
    calc
      _ = ‖(fderiv ℝ (u i) z - fderiv ℝ v z) +
            (k - u i m) • (σ • Complex.reCLM)‖ := by
        have he := sub_smul k (u i m) (σ • Complex.reCLM : ℂ →L[ℝ] ℝ)
        rw [hfv z hzH, he]
        congr 1
        abel
      _ ≤ ‖fderiv ℝ (u i) z - fderiv ℝ v z‖ + ‖(k - u i m) • (σ • Complex.reCLM)‖ :=
        norm_add_le ..
      _ < ε := by
        rw [norm_smul, norm_sub_rev k]
        have h := mulBound (norm_nonneg (σ • Complex.reCLM)) hDN
        have he : ‖fderiv ℝ (u i) z - fderiv ℝ v z‖ < ε / 2 := by
          simpa only [dist_eq_norm, norm_sub_rev] using hd z hz
        linarith

/-- A harmonic barrier for the part of the disk in the inward shifted half-plane.
It is the real part of a quadratic in the translated chart coordinate. -/
private def shiftedBarrier (ζ : ℂ) (σ r δ M : ℝ) (z : ℂ) : ℝ :=
  let w := (σ : ℂ) * (z - ζ) + δ
  (((2 * M / r ^ 2 : ℝ) : ℂ) * ((2 * (r : ℂ)) * w - w ^ 2)).re

private theorem shiftedBarrier_formula {σ : ℝ} (hs : σ = 1 ∨ σ = -1)
    (ζ z : ℂ) (r δ M : ℝ) :
    shiftedBarrier ζ σ r δ M z =
      (2 * M / r ^ 2) *
        ((z.im - ζ.im)^2 + (σ * (z.re - ζ.re) + δ) *
          (2*r - (σ * (z.re - ζ.re) + δ))) := by
  unfold shiftedBarrier
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  rcases hs with rfl | rfl <;>
    simp [pow_two, Complex.mul_re, Complex.mul_im] <;> ring

private theorem shiftedBarrier_harmonic (ζ : ℂ) (σ r δ M : ℝ) {D : Set ℂ}
    (hD : IsOpen D) : HarmonicOn D (shiftedBarrier ζ σ r δ M) := by
  apply HarmonicFoundation.holomorphic_harmonic_re
  refine ⟨hD, fun z _ => ?_⟩
  fun_prop

private theorem shiftedBarrier_boundary {ζ : ℂ} {σ r δ M : ℝ}
    (hs : σ = 1 ∨ σ = -1) (hr : 0 < r) (hδ : 0 ≤ δ) (hδr : δ ≤ r / 4)
    (hM : 0 ≤ M) {z : ℂ} (hz : z ∈ closedBall ζ r) (ht : -δ ≤ σ * (z.re - ζ.re)) :
    0 ≤ shiftedBarrier ζ σ r δ M z ∧
      (z ∈ sphere ζ r → M ≤ shiftedBarrier ζ σ r δ M z) := by
  let t := σ * (z.re - ζ.re)
  let y := z.im - ζ.im
  have htabs : |t| = |(z - ζ).re| := by rcases hs with h | h <;> simp [t, h, abs_sub_comm]
  have ht' : t ≤ r := (le_abs_self _).trans
    (htabs ▸ (Complex.abs_re_le_norm _).trans (by simpa [dist_eq_norm] using hz))
  have hcap : 0 ≤ δ + t := by linarith
  have hcap' : 0 ≤ 2*r - (t + δ) := by linarith
  have hpoly : 0 ≤ y^2 + (t + δ) * (2*r - (t + δ)) :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) hcap')
  rw [shiftedBarrier_formula hs]
  change 0 ≤ (2*M/r^2) * (y^2 + (t+δ)*(2*r-(t+δ))) ∧
    (z ∈ sphere ζ r → M ≤ (2*M/r^2) * (y^2 + (t+δ)*(2*r-(t+δ))))
  refine ⟨mul_nonneg (by positivity) hpoly, fun hzs => ?_⟩
  have hn : ‖z - ζ‖ = r := by simpa [dist_eq_norm] using hzs
  have ht2 : t^2 + y^2 = r^2 := by
    have hd := Complex.sq_norm (z - ζ)
    rw [hn] at hd
    rw [Complex.normSq_apply] at hd
    rcases hs with h | h <;> dsimp [t, y] <;> rw [h] <;>
      simp only [Complex.sub_re, Complex.sub_im] at hd <;> linarith only [hd,
        show (1 * (z.re - ζ.re))^2 = (z.re - ζ.re)*(z.re - ζ.re) by ring,
        show (-1 * (z.re - ζ.re))^2 = (z.re - ζ.re)*(z.re - ζ.re) by ring,
        show (z.im - ζ.im)^2 = (z.im - ζ.im)*(z.im - ζ.im) by ring,
        show r^2 = r*r by ring]
  have hbound : r^2/2 ≤ y^2 + (t+δ)*(2*r-(t+δ)) := by
    by_cases ht0 : 0 ≤ t
    · have hh := mul_nonneg ht0 (show 0 ≤ r - t by linarith)
      have hh' := mul_nonneg ht0 (show 0 ≤ 2*r-(t+δ)-3*r/4 by linarith)
      have hh'' := mul_nonneg hδ hcap'
      nlinarith [mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ r-t by linarith)]
    · have hh := mul_nonneg (show 0 ≤ δ - t by linarith) hcap
      have hh' := mul_nonneg hδ (show 0 ≤ r/4 - δ by linarith)
      have hh'' := mul_nonneg (show 0 ≤ r/4 by linarith) (show 0 ≤ r/4 - δ by linarith)
      nlinarith [sq_nonneg r]
  calc
    M = (2*M/r^2) * (r^2/2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hbound (by positivity)

/-- Apply the barrier on the open positivity set. On its boundary inside the disk
the height is zero, so only the circular part needs the global upper bound. -/
private theorem shiftedBarrier_compare {ζ : ℂ} {σ r δ M : ℝ} {u : ℂ → ℝ}
    (hs : σ = 1 ∨ σ = -1) (hr : 0 < r) (hδ : 0 ≤ δ) (hδr : δ ≤ r / 4)
    (hM : 0 ≤ M) (hu : ContinuousOn u (closedBall ζ r))
    (hh : HarmonicOn (ball ζ r ∩ {z | 0 < u z}) u)
    (hub : ∀ z ∈ closedBall ζ r, u z ≤ M)
    (hout : ∀ z ∈ ball ζ r, 0 < u z → -δ ≤ σ * (z.re - ζ.re)) :
    ∀ z ∈ ball ζ r, -δ ≤ σ * (z.re - ζ.re) →
      u z ≤ shiftedBarrier ζ σ r δ M z := by
  let D := ball ζ r ∩ {z | 0 < u z}
  let B := shiftedBarrier ζ σ r δ M
  have hD : IsOpen D := hh.1
  have hB : HarmonicOn D B := shiftedBarrier_harmonic ζ σ r δ M hD
  have hsD : D ⊆ ball ζ r := inter_subset_left
  have hclD : closure D ⊆ closedBall ζ r :=
    closure_minimal (hsD.trans ball_subset_closedBall) isClosed_closedBall
  have hsideD : closure D ⊆ {z | -δ ≤ σ * (z.re - ζ.re)} :=
    closure_minimal (fun z hz => hout z hz.1 hz.2) (isClosed_le continuous_const (by fun_prop))
  have hminus : HarmonicOn D (fun z => u z - B z) := by
    rw [HarmonicFoundation.harmonicOn_iff_harmonicOnNhd D _ hD]
    exact ((HarmonicFoundation.harmonicOn_iff_harmonicOnNhd D _ hD).mp hh).sub
      ((HarmonicFoundation.harmonicOn_iff_harmonicOnNhd D _ hD).mp hB)
  have hcont : ContinuousOn (fun z => u z - B z) (closedBall ζ r) := hu.sub (by
    unfold B shiftedBarrier
    fun_prop)
  have hbound : BoundaryLimsupLE D (fun z => u z - B z) 0 := by
    intro ξ hξ ε hε
    have hcl := frontier_subset_closure hξ
    have hξb := hclD hcl
    have hξs := hsideD hcl
    have hbar := shiftedBarrier_boundary hs hr hδ hδr hM hξb hξs
    have hp : u ξ - B ξ ≤ 0 := by
      apply sub_nonpos.mpr
      by_cases hξo : ξ ∈ ball ζ r
      · have hnot : ξ ∉ D := by
          exact fun h => hξ.2 (hD.interior_eq.symm ▸ h)
        have hu₀ : u ξ ≤ 0 := le_of_not_gt (fun h => hnot ⟨hξo, h⟩)
        exact hu₀.trans hbar.1
      · have hξsphere : ξ ∈ sphere ζ r :=
          le_antisymm (mem_closedBall.mp hξb) (le_of_not_gt (fun h => hξo (mem_ball.mpr h)))
        exact (hub ξ hξb).trans (hbar.2 hξsphere)
    obtain ⟨d, hd, he⟩ := Metric.continuousWithinAt_iff.mp (hcont ξ hξb) ε hε
    refine ⟨d, hd, ?_⟩
    intro z hz hdist
    have h := he (ball_subset_closedBall hz.1) hdist
    rw [Real.dist_eq, abs_lt] at h
    linarith [h.2]
  intro z hz ht
  by_cases huz : 0 < u z
  · exact sub_nonpos.mp (by
      simpa using harmonic_boundary_maximum D _ 0
        (isBounded_ball.subset hsD) hminus hbound z ⟨hz, huz⟩)
  · exact (le_of_not_gt huz).trans
      (shiftedBarrier_boundary hs hr hδ hδr hM (ball_subset_closedBall hz) ht).1

set_option maxHeartbeats 350000 in
/-- The local disk estimates suffice for boundary decay of every individual slice
selection, and hence, by ultrafilter compactness, for simultaneous convergence. -/
private theorem harmonic_slopes_of_local_disks
    {ι : Type} (l : Ultrafilter ι) {x σ : ℝ} (hs : σ = 1 ∨ σ = -1)
    (L : ι → ℕ) (W : ι → ℕ → Set ℂ) (u : ι → ℕ → ℂ → ℝ)
    (hex : ∀ K : Set ℂ, IsCompact K → K ⊆ inwardHalfPlane x σ →
      ∀ᶠ i in l.toFilter, ∀ j < L i, K ⊆ W i j)
    (hh : ∀ i j, HarmonicOn (W i j) (u i j) ∧ ∀ z ∈ W i j, 0 ≤ u i j z)
    (hmark : ∀ᶠ i in l.toFilter, ∀ j < L i, u i j ((x + σ : ℝ) : ℂ) ≤ 1)
    (hlocal : ∀ ζ : ℂ, ζ.re = x → ∃ r > (0 : ℝ), ∃ M ≥ (0 : ℝ),
      (∀ᶠ i in l.toFilter, ∀ j < L i,
        ContinuousOn (u i j) (closedBall ζ r) ∧
        HarmonicOn (ball ζ r ∩ {z | 0 < u i j z}) (u i j) ∧
        ∀ z ∈ closedBall ζ r, u i j z ≤ M) ∧
      (∀ δ > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ j < L i, ∀ z ∈ ball ζ r,
        0 < u i j z → -δ ≤ σ * (z.re - ζ.re))) :
    ∀ K : Set ℂ, IsCompact K → K ⊆ inwardHalfPlane x σ →
      ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ j < L i, ∀ z ∈ K,
        ‖u i j z - u i j ((x + σ : ℝ) : ℂ) * inwardDistance x σ z‖ < ε ∧
        ‖fderiv ℝ (u i j) z - fderiv ℝ
          (fun w => u i j ((x + σ : ℝ) : ℂ) * inwardDistance x σ w) z‖ < ε := by
  classical
  intro K hK hKH ε hε
  by_contra hbad
  have hbad' := l.eventually_not.mpr hbad
  let succeeds (i : ι) (j : ℕ) := ∀ z ∈ K,
    ‖u i j z - u i j ((x + σ : ℝ) : ℂ) * inwardDistance x σ z‖ < ε ∧
    ‖fderiv ℝ (u i j) z - fderiv ℝ
      (fun w => u i j ((x + σ : ℝ) : ℂ) * inwardDistance x σ w) z‖ < ε
  let j (i : ι) := if h : ∃ j < L i, ¬ succeeds i j then h.choose else 0
  have hj : ∀ᶠ i in l.toFilter, j i < L i ∧ ¬ succeeds i (j i) := by
    filter_upwards [hbad'] with i hi
    have he : ∃ j < L i, ¬ succeeds i j := by
      simpa only [succeeds, not_forall, exists_prop] using hi
    simpa only [j, dite_eq_left he] using he.choose_spec
  have hex' (K' : Set ℂ) (hK' : IsCompact K') (hK'H : K' ⊆ inwardHalfPlane x σ) :
      ∀ᶠ i in l.toFilter, K' ⊆ W i (j i) := by
    filter_upwards [hj, hex K' hK' hK'H] with i hji hi
    exact hi _ hji.1
  have hm' : ∀ᶠ i in l.toFilter, u i (j i) ((x + σ : ℝ) : ℂ) ≤ 1 := by
    filter_upwards [hj, hmark] with i hji hi
    exact hi _ hji.1
  have hsmall (ζ : ℂ) (hζ : ζ.re = x) (η : ℝ) (hη : 0 < η) :
      ∃ d > 0, ∀ z ∈ inwardHalfPlane x σ, dist z ζ < d →
        ∀ᶠ i in l.toFilter, u i (j i) z ≤ η := by
    obtain ⟨r, hr, M, hM, hl, hside⟩ := hlocal ζ hζ
    have hB : Continuous (fun w : ℝ × ℂ => shiftedBarrier ζ σ r w.1 M w.2) := by
      unfold shiftedBarrier
      fun_prop
    have hB₀ : shiftedBarrier ζ σ r 0 M ζ = 0 := by simp [shiftedBarrier]
    let test : Set (ℝ × ℂ) := {w | shiftedBarrier ζ σ r w.1 M w.2 < η}
    have hBn : test ∈ 𝓝 ((0 : ℝ), ζ) := by
      change (fun w : ℝ × ℂ => shiftedBarrier ζ σ r w.1 M w.2) ⁻¹' Iio η ∈ 𝓝 ((0 : ℝ), ζ)
      exact hB.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (show shiftedBarrier ζ σ r 0 M ζ < η by rwa [hB₀]))
    obtain ⟨d, hd, hBall⟩ := Metric.mem_nhds_iff.mp hBn
    let e := min (r / 4) (d / 2)
    have he : 0 < e := lt_min (by positivity) (by positivity)
    have her : e ≤ r / 4 := min_le_left ..
    have hed : e ≤ d / 2 := min_le_right ..
    refine ⟨e, he, fun z hz hdist => ?_⟩
    have hzBall : z ∈ ball ζ r := mem_ball.mpr (by linarith)
    have hzBar : shiftedBarrier ζ σ r e M z < η := by
      have hh : (e, z) ∈ ball (0, ζ) d := by
        apply Metric.mem_ball.mpr
        change max (dist e 0) (dist z ζ) < d
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos he]
        exact max_lt (by linarith) (by linarith)
      exact (hBall hh : (e, z) ∈ test)
    have ht : -e ≤ σ * (z.re - ζ.re) := by
      rw [hζ]
      change 0 < σ*(z.re - x) at hz
      linarith
    filter_upwards [hj, hl, hside e he] with i hji hi hsi
    obtain ⟨hc, hhar, hub⟩ := hi (j i) hji.1
    exact (shiftedBarrier_compare hs hr he.le her hM hc hhar hub
      (hsi (j i) hji.1) z hzBall ht).trans hzBar.le
  have hgood := harmonic_slice_limit l hs (fun i => W i (j i)) (fun i => u i (j i))
    hex' (fun i => hh i (j i)) hm' hsmall K hK hKH ε hε
  have hfalse : ∀ᶠ i in l.toFilter, False := by
    filter_upwards [hj, hgood] with i hji hi
    exact hji.2 hi
  exact (neBot_iff.mp (inferInstance : NeBot l.toFilter)) (eventually_false_iff_eq_bot.mp hfalse)

private theorem planeGreen_continuousAt_off_center {D : Set ℂ} {c z : ℂ}
    (hD : Specs.YeChenExp.Geometry.IsRiemannComponent D c) (hz : z ≠ c) :
    ContinuousAt (planeGreen D c) z := by
  by_cases hzc : z ∈ connectedComponentIn D c
  · have hh := planeGreen_harmonic hD
    have hmem : z ∈ connectedComponentIn D c \ {c} := ⟨hzc, hz⟩
    exact (hh.2.1.continuousOn z hmem).continuousAt (hh.1.mem_nhds hmem)
  · rw [ContinuousAt, show planeGreen D c z = 0 from planeGreen_zero hzc]
    exact planeGreen_boundary hD hzc

private theorem positive_slice_normalization
    {D : Set ℂ} {c mark : ℂ} {L : ℕ} {Ξ : ℕ → ℂ → ℂ}
    (hL : 0 < L) (hD : Specs.YeChenExp.Geometry.IsRiemannComponent D c)
    (hmark : ∀ j < L, Ξ j mark ∈ connectedComponentIn D c ∧ Ξ j mark ≠ c) :
    let h := fun j z => planeGreen D c (Ξ j z)
    let A := sliceHeightMaximum L h mark
    0 < A ∧ ∀ j < L, 0 < h j mark / A ∧ h j mark / A ≤ 1 := by
  dsimp only
  let h := fun j z => planeGreen D c (Ξ j z)
  let A := sliceHeightMaximum L h mark
  have hne : (Finset.range L).Nonempty := ⟨0, Finset.mem_range.mpr hL⟩
  have hle (j : ℕ) (hj : j < L) : h j mark ≤ A := by
    unfold A sliceHeightMaximum
    rw [dite_eq_left hne]
    exact Finset.le_sup' (fun j => h j mark) (Finset.mem_range.mpr hj)
  have hpos (j : ℕ) (hj : j < L) : 0 < h j mark :=
    planeGreen_pos hD (hmark j hj).1 (hmark j hj).2
  have hA := (hpos 0 hL).trans_le (hle 0 hL)
  exact ⟨hA, fun j hj => ⟨div_pos (hpos j hj) hA, (div_le_one hA).mpr (hle j hj)⟩⟩

private theorem harmonic_div_real {D : Set ℂ} {u : ℂ → ℝ}
    (hu : HarmonicOn D u) (A : ℝ) : HarmonicOn D (fun z => u z / A) := by
  rw [HarmonicFoundation.harmonicOn_iff_harmonicOnNhd D _ hu.1]
  have h := ((HarmonicFoundation.harmonicOn_iff_harmonicOnNhd D _ hu.1).mp hu).const_smul
    (c := A⁻¹)
  have he : A⁻¹ • u = fun z => u z / A := by
    funext z
    change A⁻¹ * u z = u z / A
    rw [div_eq_inv_mul]
  exact he ▸ h

/-- A bound on the inner section is also a bound on the belt, since the pole
is inside the inner disk and the Green height is zero on the outer section. -/
private theorem green_belt_bound
    {D E : Set ℂ} {c : ℂ} {A M : ℝ} (hD : Specs.YeChenExp.Geometry.IsRiemannComponent D c)
    (hcon : connectedComponentIn D c = D) (hDb : Bornology.IsBounded D)
    (hE : IsOpen E) (hc : c ∈ E) (hM : 0 ≤ M)
    (hinner : ∀ w ∈ frontier E, planeGreen D c w / A ≤ M) :
    ∀ w ∈ D \ closure E, planeGreen D c w / A ≤ M := by
  let B := D \ closure E
  let u := fun w => planeGreen D c w / A
  have hb : IsOpen B := hD.1.sdiff isClosed_closure
  have hB : B ⊆ connectedComponentIn D c \ {c} := by
    rw [hcon]
    intro w hw
    exact ⟨hw.1, fun heq => hw.2 (subset_closure ((mem_singleton_iff.mp heq).symm ▸ hc))⟩
  have hv : HarmonicOn B (planeGreen D c) := by
    have hh := planeGreen_harmonic hD
    exact ⟨hb, hh.2.1.mono hB, fun w hw => hh.2.2 w (hB hw)⟩
  have hno : closure B ⊆ Eᶜ :=
    closure_minimal (fun w hw hwe => hw.2 (subset_closure hwe)) hE.isClosed_compl
  have hu : HarmonicOn B u := harmonic_div_real hv A
  have hh : BoundaryLimsupLE B u M := by
    intro ξ hξ ε hε
    have hξB : ξ ∈ closure B := frontier_subset_closure hξ
    have hξne : ξ ≠ c := fun he => hno hξB (he.symm ▸ hc)
    have hum : u ξ ≤ M := by
      by_cases hξD : ξ ∈ D
      · have hξE : ξ ∈ frontier E := by
          refine ⟨?_, ?_⟩
          · by_contra hb'
            exact hξ.2 (hb.interior_eq.symm ▸ (show ξ ∈ B from ⟨hξD, hb'⟩))
          · rw [hE.interior_eq]
            exact hno hξB
        exact hinner ξ hξE
      · have hv₀ : planeGreen D c ξ = 0 := planeGreen_zero (by rwa [hcon])
        simpa [u, hv₀] using hM
    have hcont : ContinuousAt u ξ := (planeGreen_continuousAt_off_center hD hξne).div_const A
    obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp hcont ε hε
    refine ⟨δ, hδ, fun w _ hw => ?_⟩
    have ha := hdist hw
    rw [Real.dist_eq, abs_lt] at ha
    linarith [ha.2]
  exact harmonic_boundary_maximum B u M (hDb.subset sdiff_subset) hu hh

set_option maxHeartbeats 600000 in
/-- Apply the analytic argument to extensions by zero of normalized Green functions.
The same inner disk is used for the belt and for the marked heights. -/
private theorem green_slope_of_chart_geometry
    {ι : Type} (l : Ultrafilter ι) {x σ : ℝ} (hs : σ = 1 ∨ σ = -1)
    (L : ι → ℕ) (D E : ι → Set ℂ) (c : ι → ℂ) (Ξ : ι → ℕ → ℂ → ℂ)
    (hL : ∀ᶠ i in l.toFilter, 0 < L i)
    (hD : ∀ᶠ i in l.toFilter, Specs.YeChenExp.Geometry.IsRiemannComponent (D i) (c i) ∧
      connectedComponentIn (D i) (c i) = D i ∧ Bornology.IsBounded (D i) ∧
      IsOpen (E i) ∧ c i ∈ E i)
    (hinside : ∀ K : Set ℂ, IsCompact K → K ⊆ inwardHalfPlane x σ →
      ∀ᶠ i in l.toFilter, ∀ j < L i, ∃ V : Set ℂ, K ⊆ V ∧
        HolomorphicOn V (Ξ i j) ∧ MapsTo (Ξ i j) V (D i \ {c i}))
    (hinner : ∃ K : Set ℂ, IsCompact K ∧ K ⊆ inwardHalfPlane x σ ∧
      ∀ᶠ i in l.toFilter, ∀ w ∈ frontier (E i), ∃ j < L i, ∃ z ∈ K, Ξ i j z = w)
    (hneighborhood : ∀ ζ : ℂ, ζ.re = x → ∃ r > (0 : ℝ),
      (∀ᶠ i in l.toFilter, ∀ j < L i, ∃ V : Set ℂ, closedBall ζ r ⊆ V ∧
        HolomorphicOn V (Ξ i j) ∧
        MapsTo (Ξ i j) V ((E i)ᶜ ∩ (D i \ closure (E i) ∪ (D i)ᶜ))) ∧
      (∀ δ > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ j < L i, ∀ z ∈ ball ζ r,
        Ξ i j z ∈ D i → -δ ≤ σ * (z.re - ζ.re))) :
    let m : ℂ := ((x + σ : ℝ) : ℂ)
    let h := fun i j z => planeGreen (D i) (c i) (Ξ i j z)
    let A := fun i => sliceHeightMaximum (L i) (h i) m
    let u := fun i j z => h i j z / A i
    (∀ᶠ i in l.toFilter, 0 < A i ∧ ∀ j < L i, 0 < u i j m ∧ u i j m ≤ 1) ∧
      ∀ K : Set ℂ, IsCompact K → K ⊆ inwardHalfPlane x σ →
        ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ j < L i, ∀ z ∈ K,
          ‖u i j z - u i j m * inwardDistance x σ z‖ < ε ∧
          ‖fderiv ℝ (u i j) z - fderiv ℝ
            (fun w => u i j m * inwardDistance x σ w) z‖ < ε := by
  let H := inwardHalfPlane x σ
  let m : ℂ := ((x + σ : ℝ) : ℂ)
  let h := fun i j z => planeGreen (D i) (c i) (Ξ i j z)
  let A := fun i => sliceHeightMaximum (L i) (h i) m
  let u := fun i j z => h i j z / A i
  have hm : m ∈ H := by
    change 0 < inwardDistance x σ m
    rw [inward_mark hs]
    norm_num
  have hA : ∀ᶠ i in l.toFilter, 0 < A i ∧ ∀ j < L i, 0 < u i j m ∧ u i j m ≤ 1 := by
    filter_upwards [hL, hD, hinside {m} isCompact_singleton (singleton_subset_iff.mpr hm)]
      with i hi hDi hmi
    refine positive_slice_normalization hi hDi.1 (fun j hj => ?_)
    obtain ⟨V, hV, _, hVmap⟩ := hmi j hj
    have hh := hVmap (hV (mem_singleton m))
    rw [hDi.2.1]
    exact ⟨hh.1, hh.2⟩
  refine ⟨hA, ?_⟩
  have hchart_harmonic (i j) (V : Set ℂ)
      (hDi : Specs.YeChenExp.Geometry.IsRiemannComponent (D i) (c i))
      (hco : connectedComponentIn (D i) (c i) = D i)
      (hV : HolomorphicOn V (Ξ i j)) (hmap : MapsTo (Ξ i j) V (D i \ {c i})) :
      HarmonicOn V (u i j) := by
    apply harmonic_div_real
    apply harmonic_pullback (connectedComponentIn (D i) (c i) \ {c i}) V
      (planeGreen (D i) (c i)) (Ξ i j) (planeGreen_harmonic hDi) hV
    rwa [hco]
  classical
  let W (i : ι) (j : ℕ) : Set ℂ := ⋃ V ∈ {V : Set ℂ | HarmonicOn V (u i j) ∧
    ∀ z ∈ V, 0 ≤ u i j z}, V
  have hWu (i j) : HarmonicOn (W i j) (u i j) ∧ ∀ z ∈ W i j, 0 ≤ u i j z := by
    have hopen : IsOpen (W i j) := isOpen_biUnion (fun V hV => hV.1.1)
    refine ⟨(HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hopen).mpr ?_, ?_⟩
    · intro z hz
      obtain ⟨V, hV, hzV⟩ := mem_iUnion₂.mp hz
      exact (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hV.1.1).mp hV.1 z hzV
    · intro z hz
      obtain ⟨V, hV, hzV⟩ := mem_iUnion₂.mp hz
      exact hV.2 z hzV
  have hnonneg (i j z) (hi : 0 < A i) : 0 ≤ u i j z :=
    div_nonneg ENNReal.toReal_nonneg hi.le
  have hWex (K : Set ℂ) (hK : IsCompact K) (hKH : K ⊆ H) :
      ∀ᶠ i in l.toFilter, ∀ j < L i, K ⊆ W i j := by
    filter_upwards [hD, hA, hinside K hK hKH] with i hi ha hk
    intro j hj z hz
    obtain ⟨V, hV, hhol, hmap⟩ := hk j hj
    exact mem_iUnion₂.mpr ⟨V, ⟨hchart_harmonic i j V hi.1 hi.2.1 hhol hmap,
      fun z _ => hnonneg i j z ha.1⟩, hV hz⟩
  have hub : ∃ M ≥ (0 : ℝ), ∀ᶠ i in l.toFilter,
      ∀ z ∈ D i \ closure (E i), planeGreen (D i) (c i) z / A i ≤ M := by
    obtain ⟨K, hK, hKH, hcov⟩ := hinner
    let Q := insert m K
    have hQ := hK.insert m
    have hQH : Q ⊆ H := insert_subset hm hKH
    have hQ' : ∃ V : Set ℂ, IsDomain V ∧ Q ⊆ V ∧ IsCompact (closure V) ∧ closure V ⊆ H := by
      let J : Set ℝ := {r | 0 < σ * (r - x)}
      have hJ : J = Ioi x ∨ J = Iio x := by
        rcases hs with h | h
        · left
          ext r
          simp [J, h, sub_pos]
        · right
          ext r
          simp [J, h]
      have hJo : IsOpen J := by
        rcases hJ with h | h
        · rw [h]
          exact isOpen_Ioi
        · rw [h]
          exact isOpen_Iio
      have hJc : OrdConnected J := by rcases hJ with h | h <;> rw [h] <;> infer_instance
      obtain ⟨s, t, d, e, hR, hQin⟩ := compact_in_rectangle hJo hJc hQ hQH
      let R := returnRectangle s t d e
      refine ⟨interior R, ⟨⟨m, hQin (mem_insert _ _)⟩, isOpen_interior,
        (rectangle_convex s t d e).interior.isPreconnected⟩, hQin, ?_, ?_⟩
      · exact (rectangle_compact s t d e).of_isClosed_subset isClosed_closure
          (closure_minimal interior_subset (rectangle_compact s t d e).isClosed)
      · exact (closure_minimal interior_subset (rectangle_compact s t d e).isClosed).trans hR
    obtain ⟨V, hV, hQV, hcv, hcvH⟩ := hQ'
    obtain ⟨M, hM, hHarnack⟩ := harnack_compact V hV m (hQV (mem_insert _ _))
      K hK ((subset_insert _ _).trans hQV)
    refine ⟨M, zero_le_one.trans hM, ?_⟩
    filter_upwards [hD, hA, hcov, hWex (closure V) hcv hcvH] with i hi ha hci hw
    apply green_belt_bound hi.1 hi.2.1 hi.2.2.1 hi.2.2.2.1 hi.2.2.2.2 (zero_le_one.trans hM)
    intro w hw'
    obtain ⟨j, hj, z, hz, hzw⟩ := hci w hw'
    have hsub := subset_closure.trans (hw j hj)
    have hh : HarmonicOn V (u i j) :=
      ⟨hV.2.1, (hWu i j).1.2.1.mono hsub, fun z hz => (hWu i j).1.2.2 z (hsub hz)⟩
    rw [← hzw]
    exact (hHarnack (u i j) hh (fun _ _ => hnonneg i j _ ha.1) z hz).2.trans
      (mul_le_of_le_one_right (zero_le_one.trans hM) (ha.2 j hj).2)
  obtain ⟨M, hM, hbelt⟩ := hub
  apply harmonic_slopes_of_local_disks l hs L W u hWex hWu (hA.mono fun _ hi j hj => (hi.2 j hj).2)
  intro ζ hζ
  obtain ⟨r, hr, hV, hout⟩ := hneighborhood ζ hζ
  refine ⟨r, hr, M, hM, ?_, ?_⟩
  · filter_upwards [hD, hA, hV, hbelt] with i hi ha hv hb
    intro j hj
    obtain ⟨V, hV, hhV, hmap⟩ := hv j hj
    have hcenter (z : ℂ) (hz : z ∈ V) : Ξ i j z ≠ c i :=
      fun he => (hmap hz).1 (he.symm ▸ hi.2.2.2.2)
    have hc (z : ℂ) (hz : z ∈ V) : ContinuousAt (u i j) z :=
      ((planeGreen_continuousAt_off_center hi.1 (hcenter z hz)).comp
        ((hhV.2 z hz).continuousAt)).div_const _
    have hpos (z : ℂ) (hz : z ∈ V) : 0 < u i j z → Ξ i j z ∈ D i := by
      intro hp
      by_contra hn
      have he := planeGreen_zero (x := c i) (y := Ξ i j z) (U := D i) (by rwa [hi.2.1])
      simp [u, h, he] at hp
    have hball : ball ζ r ⊆ V := ball_subset_closedBall.trans hV
    have hopen : IsOpen (ball ζ r ∩ {z | 0 < u i j z}) :=
      ContinuousOn.isOpen_inter_preimage (f := u i j)
        (fun z hz => (hc z (hball hz)).continuousWithinAt) isOpen_ball isOpen_Ioi
    refine ⟨fun z hz => (hc z (hV hz)).continuousWithinAt, ?_, ?_⟩
    · exact hchart_harmonic i j _ hi.1 hi.2.1
        ⟨hopen, fun z hz => hhV.2 z (hball hz.1)⟩
        (fun z hz => ⟨hpos z (hball hz.1) hz.2, hcenter z (hball hz.1)⟩)
    · intro z hz
      rcases (hmap (hV hz)).2 with hbz | hoz
      · exact hb _ hbz
      · have he := planeGreen_zero (x := c i) (y := Ξ i j z) (U := D i) (by rwa [hi.2.1])
        simpa [u, h, he] using hM
  · intro δ hδ
    filter_upwards [hD, hout δ hδ] with i hi ho j hj z hz hp
    apply ho j hj z hz
    by_contra hn
    have he := planeGreen_zero (x := c i) (y := Ξ i j z) (U := D i) (by rwa [hi.2.1])
    simp [u, h, he] at hp

open Specs.YeChenExp.CNesting (AnnulusNestingOn)
open Specs.YeChenExp.JordanSides (RegularJordanLoop ParameterCircle IsJordanSides)
open private section_sides from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting

/-- The bounded component of an annular section is a Green domain for each
interior mark. -/
private theorem annulusDisk_green_domain {H x : ℝ} {Φ : ℝ → AddCircle H → ℂ}
    (hH : 0 < H) {γ : RegularJordanLoop}
    (hγ : ∀ t : ℝ, γ.curve (t : ParameterCircle) = Φ x (↑(H*t)))
    {c : ℂ} (hc : c ∈ annulusInnerDisk Φ x) :
    Specs.YeChenExp.Geometry.IsRiemannComponent (annulusInnerDisk Φ x) c ∧
    connectedComponentIn (annulusInnerDisk Φ x) c = annulusInnerDisk Φ x ∧
    Bornology.IsBounded (annulusInnerDisk Φ x) := by
  obtain ⟨_, E, hE⟩ := section_sides hH hγ
  obtain ⟨D', E', hE', hsc⟩ := regularJordanSeparation γ
  have he : annulusInnerDisk Φ x = D' := by
    ext z
    constructor
    · intro hz
      have hz' : z ∉ γ.trace := by
        change z ∈ γ.traceᶜ
        rw [← hE.union_eq]
        exact Or.inl hz
      exact (jordanInsideTest γ D' E' hE' z hz').mpr
        ((jordanInsideTest γ (annulusInnerDisk Φ x) E hE z hz').mp hz)
    · intro hz
      have hz' : z ∉ γ.trace := by
        change z ∈ γ.traceᶜ
        rw [← hE'.union_eq]
        exact Or.inl hz
      exact (jordanInsideTest γ (annulusInnerDisk Φ x) E hE z hz').mpr
        ((jordanInsideTest γ D' E' hE' z hz').mp hz)
  have hcon := hE.connected_inside.isPreconnected.connectedComponentIn hc
  refine ⟨⟨hE.open_inside, hc, ?_, ?_⟩, hcon, hE.bounded_inside⟩
  · rwa [hcon, he]
  · rw [hcon]
    intro heq
    exact (NormedSpace.unbounded_univ (𝕜 := ℝ) (E := ℂ)) (heq ▸ hE.bounded_inside)

/-- In a nested annulus, membership in the marked disk is equivalent to strict
inward order of the horizontal parameters. -/
private theorem annulusDisk_section_iff {H α γ σ x X : ℝ} {Φ : ℝ → AddCircle H → ℂ}
    (hH : 0 < H) (hla : α ≤ γ) (hN : AnnulusNestingOn Φ id α γ σ)
    (hx : x ∈ Icc α γ) (hX : X ∈ Icc α γ) (v : AddCircle H) :
    Φ X v ∈ annulusInnerDisk Φ x ↔ 0 < σ * (X - x) := by
  obtain ⟨_, hReg, _, hs⟩ := hN
  have hNest := (hs α ⟨le_rfl, hla⟩ γ ⟨hla, le_rfl⟩ hla).1.2
  obtain ⟨c, hc⟩ := hReg X hX
  change (∀ t : ℝ, c.curve (t : ParameterCircle) = Φ X (↑(H*t))) at hc
  obtain ⟨ht, E, hE⟩ := section_sides hH hc
  have hmem : Φ X v ∈ frontier (annulusInnerDisk Φ X) := by
    rw [hE.frontier_inside, ht]
    exact mem_range_self v
  have hnot : Φ X v ∉ annulusInnerDisk Φ X :=
    fun hp => (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hE.open_inside)) hmem hp
  constructor
  · intro hp
    by_contra hn
    by_cases heq : X = x
    · exact hnot (heq.symm ▸ hp)
    · have hs₁ : σ ≠ 0 := by
        rcases (hs α ⟨le_rfl, hla⟩ γ ⟨hla, le_rfl⟩ hla).1.1 with h | h
        · rw [h]; norm_num
        · rw [h]; norm_num
      have hz : σ * (X - x) ≠ 0 := mul_ne_zero hs₁ (sub_ne_zero.mpr heq)
      have hin : 0 < σ * (x - X) := by
        rw [← neg_sub X x, mul_neg]
        exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hn) hz)
      exact hnot (hNest X hX x hx hin (subset_closure hp))
  · intro hp
    exact hNest x hx X hX hp (frontier_subset_closure hmem)

open private intervalExhaustion diagonalChoice annulusNestingOn_mono from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CNesting
open private AnnulusCoordinateControl from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus
open Specs.YeChenExp.CAnnulus (AnnulusChartOn)

private theorem enlarge_annulus_interval {I : Set ℝ} (hI : IsOpen I) (hord : OrdConnected I)
    {α γ : ℝ} (h : IsAnnulusInterval I α γ) :
    ∃ A G, IsAnnulusInterval I A G ∧ Icc α γ ⊆ Ioo A G := by
  have ha := h.2 ⟨le_rfl, h.1⟩
  have hg := h.2 ⟨h.1, le_rfl⟩
  obtain ⟨A, A', _, hAn, hAI⟩ := exists_Icc_mem_subset_of_mem_nhds (hI.mem_nhds ha)
  obtain ⟨G', G, _, hGn, hGI⟩ := exists_Icc_mem_subset_of_mem_nhds (hI.mem_nhds hg)
  have hA : α ∈ Ioo A A' := by
    rw [← interior_Icc]
    exact mem_interior_iff_mem_nhds.mpr hAn
  have hG : γ ∈ Ioo G' G := by
    rw [← interior_Icc]
    exact mem_interior_iff_mem_nhds.mpr hGn
  refine ⟨A, G, ⟨hA.1.le.trans (h.1.trans hG.2.le), ?_⟩, ?_⟩
  · exact hord.out (hAI ⟨le_rfl, hA.1.le.trans hA.2.le⟩)
      (hGI ⟨hG.1.le.trans hG.2.le, le_rfl⟩)
  · exact fun _ hz => ⟨hA.1.trans_le hz.1, hz.2.trans_lt hG.2⟩

set_option maxHeartbeats 600000 in
/-- Choose a single family of branches for all compact annular tests by
diagonalizing with the diverging slice count. -/
private theorem common_annulus_geometry
    {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b : ℝ}
    (hData : ReturnData l f I chart p q a b) :
    ∃ (U V : ι → Set ℂ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      let Φ := fun i => annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
      (∀ α γ, IsAnnulusInterval I α γ → ∀ C > (0 : ℝ), ∀ᶠ i in l.toFilter,
        ∀ u : ℕ, (u : ℝ) ≤ C * returnTime (p i) (q i) →
          AnnulusNestingOn (Φ i) (f^[u]) α γ σ) ∧
      ∀ α γ, IsAnnulusInterval I α γ →
        AnnulusCoordinateControl l f chart p q a b α γ Φ := by
  obtain ⟨hf, hfn, hI, hne, hord, ha, hb, hpos, hcharts, hp, hq, hover⟩ := hData
  have hData : ReturnData l f I chart p q a b :=
    ⟨hf, hfn, hI, hne, hord, ha, hb, hpos, hcharts, hp, hq, hover⟩
  obtain ⟨lo, hi, hinterval, hcover⟩ := intervalExhaustion hI hne hord
  choose A G hW hSub using fun n => enlarge_annulus_interval hI hord (hinterval n)
  have fixed (n : ℕ) :
      ∃ (U V : ι → Set ℂ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
        ∀ᶠ i in l.toFilter,
          let Φ := annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
          (∀ u : ℕ, (u : ℝ) ≤ ((n : ℝ) + 1) * returnTime (p i) (q i) →
            AnnulusNestingOn Φ (f^[u]) (A n) (G n) σ) ∧
          ∀ j : ℤ, ∀ z ∈ returnRectangle (lo n) (hi n) (-((n : ℝ) + 1)) ((n : ℝ) + 1),
            ∃ X Y : ℝ, X ∈ Ioo (A n) (G n) ∧ |X - z.re| < 1 / ((n : ℝ)+1) ∧
              |Y - z.im| < 1 / ((n : ℝ)+1) ∧
                Φ X (↑(annulusBaseHeight (p i) (q i) a b j + Y)) =
                  annulusIterateChart f (chart i) (p i) (q i) j z := by
    obtain ⟨U, V, σ, hs, hNest, hChart, _⟩ := annulus hData (hW n)
    have hlo := hSub n (show lo n ∈ Icc (lo n) (hi n) from ⟨le_rfl, (hinterval n).1⟩)
    have hhi := hSub n (show hi n ∈ Icc (lo n) (hi n) from ⟨(hinterval n).1, le_rfl⟩)
    refine ⟨U, V, σ, hs, ?_⟩
    filter_upwards [hNest ((n : ℝ)+1) (by positivity),
      hChart (A n) (G n) Subset.rfl (lo n) hlo 1 zero_lt_one (lo n) (hi n) hlo.1
        (hinterval n).1 hhi.2 ((n : ℝ)+1) (by positivity) (1/((n : ℝ)+1)) (by positivity)]
      with i hn hc
    refine ⟨hn, fun j z hz => ?_⟩
    have hu : ((0 : ℕ) : ℝ) ≤ 1 * (returnTime (p i) (q i) : ℝ) := by simp
    exact (hc 0 hu j).1 z hz
  choose U V σ hσ hfixed using fixed
  let good (n : ℕ) (i : ι) : Prop :=
    let Φ := annulusPhi f (chart i) (U n i) (V n i) (p i) (q i) a b
    (∀ u : ℕ, (u : ℝ) ≤ ((n : ℝ)+1) * returnTime (p i) (q i) →
      AnnulusNestingOn Φ (f^[u]) (A n) (G n) (σ n)) ∧
    ∀ j : ℤ, ∀ z ∈ returnRectangle (lo n) (hi n) (-((n : ℝ)+1)) ((n : ℝ)+1),
      ∃ X Y : ℝ, X ∈ Ioo (A n) (G n) ∧ |X - z.re| < 1 / ((n : ℝ)+1) ∧
        |Y - z.im| < 1 / ((n : ℝ)+1) ∧ Φ X (↑(annulusBaseHeight (p i) (q i) a b j + Y)) =
          annulusIterateChart f (chart i) (p i) (q i) j z
  have hL := returnSliceCount_tendsto l f I chart p q a b hI hne hord ha hb hpos hcharts hp hq
  obtain ⟨level, hlevel, hchosen⟩ := diagonalChoice (good := good) hL hfixed
  have hor : ∀ᶠ i in l.toFilter, σ (level i) = 1 ∨ σ (level i) = -1 :=
    Eventually.of_forall fun i => hσ (level i)
  obtain ⟨sign, hs, hsign⟩ : ∃ sign : ℝ, (sign = 1 ∨ sign = -1) ∧
      ∀ᶠ i in l.toFilter, σ (level i) = sign := by
    rcases l.eventually_or.mp hor with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, h⟩
  let Φ := fun i => annulusPhi f (chart i) (U (level i) i) (V (level i) i) (p i) (q i) a b
  have hNest (α γ : ℝ) (h : IsAnnulusInterval I α γ) (C : ℝ) (hC : 0 < C) :
      ∀ᶠ i in l.toFilter, ∀ u : ℕ, (u : ℝ) ≤ C * returnTime (p i) (q i) →
        AnnulusNestingOn (Φ i) (f^[u]) α γ sign := by
    obtain ⟨n, hn⟩ := hcover h
    obtain ⟨m, hm⟩ := exists_nat_gt C
    filter_upwards [hchosen, hsign, tendsto_atTop.mp hlevel n, tendsto_atTop.mp hlevel m]
      with i hh hsi hni hmi
    intro u hu
    have hc : C ≤ (level i : ℝ) + 1 := by
      have : (m : ℝ) ≤ (level i : ℝ) := by exact_mod_cast hmi
      linarith
    have hN := hh.1 u (hu.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)))
    rw [hsi] at hN
    exact annulusNestingOn_mono hN ((hn _ hni).trans ((hSub _).trans Ioo_subset_Icc_self))
  refine ⟨fun i => U (level i) i, fun i => V (level i) i, sign, hs, hNest, ?_⟩
  intro α γ h s t hsα hst htγ R hR e he
  have hsmall : 0 < min e (min (s-α) (γ-t)) :=
    lt_min he (lt_min (sub_pos.mpr hsα) (sub_pos.mpr htγ))
  obtain ⟨N, hN⟩ := exists_nat_gt (max R (1 / min e (min (s-α) (γ-t))))
  obtain ⟨n, hn⟩ := hcover h
  filter_upwards [hNest α γ h 1 zero_lt_one, hchosen, tendsto_atTop.mp hlevel n,
    tendsto_atTop.mp hlevel N] with i hNest' hgoodi hni hNi
  have hval : (N : ℝ) ≤ (level i : ℝ) := by exact_mod_cast hNi
  have hR' : R ≤ (level i : ℝ) + 1 := by linarith [le_max_left R (1/min e (min (s-α) (γ-t)))]
  have hε : 1 / ((level i : ℝ)+1) < min e (min (s-α) (γ-t)) := by
    apply (div_lt_iff₀ (by positivity : 0 < (level i : ℝ)+1)).mpr
    rw [mul_comm]
    apply (div_lt_iff₀ hsmall).mp
    have hle := le_max_right R (1/min e (min (s-α) (γ-t)))
    linarith
  have hεe := hε.trans_le (min_le_left _ _)
  have hεs := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεt := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hu : ((0 : ℕ) : ℝ) ≤ 1 * (returnTime (p i) (q i) : ℝ) := by simp
  have hEmb := (hNest' 0 hu).1
  rw [Function.iterate_zero] at hEmb
  refine ⟨hEmb, fun j z hz => ?_⟩
  have hzr : z.re ∈ Icc (lo (level i)) (hi (level i)) :=
    hn _ hni ⟨hsα.le.trans hz.1.1, hz.1.2.trans htγ.le⟩
  obtain ⟨X, Y, _, hX, hY, hEq⟩ :=
    hgoodi.2 j z ⟨hzr, ⟨by linarith [hz.2.1], hz.2.2.trans hR'⟩⟩
  exact ⟨X, Y, ⟨by linarith [(abs_lt.mp hX).1, hz.1.1],
    by linarith [(abs_lt.mp hX).2, hz.1.2]⟩, hX.trans hεe, hY.trans hεe, hEq⟩

open private height_cells_finite sliceHeight_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CSeams
open private annulus_preimage from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus

private theorem strip_rectangle_around {I : Set ℝ} (hI : IsOpen I) {x : ℝ} (hx : x ∈ I) :
    ∃ d : ℝ, 0 < d ∧ d < 1 / 4 ∧ Icc (x-d) (x+d) ⊆ I := by
  obtain ⟨d, hd, hdI⟩ := Metric.mem_nhds_iff.mp (hI.mem_nhds hx)
  let r := min (d/2) (1/8)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hrd : r ≤ d/2 := min_le_left ..
  have hr₄ : r ≤ 1/8 := min_le_right ..
  refine ⟨r, hr, by linarith, ?_⟩
  intro y hy
  apply hdI
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

private theorem rectangle_interior_of_strict {s t d e : ℝ} {z : ℂ}
    (hr : z.re ∈ Ioo s t) (hi : z.im ∈ Ioo d e) :
    z ∈ interior (returnRectangle s t d e) := by
  let V := Complex.re ⁻¹' Ioo s t ∩ Complex.im ⁻¹' Ioo d e
  have ho : IsOpen V :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  exact interior_maximal (s := returnRectangle s t d e) (t := V)
    (fun _ hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩) ho ⟨hr, hi⟩

set_option maxHeartbeats 900000 in
/-- Apply the Green estimates on annuli with a common mark and compatible
chart coordinates. -/
private theorem green_slopes_on_marked_annuli
    {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b x σ : ℝ} {c : ι → ℂ}
    (hData : ReturnData l f I chart p q a b) (hx : x ∈ I) (hs : σ = 1 ∨ σ = -1)
    (hRay : ∀ r : ℝ, 0 ≤ r → x + σ*r ∈ I)
    (Φ : (i : ι) → ℝ → AddCircle (returnHeight (p i) (q i) a b) → ℂ)
    (hNest : ∀ α γ, IsAnnulusInterval I α γ → ∀ᶠ i in l.toFilter,
      AnnulusNestingOn (Φ i) id α γ σ)
    (hCoords : ∀ α γ, IsAnnulusInterval I α γ → AnnulusCoordinateControl l f chart p q a b α γ Φ)
    (hcFix : ∀ᶠ i in l.toFilter, (f^[p i]) (c i) = c i)
    (hcNear : ∀ᶠ i in l.toFilter, c i ∈ annulusInnerDisk (Φ i) x ∧
      c i ∈ annulusInnerDisk (Φ i) (x+σ)) :
    let L := fun i => returnSliceCount (p i) (q i)
    let Ξ := fun i (j : ℕ) => annulusIterateChart f (chart i) (p i) (q i) j
    let H := fun i j z => planeGreen (annulusInnerDisk (Φ i) x) (c i) (Ξ i j z)
    let mark : ℂ := ((x + σ : ℝ) : ℂ)
    let A := fun i => sliceHeightMaximum (L i) (H i) mark
    let v := fun i j z => H i j z / A i
    let slope := fun i j z => v i j mark * inwardDistance x σ z
    (∀ᶠ i in l.toFilter, 0 < A i ∧ ∀ j < L i, 0 < v i j mark ∧ v i j mark ≤ 1) ∧
    ∀ K : Set ℂ, IsCompact K → K ⊆ inwardHalfPlane x σ →
      ∀ ε > (0 : ℝ), ∀ᶠ i in l.toFilter, ∀ j < L i, ∀ z ∈ K,
        ‖v i j z - slope i j z‖ < ε ∧
          ‖fderiv ℝ (v i j) z - fderiv ℝ (slope i j) z‖ < ε := by
  obtain ⟨hf, hfn, hIo, hIne, hIord, ha, hb, hpos, hcharts, hp, hq, hover⟩ := hData
  have hData : ReturnData l f I chart p q a b :=
    ⟨hf, hfn, hIo, hIne, hIord, ha, hb, hpos, hcharts, hp, hq, hover⟩
  let x' := x + σ
  have hx' : x' ∈ I := by simpa [x'] using hRay 1 zero_le_one
  have hL := returnSliceCount_tendsto l f I chart p q a b hIo hIne hIord ha hb hpos hcharts hp hq
  have hH := returnHeight_tendsto l p q a b ha hb hL
  have hLp : ∀ᶠ i in l.toFilter, 0 < returnSliceCount (p i) (q i) :=
    (tendsto_atTop.mp hL 1).mono fun _ hi => hi
  have hHp := (tendsto_atTop.mp hH 1).mono (fun _ hi => zero_lt_one.trans_le hi)
  let D := fun i => annulusInnerDisk (Φ i) x
  let E := fun i => annulusInnerDisk (Φ i) x'
  let Ξ := fun i (j : ℕ) => annulusIterateChart f (chart i) (p i) (q i) j
  have hdepth (z X : ℝ) : |σ*(X-x) - σ*(z-x)| = |X-z| := by
    rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul,
      show |σ| = 1 by rcases hs with rfl | rfl <;> norm_num, one_mul]
  have hdom : ∀ᶠ i in l.toFilter,
      Specs.YeChenExp.Geometry.IsRiemannComponent (D i) (c i) ∧
        connectedComponentIn (D i) (c i) = D i ∧ Bornology.IsBounded (D i) ∧
        IsOpen (E i) ∧ c i ∈ E i := by
    have hmin : min x x' ∈ I := min_rec' (· ∈ I) hx hx'
    have hmax : max x x' ∈ I := max_rec' (· ∈ I) hx hx'
    have hInt : IsAnnulusInterval I (min x x') (max x x') :=
      ⟨le_trans (min_le_left ..) (le_max_left ..), hIord.out hmin hmax⟩
    filter_upwards [hHp, hcNear, hNest _ _ hInt] with i hHi hc hn
    obtain ⟨γ, hγ⟩ := hn.2.1 x ⟨min_le_left .., le_max_left ..⟩
    obtain ⟨γ', hγ'⟩ := hn.2.1 x' ⟨min_le_right .., le_max_right ..⟩
    obtain ⟨hD, hDc, hDb⟩ := annulusDisk_green_domain hHi hγ hc.1
    obtain ⟨_, _, hE⟩ := section_sides hHi hγ'
    exact ⟨hD, hDc, hDb, hE.open_inside, hc.2⟩
  have hCharts (s t d e : ℝ) (hS : returnRectangle s t d e ⊆ returnStrip I) :
      ∀ᶠ i in l.toFilter, ∃ V : Set ℂ, returnRectangle s t d e ⊆ V ∧
        ∀ j : ℤ, Specs.YeChenExp.Base.UnivalentOn V
          (annulusIterateChart f (chart i) (p i) (q i) j) := by
    filter_upwards [hpos, returnIterates_univalent l f I chart p q a b hf hIo hIord hcharts hp hq
      1 zero_lt_one s t d e hS] with i hi hu
    obtain ⟨V, hV, hVu⟩ := hu
    refine ⟨V, hV, fun j => hVu _ ?_⟩
    rw [one_mul]
    exact_mod_cast (annulusTime_lt (Nat.add_pos_left hi.1 _) j).le
  apply green_slope_of_chart_geometry l hs _ D E c Ξ hLp hdom
  · intro K hK hKH
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact Eventually.of_forall (fun _ _ _ => ⟨∅, empty_subset _, ⟨isOpen_empty, fun _ hz => hz.elim⟩, fun _ hz => hz.elim⟩)
    let J : Set ℝ := {r | 0 < σ*(r-x)}
    have hJrw : J = Ioi x ∨ J = Iio x := by
      rcases hs with h | h
      · left; ext r; simp [J, h, sub_pos]
      · right; ext r; simp [J, h]
    have hJo : IsOpen J := by
      rcases hJrw with h | h
      · rw [h]; exact isOpen_Ioi
      · rw [h]; exact isOpen_Iio
    have hJc : OrdConnected J := by rcases hJrw with h | h <;> rw [h] <;> infer_instance
    have hJI : J ⊆ I := by
      intro y hy
      have hr : 0 ≤ σ * (y-x) := (show 0 < σ*(y-x) from hy).le
      have heq : x + σ*(σ*(y-x)) = y := by rcases hs with rfl | rfl <;> ring
      exact heq ▸ hRay (σ*(y-x)) hr
    obtain ⟨s, t, d, e, hRQ, hKR⟩ := compact_in_rectangle hJo hJc hK hKH
    obtain ⟨z, hz⟩ := hKne
    have hzR := interior_subset (hKR hz)
    have hst := hzR.1.1.trans hzR.1.2
    have hde := hzR.2.1.trans hzR.2.2
    have hsJ : s ∈ J := hRQ (show Complex.mk s d ∈ returnRectangle s t d e from
      ⟨⟨le_rfl, hst⟩, ⟨le_rfl, hde⟩⟩)
    have htJ : t ∈ J := hRQ (show Complex.mk t d ∈ returnRectangle s t d e from
      ⟨⟨hst, le_rfl⟩, ⟨le_rfl, hde⟩⟩)
    let R := |d| + |e| + 1
    have hR : 0 < R := by positivity
    have hRI : returnRectangle s t (-R) R ⊆ returnStrip I :=
      fun _ hz => hIord.out (hJI hsJ) (hJI htJ) hz.1
    let α := min x s
    let γ := max x t
    have haI : α ∈ I := min_rec' (· ∈ I) hx (hJI hsJ)
    have hgI : γ ∈ I := max_rec' (· ∈ I) hx (hJI htJ)
    obtain ⟨A, G, hInterval, hAG⟩ := enlarge_annulus_interval hIo hIord
      (show IsAnnulusInterval I α γ from
        ⟨(min_le_left ..).trans (le_max_left ..), hIord.out haI hgI⟩)
    have hxAG := hAG (show x ∈ Icc α γ from ⟨min_le_left .., le_max_left ..⟩)
    have hsAG := hAG (show s ∈ Icc α γ from ⟨min_le_right .., hst.trans (le_max_right ..)⟩)
    have htAG := hAG (show t ∈ Icc α γ from ⟨(min_le_right ..).trans hst, le_max_right ..⟩)
    let δ := min (σ*(s-x)) (σ*(t-x)) / 2
    have hδ : 0 < δ := half_pos (lt_min hsJ htJ)
    filter_upwards [hHp, hNest A G hInterval, hCoords A G hInterval s t hsAG.1 hst htAG.2 R hR δ hδ,
      hCharts s t (-R) R hRI, sliceCharts_avoid_fixedPoint hData hcFix hRI]
      with i hHi hn hc hu havoid
    intro j hj
    obtain ⟨V, hV, hUni⟩ := hu
    let Q := returnRectangle s t d e
    have hQR : Q ⊆ returnRectangle s t (-R) R := by
      intro w hw
      exact ⟨hw.1, ⟨by dsimp [R]; linarith [neg_abs_le d, abs_nonneg e, hw.2.1],
        by dsimp [R]; linarith [le_abs_self e, abs_nonneg d, hw.2.2]⟩⟩
    have hSub : interior Q ⊆ V := interior_subset.trans (hQR.trans hV)
    refine ⟨interior Q, hKR, ⟨isOpen_interior, fun w hw => (hUni j).1.2 w (hSub hw)⟩, ?_⟩
    intro w hw
    have hwQ := hQR (interior_subset hw)
    obtain ⟨X, Y, hX, hXerr, _, hEq⟩ := hc.2 j w hwQ
    have hh : δ ≤ σ*(w.re-x) := by
      have hd₁ := min_le_left (σ*(s-x)) (σ*(t-x))
      have hd₂ := min_le_right (σ*(s-x)) (σ*(t-x))
      rcases hs with h | h
      · have hd : δ ≤ σ*(s-x)/2 := div_le_div_of_nonneg_right hd₁ (by norm_num)
        have hp : 0 < σ*(s-x) := hsJ
        rw [h] at hd hp ⊢
        linarith [hwQ.1.1]
      · have hd : δ ≤ σ*(t-x)/2 := div_le_div_of_nonneg_right hd₂ (by norm_num)
        have hp : 0 < σ*(t-x) := htJ
        rw [h] at hd hp ⊢
        linarith [hwQ.1.2]
    have hxDepth : 0 < σ*(X-x) := by
      rw [← hdepth w.re X] at hXerr
      linarith [(abs_lt.mp hXerr).1]
    refine ⟨?_, havoid j w hwQ⟩
    change annulusIterateChart f (chart i) (p i) (q i) (j : ℤ) w ∈ _
    rw [← hEq]
    exact (annulusDisk_section_iff hHi hInterval.1 hn
      (Ioo_subset_Icc_self hxAG) (Ioo_subset_Icc_self hX) _).mpr hxDepth
  · obtain ⟨d, hd, hd₄, hdI⟩ := strip_rectangle_around hIo hx'
    obtain ⟨α, γ, hInterval, hAG⟩ := enlarge_annulus_interval hIo hIord
      (show IsAnnulusInterval I (x'-d) (x'+d) from ⟨by linarith, hdI⟩)
    have hlo := hAG (show x'-d ∈ Icc (x'-d) (x'+d) from ⟨le_rfl, by linarith⟩)
    have hhi := hAG (show x'+d ∈ Icc (x'-d) (x'+d) from ⟨by linarith, le_rfl⟩)
    let R := max a b + d + 1
    let Q := returnRectangle (x'-d) (x'+d) (-R) R
    have hR : 0 < R := by dsimp [R]; linarith [ha.trans_le (le_max_left a b)]
    have hQI : Q ⊆ returnStrip I := fun _ hz => hdI hz.1
    refine ⟨Q, rectangle_compact .., ?_, ?_⟩
    · intro z hz
      have hz' := hz.1
      change 0 < σ*(z.re-x)
      rcases hs with h | h <;> dsimp [x'] at hz' <;> rw [h] at hz' ⊢ <;>
        obtain ⟨hl, hu⟩ := hz' <;> linarith
    let ε := d / 4
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hH' : ∀ᶠ i in l.toFilter, d+2*ε < returnHeight (p i) (q i) a b :=
      (tendsto_atTop.mp hH (d+2*ε+1)).mono (fun _ h => by linarith)
    filter_upwards [hpos, hH', hNest α γ hInterval, hCoords α γ hInterval (x'-d) (x'+d) hlo.1
      (by linarith) hhi.2 R hR ε hε, hCharts _ _ _ _ hQI] with i hpi hH hN hCoord hU
    have hxA : x' ∈ Icc α γ := ⟨by linarith [hlo.1], by linarith [hhi.2]⟩
    obtain ⟨hHi, hCells⟩ := height_cells_finite hpi.1 hpi.2 ha hb
    obtain ⟨γ', hγ'⟩ := hN.2.1 x' hxA
    obtain ⟨hk, _, hh⟩ := section_sides hHi hγ'
    intro w hw
    obtain ⟨v, rfl⟩ : w ∈ range (Φ i x') := by rwa [← hk, ← hh.frontier_inside]
    obtain ⟨j, v, hj, hv, hvEq⟩ := hCells v
    have hvR := hv.2.le.trans (sliceHeight_bounds (p i) (q i) a b (j : ℤ)).2
    have hbox : returnRectangle (x'-d) (x'+d) (v-d) (v+d) ⊆ Q := by
      intro z hz
      exact ⟨hz.1, ⟨by dsimp [R]; linarith [hz.2.1, hv.1, ha.trans_le (le_max_left a b)],
        by dsimp [R]; linarith [hz.2.2]⟩⟩
    obtain ⟨V, hV, hVi⟩ := hU
    obtain ⟨z, hz, _, _, he⟩ := annulus_preimage hε (by dsimp [ε]; linarith) hH
      hlo.1 hhi.2 hCoord.1 ⟨V, hbox.trans hV, hVi j⟩ (fun w hw => hCoord.2 j w (hbox hw))
    exact ⟨j, hj, z, hbox hz, he.trans (congrArg (Φ i x') hvEq)⟩
  · intro ζ hζ
    obtain ⟨d, hd, hd₄, hdI⟩ := strip_rectangle_around hIo hx
    let R := |ζ.im| + d + 1
    let Q := returnRectangle (x-d) (x+d) (-R) R
    have hR : 0 < R := by positivity
    have hQI : Q ⊆ returnStrip I := fun _ hz => hdI hz.1
    let s := min (x-d) x'
    let t := max (x+d) x'
    have hsI : s ∈ I := min_rec' (· ∈ I) (hdI ⟨le_rfl, by linarith⟩) hx'
    have htI : t ∈ I := max_rec' (· ∈ I) (hdI ⟨by linarith, le_rfl⟩) hx'
    obtain ⟨α, γ, hInterval, hAG⟩ := enlarge_annulus_interval hIo hIord
      (show IsAnnulusInterval I s t from
        ⟨(min_le_left ..).trans (le_trans (by linarith) (le_max_left ..)), hIord.out hsI htI⟩)
    have hlo := hAG (show x-d ∈ Icc s t from ⟨min_le_left .., by dsimp [t]; linarith [le_max_left (x+d) x']⟩)
    have hhi := hAG (show x+d ∈ Icc s t from ⟨by dsimp [s]; linarith [min_le_left (x-d) x'], le_max_left ..⟩)
    have hxA : x ∈ Icc α γ := ⟨by linarith [hlo.1], by linarith [hhi.2]⟩
    have hx'A : x' ∈ Icc α γ := Ioo_subset_Icc_self (hAG ⟨min_le_right .., le_max_right ..⟩)
    have hsmall : closedBall ζ (d/2) ⊆ interior Q := by
      intro z hz
      have hn : ‖z-ζ‖ ≤ d/2 := by simpa [dist_eq_norm] using hz
      have hre := (Complex.abs_re_le_norm (z-ζ)).trans hn
      have him := (Complex.abs_im_le_norm (z-ζ)).trans hn
      simp only [Complex.sub_re, Complex.sub_im] at hre him
      have hre' := abs_le.mp hre
      have him' := abs_le.mp him
      exact rectangle_interior_of_strict
        ⟨by linarith [hre'.1], by linarith [hre'.2]⟩
        ⟨by dsimp [R]; linarith [him'.1, neg_abs_le ζ.im],
          by dsimp [R]; linarith [him'.2, le_abs_self ζ.im]⟩
    have hcoords (e : ℝ) (he : 0 < e) :=
      hCoords α γ hInterval (x-d) (x+d) hlo.1 (by linarith) hhi.2 R hR e he
    refine ⟨d/2, by positivity, ?_, ?_⟩
    · filter_upwards [hHp, hNest α γ hInterval, hcoords (1/4) (by norm_num),
        hCharts _ _ _ _ hQI] with i hHi hN hc hUni
      intro j hj
      obtain ⟨V, hV, hVi⟩ := hUni
      have hSub : interior Q ⊆ V := interior_subset.trans hV
      refine ⟨interior Q, hsmall, ⟨isOpen_interior, fun z hz => (hVi j).1.2 z (hSub hz)⟩, ?_⟩
      intro z hz
      have hzQ := interior_subset hz
      obtain ⟨X, Y, hX, hXerr, _, he⟩ := hc.2 j z hzQ
      have hX' := Ioo_subset_Icc_self hX
      have hxLess : 0 < σ*(x'-X) := by
        obtain ⟨ha, hb⟩ := hzQ.1
        obtain ⟨hc, hd⟩ := abs_lt.mp hXerr
        rcases hs with h | h <;> dsimp [x'] <;> rw [h] <;> linarith
      have nest := (hN.2.2.2 α ⟨le_rfl, hInterval.1⟩ γ ⟨hInterval.1, le_rfl⟩ hInterval.1).1.2
      have hnot : Ξ i j z ∉ closure (E i) := by
        intro hh
        have hk := nest X hX' x' hx'A hxLess hh
        change annulusIterateChart f (chart i) (p i) (q i) (j : ℤ) z ∈ _ at hk
        rw [← he] at hk
        have ho := (annulusDisk_section_iff hHi hInterval.1 hN hX' hX' _).mp hk
        simp at ho
      exact ⟨fun hz => hnot (subset_closure hz), by
        by_cases hz : Ξ i j z ∈ D i
        · exact Or.inl ⟨hz, hnot⟩
        · exact Or.inr hz⟩
    · intro δ hδ
      filter_upwards [hHp, hNest α γ hInterval, hcoords δ hδ] with i hHi hN hc
      intro j hj z hz hm
      have hzQ := interior_subset (hsmall (ball_subset_closedBall hz))
      obtain ⟨X, Y, hX, hXerr, _, he⟩ := hc.2 j z hzQ
      change annulusIterateChart f (chart i) (p i) (q i) (j : ℤ) z ∈ _ at hm
      rw [← he] at hm
      have hh := (annulusDisk_section_iff hHi hInterval.1 hN hxA (Ioo_subset_Icc_self hX) _).mp hm
      rw [← hdepth z.re X] at hXerr
      rw [hζ]
      linarith [(abs_lt.mp hXerr).2]

open Specs.YeChenExp.Winding (ComplexCurve IsLogLift)
open Specs.YeChenExp.Jordan (imageTraversal)
open private circle_closed from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Jordan

private theorem winding_negate_loop (γ : ComplexCurve) (b : ℂ) (hγ : γ 1 = γ 0)
    (hab : ∀ t, γ t ≠ b) :
    winding (ContinuousMap.const _ b - γ) 0 = winding γ b := by
  let δ : ComplexCurve := ContinuousMap.const _ b - γ
  obtain ⟨L, ⟨_, hL⟩, _⟩ :=
    logContinuation γ b (Complex.log (γ 0 - b)) hab (Complex.exp_log (sub_ne_zero.mpr (hab 0)))
  let L' : ComplexCurve := L + ContinuousMap.const _ ((Real.pi : ℂ) * Complex.I)
  have hL' : IsLogLift δ 0 L' := by
    intro t
    have hEq := hL t
    change Complex.exp (L t + (Real.pi : ℂ) * Complex.I) = b - γ t - 0
    rw [Complex.exp_add, Complex.exp_pi_mul_I, hEq]
    ring
  have hδ : δ 1 = δ 0 := by change b - γ 1 = b - γ 0; rw [hγ]
  have hj := winding_log_jump γ b L hγ hL
  have hj' := winding_log_jump δ 0 L' hδ hL'
  have he : L' 1 - L' 0 = L 1 - L 0 := by
    change (L 1 + (Real.pi : ℂ) * Complex.I) - (L 0 + (Real.pi : ℂ) * Complex.I) = L 1 - L 0
    ring
  rw [he, hj] at hj'
  have ht : Specs.YeChenExp.Winding.turn ≠ 0 := by
    unfold Specs.YeChenExp.Winding.turn
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact_mod_cast (mul_right_cancel₀ ht hj').symm

private theorem winding_displace_by_inside_loop
    {D : Set ℂ} (hD : SimplyConnectedSpace D) (γ β : ComplexCurve)
    (hγ : γ 1 = γ 0) (hβ : β 1 = β 0)
    (hγout : ∀ t, γ t ∉ D) (hβin : ∀ t, β t ∈ D) :
    winding (β - γ) 0 = winding γ (β 0) := by
  let m : D := ⟨β 0, hβin 0⟩
  let p : Path m m := {
    toFun := fun t => ⟨β t, hβin t⟩
    continuous_toFun := β.continuous.subtype_mk _
    source' := rfl
    target' := Subtype.ext hβ }
  obtain ⟨hom⟩ := SimplyConnectedSpace.paths_homotopic p (Path.refl m)
  let H : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun ts => (hom (ts.2, ts.1)).val - γ ts.1,
      (continuous_subtype_val.comp (hom.continuous.comp continuous_swap)).sub
        (γ.continuous.comp continuous_fst)⟩
  calc
    _ = winding (ContinuousMap.const _ (β 0) - γ) 0 := by
      apply winding_homotopy _ _ _ H
      · rintro ⟨t, s⟩
        exact sub_ne_zero.mpr (fun he => hγout t (he ▸ (hom (s,t)).property))
      · intro s
        change (hom (s, 1)).val - γ 1 = (hom (s, 0)).val - γ 0
        rw [hom.target, hom.source, hγ]
      · intro t
        change (hom (0,t)).val - γ t = β t - γ t
        rw [hom.apply_zero]
        rfl
      · intro t
        change (hom (1,t)).val - γ t = β 0 - γ t
        rw [hom.apply_one]
        rfl
    _ = _ := winding_negate_loop γ (β 0) hγ (fun t he => hγout t (he.symm ▸ hβin 0))

set_option maxHeartbeats 600000 in
/-- Deform the image horizontally along the same angular coordinate. This
avoids the original boundary point because the angular coordinates differ. -/
private theorem annulus_fixed_point_of_angle
    {H α upper σ x y : ℝ} {Φ : ℝ → AddCircle H → ℂ} {F : ℂ → ℂ}
    (hH : 0 < H) (hla : α ≤ upper) (hN : AnnulusNestingOn Φ id α upper σ)
    (hx : x ∈ Icc α upper) (hy : y ∈ Icc α upper) (hxy : 0 < σ*(y-x))
    (hF : Differentiable ℂ F)
    (hAngle : ∀ v : AddCircle H, ∃ X ∈ Icc α upper, ∃ w : AddCircle H,
      w ≠ v ∧ Φ X w = F (Φ x v)) :
    ∃! z : ℂ, z ∈ annulusInnerDisk Φ x ∧ F z = z := by
  let D := annulusInnerDisk Φ x
  obtain ⟨γ₀, hγ₀⟩ := hN.2.1 x hx
  obtain ⟨htrace, E, hSides⟩ := section_sides hH hγ₀
  obtain ⟨b, hb⟩ := hSides.connected_inside.nonempty
  have hDsc : SimplyConnectedSpace D := by
    obtain ⟨hR, he, _⟩ := annulusDisk_green_domain hH hγ₀ hb
    change SimplyConnectedSpace (annulusInnerDisk Φ x)
    rw [← he]
    exact hR.2.2.1
  have hEmb : Topology.IsEmbedding (annulusCylinderMap Φ α upper) := hN.1
  let γ := γ₀.traversal
  have hγ (t : unitInterval) : γ t = Φ x (↑(H*(t : ℝ))) := hγ₀ t
  have hgcl : γ 1 = γ 0 := circle_closed γ₀.curve
  have hγnot : ∀ t, γ t ∉ D := by
    intro t
    have ht : γ t ∈ γ₀.trace := ⟨_, rfl⟩
    rw [← hSides.frontier_inside] at ht
    exact fun h => (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hSides.open_inside)) ht h
  classical
  let S := Icc α upper × AddCircle H
  have hHave (t : unitInterval) : ∃ P : S, P.2 ≠ (↑(H*(t : ℝ)) : AddCircle H) ∧
      annulusCylinderMap Φ α upper P = F (γ t) := by
    obtain ⟨X, hX, v, hv, he⟩ := hAngle (↑(H*(t : ℝ)) : AddCircle H)
    exact ⟨(⟨X, hX⟩, v), hv, he.trans (congrArg F (hγ t).symm)⟩
  choose G hG using hHave
  have hGcont : Continuous G := hEmb.continuous_iff.mpr (by
    have he : annulusCylinderMap Φ α upper ∘ G = F ∘ γ := funext fun t => (hG t).2
    rw [he]
    exact hF.continuous.comp γ.continuous)
  have hGcl : G 1 = G 0 := hEmb.injective ((hG 1).2.trans ((congrArg F hgcl).trans (hG 0).2.symm))
  let J (ts : unitInterval × unitInterval) : Icc α upper :=
    ⟨(1-(ts.2 : ℝ))*(G ts.1).1.val + (ts.2 : ℝ)*y,
      (convex_Icc α upper) (G ts.1).1.property hy (by linarith [ts.2.2.2]) ts.2.2.1 (by ring)⟩
  let P (ts : unitInterval × unitInterval) : S := (J ts, (G ts.1).2)
  have hPc : Continuous P := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      have hfirst : Continuous (fun ts : unitInterval × unitInterval => (G ts.1).1.val) :=
        continuous_subtype_val.comp (continuous_fst.comp (hGcont.comp continuous_fst))
      have hsecond : Continuous (fun ts : unitInterval × unitInterval => (ts.2 : ℝ)) :=
        continuous_subtype_val.comp continuous_snd
      change Continuous (fun ts : unitInterval × unitInterval =>
        (1-(ts.2 : ℝ)) * (G ts.1).1.val + (ts.2 : ℝ)*y)
      exact ((continuous_const.sub hsecond).mul hfirst).add (hsecond.mul continuous_const)
    · exact continuous_snd.comp (hGcont.comp continuous_fst)
  let B : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun ts => annulusCylinderMap Φ α upper (P ts) - γ ts.1,
      (hEmb.continuous.comp hPc).sub (γ.continuous.comp continuous_fst)⟩
  let β : ComplexCurve := ⟨fun t => Φ y (G t).2,
    hEmb.continuous.comp (continuous_const.prodMk (continuous_snd.comp hGcont) :
      Continuous (fun t => ((⟨y, hy⟩ : Icc α upper), (G t).2)))⟩
  have hβin (t : unitInterval) : β t ∈ D :=
    (annulusDisk_section_iff hH hla hN hx hy (G t).2).mpr hxy
  have hβcl : β 1 = β 0 := by change Φ y (G 1).2 = Φ y (G 0).2; rw [hGcl]
  have hAvoid (v : AddCircle H) : F (Φ x v) ≠ Φ x v := by
    obtain ⟨X, hX, w, hw, he⟩ := hAngle v
    intro h
    have hP : ((⟨X, hX⟩ : Icc α upper), w) = ((⟨x, hx⟩ : Icc α upper), v) :=
      hEmb.injective (he.trans h)
    exact hw (congrArg Prod.snd hP)
  let F' := fun z => F z - z
  have hFan : HolomorphicOn univ F' := ⟨isOpen_univ, fun z _ => (hF z).sub differentiableAt_id⟩
  have hF' : ContinuousOn F' (range γ) := (hF.continuous.sub continuous_id).continuousOn
  have hW : winding (imageTraversal γ F' hF') 0 = winding γ (β 0) := by
    rw [← winding_displace_by_inside_loop hDsc γ β hgcl hβcl hγnot hβin]
    apply winding_homotopy _ _ _ B
    · rintro ⟨t,s⟩
      intro hz
      have he : annulusCylinderMap Φ α upper (P (t,s)) = γ t := sub_eq_zero.mp hz
      rw [hγ] at he
      exact (hG t).1 (congrArg Prod.snd
        (hEmb.injective (a₂ := (⟨x, hx⟩, ↑(H*(t : ℝ)))) he))
    · intro s
      have hP : P (1,s) = P (0,s) := by
        apply Prod.ext
        · apply Subtype.ext
          change (1-(s : ℝ))*(G 1).1.val+(s : ℝ)*y = (1-(s : ℝ))*(G 0).1.val+(s : ℝ)*y
          rw [hGcl]
        · change (G 1).2 = (G 0).2
          rw [hGcl]
      change annulusCylinderMap Φ α upper (P (1,s)) - γ 1 =
        annulusCylinderMap Φ α upper (P (0,s)) - γ 0
      rw [hP, hgcl]
    · intro t
      have hP : P (t,0) = G t := by
        apply Prod.ext
        · apply Subtype.ext
          change (1-(0 : ℝ))*(G t).1.val+0*y = (G t).1.val
          ring
        · rfl
      change annulusCylinderMap Φ α upper (P (t,0)) - γ t = F (γ t) - γ t
      rw [hP, (hG t).2]
    · intro t
      have hP : P (t,1) = ((⟨y, hy⟩ : Icc α upper), (G t).2) := by
        apply Prod.ext
        · apply Subtype.ext
          change (1-(1 : ℝ))*(G t).1.val+1*y = y
          ring
        · rfl
      change annulusCylinderMap Φ α upper (P (t,1)) - γ t = β t - γ t
      rw [hP]
      rfl
  obtain ⟨k, hk, hidx, n, ⟨roots, hroots, hord, hn⟩, hcount⟩ :=
    jordanArgumentPrinciple γ₀ D E univ F' 0 hSides (subset_univ _) hFan (by
      intro w hw
      rw [htrace] at hw
      obtain ⟨v, rfl⟩ := hw
      exact sub_ne_zero.mpr (hAvoid v))
  have hk' : k ≠ 0 := by rcases hk with rfl | rfl <;> norm_num
  have hn' : n = 1 := by
    have he : k * (n : ℤ) = k * 1 :=
      (hcount hF').symm.trans (hW.trans ((hidx (β 0) (hβin 0)).trans (mul_one _).symm))
    exact_mod_cast mul_left_cancel₀ hk' he
  have hroot : roots.Nonempty := by
    by_contra hn₀
    have he := Finset.not_nonempty_iff_eq_empty.mp hn₀
    simp [he, hn'] at hn
  obtain ⟨z, hz⟩ := hroot
  have hz' : z ∈ D ∧ F z = z := by
    have h := (hroots z).mp hz
    exact ⟨h.1, sub_eq_zero.mp h.2⟩
  refine ⟨z, hz', ?_⟩
  intro w hw
  by_contra hne
  have hw' := (hroots w).mpr ⟨hw.1, sub_eq_zero.mpr hw.2⟩
  have hpair : ({w,z} : Finset ℂ) ⊆ roots := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hw'
    · rw [Finset.mem_singleton.mp ha]
      exact hz
  have hle := Finset.sum_le_sum_of_subset hpair
    (f := fun a => analyticOrderNatAt (fun u => F' u - 0) a)
  rw [← hn, hn'] at hle
  rw [Finset.sum_insert (by simpa using hne), Finset.sum_singleton] at hle
  have hwpos := hord w hw'
  have hzpos := hord z hz
  omega

open private eq_of_circle_eq annulus_section_motion jordan_inside_mono from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CAnnulus

set_option maxHeartbeats 750000 in
private theorem eventual_annulus_fixedPoint
    {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b σ x : ℝ}
    (hData : ReturnData l f I chart p q a b) (hx : x ∈ I) (hs : σ = 1 ∨ σ = -1)
    (Φ : (i : ι) → ℝ → AddCircle (returnHeight (p i) (q i) a b) → ℂ)
    (hNest : ∀ α γ, IsAnnulusInterval I α γ → ∀ᶠ i in l.toFilter,
      AnnulusNestingOn (Φ i) id α γ σ)
    (hCoords : ∀ α γ, IsAnnulusInterval I α γ → AnnulusCoordinateControl l f chart p q a b α γ Φ) :
    ∀ᶠ i in l.toFilter, ∃! z : ℂ, z ∈ annulusInnerDisk (Φ i) x ∧ (f^[p i]) z = z := by
  obtain ⟨hf, hfn, hIo, hIne, hord, ha, hb, hpos, hcharts, hp, hq, hov⟩ := hData
  obtain ⟨d₀, hd₀, _, hInt⟩ := strip_rectangle_around hIo hx
  let d := d₀/3
  have hd : 0 < d := by dsimp [d]; positivity
  have hsub : Icc (x-2*d) (x+2*d) ⊆ I := by
    intro y hy
    apply hInt
    rcases hy with ⟨hl, hu⟩
    exact ⟨by dsimp [d] at hl; linarith, by dsimp [d] at hu; linarith⟩
  obtain ⟨α, γ, hI, hm⟩ :=
    enlarge_annulus_interval hIo hord (show IsAnnulusInterval I (x-2*d) (x+2*d) from ⟨by linarith, hsub⟩)
  have hlo := hm (show x-2*d ∈ Icc (x-2*d) (x+2*d) from ⟨le_rfl, by linarith⟩)
  have hhi := hm (show x+2*d ∈ Icc (x-2*d) (x+2*d) from ⟨by linarith, le_rfl⟩)
  have hxI : x ∈ Icc α γ := ⟨by linarith [hlo.1], by linarith [hhi.2]⟩
  have hyI : x + σ*d ∈ Icc α γ := Ioo_subset_Icc_self (hm (by
    rcases hs with h | h <;> rw [h] <;> constructor <;> linarith))
  have hxy : 0 < σ * (x + σ*d - x) := by rcases hs with rfl | rfl <;> ring_nf <;> linarith
  let R := max a b + a + 2*d + 1
  have hR : 0 < R := by dsimp [R]; linarith [ha.trans_le (le_max_left a b)]
  let Q := returnRectangle (x-2*d) (x+2*d) (-R) R
  have hQI : Q ⊆ returnStrip I := fun _ hz => hsub hz.1
  let ε := min (d/8) (a/8)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεd : ε ≤ d/8 := min_le_left ..
  have hεa : ε ≤ a/8 := min_le_right ..
  obtain ⟨s,t,b₀,b₁, _, _, _, hpdom, hplim⟩ := hp (rectangle_compact ..) hQI
  have hU := returnIterates_univalent l f I chart p q a b hf hIo hord hcharts hp hq
    1 zero_lt_one (x-2*d) (x+2*d) (-R) R hQI
  have hH := returnHeight_tendsto l p q a b ha hb
    (returnSliceCount_tendsto l f I chart p q a b hIo hIne hord ha hb hpos hcharts hp hq)
  have hLarge : ∀ᶠ i in l.toFilter, max (d+2*ε) (2*a) < returnHeight (p i) (q i) a b :=
    (tendsto_atTop.mp hH (max (d+2*ε) (2*a)+1)).mono (fun _ hi => by linarith)
  filter_upwards [hpos, hLarge, hNest α γ hI, hCoords α γ hI (x-2*d) (x+2*d) hlo.1
    (by linarith) hhi.2 R hR ε hε, hU, hpdom, Metric.tendstoUniformlyOn_iff.mp hplim ε hε]
    with i hpi hHi hn hc hu hdom hlim
  obtain ⟨V, hV, hVi⟩ := hu
  obtain ⟨hHpos, hCells⟩ := height_cells_finite hpi.1 hpi.2 ha hb
  apply annulus_fixed_point_of_angle hHpos hI.1 hn hxI hyI hxy (hf.iterate (p i))
  intro y
  obtain ⟨j, v, hj, hv, rfl⟩ := hCells y
  let k := annulusTime (p i) (q i) j
  have hk : (k : ℝ) ≤ 1 * returnTime (p i) (q i) := by
    rw [one_mul]
    exact_mod_cast (annulusTime_lt (Nat.add_pos_left hpi.1 _) (j : ℤ)).le
  have hvr := hv.2.le.trans (sliceHeight_bounds (p i) (q i) a b (j : ℤ)).2
  have hBox : returnRectangle (x-d) (x+d) (v-d) (v+d) ⊆ Q := by
    intro z hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      ⟨by dsimp [R]; linarith [hz.2.1, hv.1, ha.trans_le (le_max_left a b)],
       by dsimp [R]; linarith [hz.2.2]⟩⟩
  obtain ⟨z, hz, hzx, hzv, hEq⟩ := annulus_preimage hε (by linarith)
    ((le_max_left _ _).trans_lt hHi) (by linarith [hlo.1]) (by linarith [hhi.2])
    hc.1 ⟨V, hBox.trans hV, hVi k hk⟩ (fun w hw => hc.2 j w (hBox hw))
  let w := returnMap f (chart i) (interior (returnRectangle s t b₀ b₁)) (p i) z
  have hnorm : ‖z + (a : ℂ) * Complex.I - w‖ < ε := by
    simpa only [dist_eq_norm] using hlim z (hBox hz)
  have hzre := (Complex.abs_re_le_norm _).trans_lt hnorm
  have hzim := (Complex.abs_im_le_norm _).trans_lt hnorm
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, add_zero,
    Complex.sub_im, Complex.add_im, Complex.mul_im, mul_one] at hzre hzim
  have hwQ : w ∈ Q := by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hzre
    obtain ⟨h₃,h₄⟩ := abs_lt.mp hzim
    obtain ⟨h₅,h₆⟩ := abs_lt.mp hzx
    obtain ⟨h₇,h₈⟩ := abs_lt.mp hzv
    exact ⟨⟨by linarith, by linarith⟩,
      ⟨by dsimp [R]; linarith [hv.1, ha.trans_le (le_max_left a b)],
        by dsimp [R]; linarith⟩⟩
  obtain ⟨X,Y,hX,_,hY,hXY⟩ := hc.2 j w hwQ
  refine ⟨X, Ioo_subset_Icc_self hX, ↑(annulusBaseHeight (p i) (q i) a b j + Y), ?_, ?_⟩
  · intro he
    simp only [AddCircle.coe_add] at he
    have he' : Y = v := eq_of_circle_eq (add_left_cancel he) (by
      apply abs_lt.mpr
      have hHbig := (le_max_right (d+2*ε) (2*a)).trans_lt hHi
      exact ⟨by linarith [(abs_lt.mp hY).1, (abs_lt.mp hzim).2, (abs_lt.mp hzv).1],
        by linarith [(abs_lt.mp hY).2, (abs_lt.mp hzim).1, (abs_lt.mp hzv).2]⟩)
    linarith [(abs_lt.mp hY).1, (abs_lt.mp hzim).2, (abs_lt.mp hzv).1]
  · change annulusIterateChart f (chart i) (p i) (q i) (j : ℤ) z = _ at hEq
    rw [hXY, ← hEq]
    change (f^[k]) (chart i w) = (f^[p i]) ((f^[k]) (chart i z))
    rw [(returnMap_spec (hdom (hBox hz))).2, ← iterate_add_apply, Nat.add_comm,
      iterate_add_apply]

set_option maxHeartbeats 600000 in
private theorem common_annulus_center
    {ι : Type} {l : Ultrafilter ι} {f : ℂ → ℂ} {I : Set ℝ}
    {chart : ι → ℂ → ℂ} {p q : ι → ℕ} {a b σ x : ℝ}
    (hData : ReturnData l f I chart p q a b) (hx : x ∈ I) (hs : σ = 1 ∨ σ = -1)
    (Φ : (i : ι) → ℝ → AddCircle (returnHeight (p i) (q i) a b) → ℂ)
    (hNest : ∀ α γ, IsAnnulusInterval I α γ → ∀ C > (0 : ℝ), ∀ᶠ i in l.toFilter,
      ∀ u : ℕ, (u : ℝ) ≤ C * returnTime (p i) (q i) →
        AnnulusNestingOn (Φ i) (f^[u]) α γ σ)
    (hCoords : ∀ α γ, IsAnnulusInterval I α γ → AnnulusCoordinateControl l f chart p q a b α γ Φ) :
    ∃ c : ι → ℂ, ∀ y ∈ I, 0 ≤ σ * (y-x) → ∀ᶠ i in l.toFilter,
      c i ∈ annulusInnerDisk (Φ i) y ∧ (f^[p i]) (c i) = c i ∧
      (f^[returnGCD (p i) (q i)]) (c i) = c i ∧
      ∀ z ∈ annulusInnerDisk (Φ i) y, (f^[p i]) z = z → z = c i := by
  obtain ⟨hf, hfn, hIo, hIne, hord, ha, hb, hpos, hcharts, hp, hq, hov⟩ := hData
  have hData : ReturnData l f I chart p q a b :=
    ⟨hf, hfn, hIo, hIne, hord, ha, hb, hpos, hcharts, hp, hq, hov⟩
  have hZero (i : ι) : ((0 : ℕ) : ℝ) ≤ 1 * (returnTime (p i) (q i) : ℝ) := by simp
  have hNest₀ (α γ) (hI : IsAnnulusInterval I α γ) :
      ∀ᶠ i in l.toFilter, AnnulusNestingOn (Φ i) id α γ σ :=
    (hNest α γ hI 1 zero_lt_one).mono fun i hi => by simpa using hi 0 (hZero i)
  classical
  let D := fun i => annulusInnerDisk (Φ i)
  let c (i : ι) := if h : ∃! z : ℂ, z ∈ D i x ∧ (f^[p i]) z = z then h.exists.choose else 0
  have hc : ∀ᶠ i in l.toFilter, c i ∈ D i x ∧ (f^[p i]) (c i) = c i ∧
      ∀ z ∈ D i x, (f^[p i]) z = z → z = c i := by
    filter_upwards [eventual_annulus_fixedPoint hData hx hs Φ hNest₀ hCoords] with i hi
    have hi' : ∃! z : ℂ, z ∈ D i x ∧ (f^[p i]) z = z := hi
    rw [show c i = hi'.exists.choose from dite_eq_left hi']
    exact ⟨hi'.exists.choose_spec.1, hi'.exists.choose_spec.2,
      fun z hz hfz => hi'.unique ⟨hz, hfz⟩ hi'.exists.choose_spec⟩
  have hyc (y : ℝ) (hy : y ∈ I) (hyx : 0 ≤ σ*(y-x)) :
      ∀ᶠ i in l.toFilter, c i ∈ D i y ∧ ∀ z ∈ D i y, (f^[p i]) z = z → z = c i := by
    by_cases heq : y = x
    · subst y
      exact hc.mono fun _ hi => ⟨hi.1, hi.2.2⟩
    have hσ : σ ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have hlt := lt_of_le_of_ne hyx (Ne.symm (mul_ne_zero hσ (sub_ne_zero.mpr heq)))
    have hI : IsAnnulusInterval I (min x y) (max x y) :=
      ⟨(min_le_left ..).trans (le_max_left ..), hord.out (min_rec' (· ∈ I) hx hy)
        (max_rec' (· ∈ I) hx hy)⟩
    filter_upwards [hc, hNest₀ _ _ hI, eventual_annulus_fixedPoint hData hy hs Φ hNest₀ hCoords]
      with i hci hni hyi
    have hsub := (hni.2.2.2 _ ⟨le_rfl,hI.1⟩ _ ⟨hI.1,le_rfl⟩ hI.1).1.2
      x ⟨min_le_left .., le_max_left ..⟩ y ⟨min_le_right .., le_max_right ..⟩ hlt
    obtain ⟨z, hz, _⟩ := hyi
    exact ⟨(hci.2.2 z (hsub (subset_closure hz.1)) hz.2) ▸ hz.1,
      fun w hw hfw => hci.2.2 w (hsub (subset_closure hw)) hfw⟩
  obtain ⟨d, hd, _, hInt⟩ := strip_rectangle_around hIo hx
  let x' := x + σ*d
  have hx' : x' ∈ I := hInt (by rcases hs with h | h <;> dsimp [x'] <;> rw [h] <;> constructor <;> linarith)
  have hxx' : 0 < σ*(x'-x) := by rcases hs with h | h <;> dsimp [x'] <;> rw [h] <;> ring_nf <;> linarith
  obtain ⟨α, γ, hI, hSub⟩ := enlarge_annulus_interval hIo hord
    (show IsAnnulusInterval I (min x x') (max x x') from
      ⟨(min_le_left ..).trans (le_max_left ..), hord.out (min_rec' (· ∈ I) hx hx')
        (max_rec' (· ∈ I) hx hx')⟩)
  have hxA := hSub (show x ∈ Icc (min x x') (max x x') from ⟨min_le_left .., le_max_left ..⟩)
  have hx'A := hSub (show x' ∈ Icc (min x x') (max x x') from ⟨min_le_right .., le_max_right ..⟩)
  let ε := σ*(x'-x)/2
  have hε : 0 < ε := half_pos hxx'
  have hMotion := annulus_section_motion hData hI le_rfl le_rfl (hCoords α γ hI)
    x' x' hx'A.1 le_rfl hx'A.2 1 zero_lt_one ε hε
  have hgfix : ∀ᶠ i in l.toFilter, (f^[returnGCD (p i) (q i)]) (c i) = c i := by
    filter_upwards [hc, hyc x' hx' hxx'.le, hpos, hNest α γ hI 1 zero_lt_one, hMotion]
      with i hci hci' hpi hn hm
    let g := returnGCD (p i) (q i)
    have hgu : (g : ℝ) ≤ 1 * (returnTime (p i) (q i) : ℝ) := by
      rw [one_mul]
      exact_mod_cast Nat.le_of_dvd (Nat.add_pos_left hpi.1 _) (Nat.gcd_dvd_right ..)
    have hNo : AnnulusNestingOn (Φ i) id α γ σ := by simpa using hn 0 (hZero i)
    let Ψ := fun X y => (f^[g]) (Φ i X y)
    have hNi := hn g hgu
    have hH := (height_cells_finite hpi.1 hpi.2 ha hb).1
    obtain ⟨c₀, hc₀⟩ := hNo.2.1 x (Ioo_subset_Icc_self hxA)
    obtain ⟨c₁, hc₁⟩ := hNi.2.1 x' (Ioo_subset_Icc_self hx'A)
    obtain ⟨_, E₀, hE₀⟩ := section_sides hH hc₀
    obtain ⟨ht, E₁, hE₁⟩ := section_sides (Φ := Ψ) hH hc₁
    have htr : c₁.trace ⊆ D i x := by
      rw [ht]
      rintro _ ⟨y, rfl⟩
      obtain ⟨X, hX, Y, hYe, hEq⟩ := hm g hgu (dvd_refl _) x' ⟨le_rfl, le_rfl⟩ y
      have hin : 0 < σ * (X-x) := by
        rcases hs with h | h
        · rw [h, one_mul] at hxx' ⊢
          have he : ε = (x'-x)/2 := by simp [ε, h]
          linarith [(abs_lt.mp hYe).1]
        · rw [h, neg_mul, one_mul] at hxx' ⊢
          have he : ε = -(x'-x)/2 := by simp [ε, h]
          linarith [(abs_lt.mp hYe).2]
      change Φ i X Y = Ψ x' y at hEq
      rw [← hEq]
      exact (annulusDisk_section_iff hH hI.1 hNo (Ioo_subset_Icc_self hxA)
        (Ioo_subset_Icc_self hX) Y).mpr hin
    have him : (f^[g]) (c i) ∈ annulusInnerDisk Ψ x' := by
      have he : (f^[g]) '' D i x' = annulusInnerDisk Ψ x' :=
        (hNi.2.2.1 x' (Ioo_subset_Icc_self hx'A)).2
      rw [← he]
      exact mem_image_of_mem _ hci'.1
    apply hci.2.2 _ (jordan_inside_mono hE₀ hE₁ htr (subset_closure him))
    rw [← iterate_add_apply, Nat.add_comm, iterate_add_apply, hci.2.1]
  refine ⟨c, ?_⟩
  intro y hy hyx
  filter_upwards [hc, hyc y hy hyx, hgfix] with i hci hyi hgi
  exact ⟨hyi.1, hci.2.1, hgi, hyi.2⟩

/-- The normalized slopes in the diagonal family of annuli. -/
theorem normalizedSliceSlope_conditional : Specs.YeChenExp.CSlope.normalizedSliceSlope_type := by
  intro ι l f I chart p q a b x hData hx
  obtain ⟨U, V, σ, hσ, hN, hCo⟩ := common_annulus_geometry hData
  let Φ := fun i => annulusPhi f (chart i) (U i) (V i) (p i) (q i) a b
  obtain ⟨c, hc⟩ := common_annulus_center hData hx hσ Φ hN hCo
  have hN₀ (α γ) (hI : IsAnnulusInterval I α γ) :
      ∀ᶠ i in l.toFilter, AnnulusNestingOn (Φ i) id α γ σ :=
    (hN α γ hI 1 zero_lt_one).mono fun _ hi => by simpa using hi 0 (by simp)
  refine ⟨U, V, σ, c, hσ, hN₀, hc, ?_⟩
  intro hRay
  have hcx := hc x hx (by simp)
  have hfix := hcx.mono fun _ hi => hi.2.1
  refine ⟨?_, ?_⟩
  · intro s t d e hI
    exact (sliceCharts_avoid_fixedPoint hData hfix hI).mono fun _ hi j _ => hi j
  · have hx' : x + σ ∈ I := by simpa using hRay 1 zero_le_one
    have hs : 0 ≤ σ * ((x + σ) - x) := by rcases hσ with rfl | rfl <;> nlinarith
    have hnear : ∀ᶠ i in l.toFilter, c i ∈ annulusInnerDisk (Φ i) x ∧
        c i ∈ annulusInnerDisk (Φ i) (x+σ) := by
      filter_upwards [hcx, hc (x+σ) hx' hs] with i hi hj
      exact ⟨hi.1, hj.1⟩
    exact green_slopes_on_marked_annuli hData hx hσ hRay Φ hN₀ hCo hfix hnear

end YeChenExp

theorem _root_.«YeChenExp».«normalizedSliceSlope» : _root_.«Specs».«YeChenExp».«CSlope».«normalizedSliceSlope_type» :=
  @_root_.«YeChenExp».«normalizedSliceSlope_conditional»
