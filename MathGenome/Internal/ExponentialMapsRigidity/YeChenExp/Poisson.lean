import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Poisson
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Harmonic
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.DiskDirichlet
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.HarnackInequality
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

noncomputable section

open D12Complex Filter Metric Set InnerProductSpace
open scoped Topology Uniformity UniformConvergence

namespace YeChenExp

open Specs.YeChenExp.Poisson
open D12Complex.HarmonicFoundation (harmonicOn_iff_harmonicOnNhd)

theorem harmonic_poisson_representation : harmonic_poisson_representation_type :=
  D12Complex.DiskDirichlet.harmonic_poisson_representation

theorem harnack_disk : harnack_disk_type := HarnackInequality.harnack_disk

theorem harnack_compact : harnack_compact_type := HarnackInequality.harnack_compact

private theorem harmonic_restrict {U V : Set ℂ} {u : ℂ → ℝ}
    (hu : HarmonicOn U u) (hV : IsOpen V) (hVU : V ⊆ U) : HarmonicOn V u :=
  ⟨hV, hu.2.1.mono hVU, fun z hz => hu.2.2 z (hVU hz)⟩

private theorem harmonic_disk_oscillation {u : ℂ → ℝ} {a z : ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 ≤ M) (hu : HarmonicOn (ball a R) u)
    (hb : ∀ w ∈ ball a R, ‖u w‖ ≤ M) (hz : z ∈ ball a (R / 2)) :
    ‖u z - u a‖ ≤ (8 * M / R) * ‖z - a‖ := by
  let t := ‖z - a‖
  have ht : t < R / 2 := by simpa only [mem_ball_iff_norm] using hz
  have ht0 : 0 ≤ t := norm_nonneg _
  have hza : z ∈ ball a R := mem_ball_iff_norm.mpr (by linarith)
  have ha := mem_ball_self (x := a) hR
  have hnh := (harmonicOn_iff_harmonicOnNhd _ _ isOpen_ball).mp hu
  have hplus : HarmonicOn (ball a R) (fun w => M + u w) :=
    (harmonicOn_iff_harmonicOnNhd _ _ isOpen_ball).mpr ((harmonicOnNhd_const M).add hnh)
  have hminus : HarmonicOn (ball a R) (fun w => M - u w) :=
    (harmonicOn_iff_harmonicOnNhd _ _ isOpen_ball).mpr ((harmonicOnNhd_const M).sub hnh)
  have habs (w : ℂ) (hw : w ∈ ball a R) : -M ≤ u w ∧ u w ≤ M :=
    abs_le.mp (hb w hw)
  have hp := (harnack_disk _ a R hR hplus
    (fun w hw => by linarith [(habs w hw).1]) z hza).2
  have hm := (harnack_disk _ a R hR hminus
    (fun w hw => by linarith [(habs w hw).2]) z hza).2
  change M + u z ≤ (R + t) / (R - t) * (M + u a) at hp
  change M - u z ≤ (R + t) / (R - t) * (M - u a) at hm
  have hden : 0 < R - t := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden] at hp hm
  have hscale : 4 * M * t ≤ ((8 * M / R) * t) * (R - t) := by
    have hhalf : 4 * M ≤ (8 * M / R) * (R - t) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hR]
      nlinarith [mul_nonneg hM (show 0 ≤ R - 2 * t by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hhalf ht0]
  rw [Real.norm_eq_abs, abs_le]
  change -(8 * M / R * t) ≤ u z - u a ∧ u z - u a ≤ 8 * M / R * t
  constructor
  · apply (mul_le_mul_iff_left₀ hden).mp
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr (habs a ha).1)]
  · apply (mul_le_mul_iff_left₀ hden).mp
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr (habs a ha).2)]

theorem harmonic_gradient_bound : harmonic_gradient_bound_type := by
  intro u a R M hR hM hu hb z hz
  let r := R - ‖z - a‖
  have hr : 0 < r := sub_pos.mpr (mem_ball_iff_norm.mp hz)
  have hsub : ball z r ⊆ ball a R := by
    intro w hw
    rw [mem_ball_iff_norm] at hw ⊢
    calc
      ‖w - a‖ = ‖(w - z) + (z - a)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖w - z‖ + ‖z - a‖ := norm_add_le _ _
      _ < R := by dsimp [r] at hw; linarith
  apply norm_fderiv_le_of_lip' ℝ (show 0 ≤ 8 * M / r by positivity)
  filter_upwards [ball_mem_nhds z (half_pos hr)] with w hw
  exact harmonic_disk_oscillation hr hM (harmonic_restrict hu isOpen_ball hsub)
    (fun x hx => hb x (hsub hx)) hw


private theorem eventual_harnack_comparison {ι : Type*} {l : Filter ι}
    {U : Set ℂ} {Uᵢ : ι → Set ℂ} {u : ι → ℂ → ℝ}
    (hU : IsDomain U)
    (hexh : ∀ K : Set ℂ, IsCompact K → K ⊆ U → ∀ᶠ i in l, K ⊆ Uᵢ i)
    (hu : ∀ i, HarmonicOn (Uᵢ i) (u i) ∧ ∀ z ∈ Uᵢ i, 0 ≤ u i z)
    {a x : ℂ} (ha : a ∈ U) (hx : x ∈ U) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in l, u i x ≤ C * u i a ∧ u i a ≤ C * u i x := by
  let P (a x : ℂ) := ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in l,
    u i x ≤ C * u i a ∧ u i a ≤ C * u i x
  change P a x
  apply hU.2.2.induction₂' P ?_ ?_ ha hx
  · intro y hy
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hU.2.1 y hy
    let r := R / 2
    have hr : 0 < r := half_pos hR
    have hcsub : closedBall y r ⊆ U := (closedBall_subset_ball (half_lt_self hR)).trans hsub
    have hcover := hexh _ (isCompact_closedBall y r) hcsub
    obtain ⟨δ, hδ, _, hcomp⟩ := HarnackInequality.local_harnack_comparison
      (Ω := ball y r) isOpen_ball (mem_ball_self hr)
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [ball_mem_nhds y hδ] with z hz
    have hyz : ∀ᶠ i in l, u i z ≤ 3 * u i y ∧ u i y ≤ 3 * u i z := by
      filter_upwards [hcover] with i hi
      have hball := ball_subset_closedBall.trans hi
      exact hcomp z hz (u i) (harmonic_restrict (hu i).1 isOpen_ball hball)
        (fun w hw => (hu i).2 w (hball hw))
    exact ⟨⟨3, by norm_num, hyz⟩, ⟨3, by norm_num, hyz.mono fun _ h => h.symm⟩⟩
  · intro x y z _ _ _ hxy hyz
    obtain ⟨C, hC, hCev⟩ := hxy
    obtain ⟨D, hD, hDev⟩ := hyz
    refine ⟨C * D, one_le_mul_of_one_le_of_one_le hC hD, ?_⟩
    filter_upwards [hCev, hDev] with i hi hj
    constructor
    · calc
        u i z ≤ D * u i y := hj.1
        _ ≤ D * (C * u i x) := mul_le_mul_of_nonneg_left hi.1 (by linarith)
        _ = C * D * u i x := by ring
    · calc
        u i x ≤ C * u i y := hi.2
        _ ≤ C * (D * u i z) := mul_le_mul_of_nonneg_left hj.2 (by linarith)
        _ = C * D * u i z := by ring

theorem harmonic_ultrafilter_compactness : harmonic_ultrafilter_compactness_type := by
  classical
  intro ι l U Uᵢ u a M hU ha hexh hu hM
  have hbound : ∀ x ∈ U, ∃ B : ℝ, ∀ᶠ i in (l : Filter ι), u i x ∈ Icc 0 B := by
    intro x hx
    obtain ⟨C, hC, hcomp⟩ := eventual_harnack_comparison hU hexh hu ha hx
    refine ⟨C * M, ?_⟩
    have hcover := hexh {x} isCompact_singleton (singleton_subset_iff.mpr hx)
    filter_upwards [hcover, hcomp, hM] with i hi hc hm
    exact ⟨(hu i).2 x (hi (mem_singleton x)), hc.1.trans
      (mul_le_mul_of_nonneg_left hm (by linarith))⟩
  have hpoint : ∀ x : ℂ, ∃ b : ℝ,
      x ∈ U → 0 ≤ b ∧ Tendsto (fun i => u i x) (l : Filter ι) (𝓝 b) := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨B, hB⟩ := hbound x hx
      obtain ⟨b, hb, hlim⟩ := isCompact_Icc.ultrafilter_le_nhds'
        (l.map (fun i => u i x)) hB
      exact ⟨b, fun _ => ⟨hb.1, hlim⟩⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose v hv using hpoint
  have hballs (x : ℂ) (hx : x ∈ U) :
      ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ U ∧
        ∀ᶠ i in (l : Filter ι), closedBall x r ⊆ Uᵢ i := by
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hU.2.1 x hx
    have hs : closedBall x (R / 2) ⊆ U :=
      (closedBall_subset_ball (half_lt_self hR)).trans hsub
    exact ⟨R / 2, half_pos hR, hs, hexh _ (isCompact_closedBall x _) hs⟩
  have hlocal : TendstoLocallyUniformlyOn u v (l : Filter ι) U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    obtain ⟨R, hR, hsub, hcover⟩ := hballs x hx
    obtain ⟨B, hB⟩ := hbound x hx
    let A := max B 0 + 1
    have hA : 0 < A := by dsimp [A]; positivity
    let C := 8 * (3 * A) / (R / 2)
    have hC : 0 < C := by dsimp [C]; positivity
    have hosc : ∀ᶠ i in (l : Filter ι), ∀ y ∈ ball x (R / 2 / 2),
        dist (u i y) (u i x) ≤ C * dist y x := by
      filter_upwards [hcover, hB] with i hi hb y hy
      have hs := ball_subset_closedBall.trans hi
      have hh := harmonic_restrict (hu i).1 isOpen_ball hs
      have hhalf : ball x (R / 2) ⊆ ball x R := ball_subset_ball (half_le_self hR.le)
      have hbhalf (w : ℂ) (hw : w ∈ ball x (R / 2)) : ‖u i w‖ ≤ 3 * A := by
        have ht : ‖w - x‖ < R / 2 := mem_ball_iff_norm.mp hw
        have hden : 0 < R - ‖w - x‖ := by linarith
        have hratio : (R + ‖w - x‖) / (R - ‖w - x‖) ≤ 3 :=
          (div_le_iff₀ hden).mpr (by linarith)
        have hux : u i x ≤ A := by dsimp [A]; linarith [hb.2, le_max_left B 0]
        rw [Real.norm_of_nonneg ((hu i).2 w (hs (hhalf hw)))]
        exact ((harnack_disk _ x R hR hh (fun z hz => (hu i).2 z (hs hz)) w
          (hhalf hw)).2.trans (mul_le_mul_of_nonneg_right hratio hb.1)).trans
            (mul_le_mul_of_nonneg_left hux (by norm_num))
      simpa only [dist_eq_norm] using harmonic_disk_oscillation (half_pos hR)
        (show 0 ≤ 3 * A by positivity) (harmonic_restrict hh isOpen_ball hhalf) hbhalf hy
    let δ := min (R / 2 / 2) (ε / (3 * C))
    have hδ : 0 < δ := lt_min (half_pos (half_pos hR)) (by positivity)
    have hδR : δ ≤ R / 2 / 2 := min_le_left _ _
    have hδC : δ ≤ ε / (3 * C) := min_le_right _ _
    refine ⟨ball x δ, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ), ?_⟩
    have hcen := (Metric.tendsto_nhds.mp (hv x hx).2) (ε / 3) (by positivity)
    filter_upwards [hosc, hcen] with i hi hxi y hy
    have hyR := ball_subset_ball hδR hy
    have hyU := hsub (ball_subset_closedBall (ball_subset_ball (by linarith) hyR))
    have hvosc : dist (v y) (v x) ≤ C * dist y x :=
      le_of_tendsto ((hv y hyU).2.dist (hv x hx).2) (hosc.mono fun _ h => h y hyR)
    have hsmall : C * dist y x < ε / 3 := by
      have hdist := (mem_ball.mp hy).trans_le hδC
      have hmul := (lt_div_iff₀ (show 0 < 3 * C by positivity)).mp hdist
      nlinarith
    calc
      dist (v y) (u i y) ≤ dist (v y) (v x) +
          (dist (u i x) (v x) + dist (u i y) (u i x)) := by
        simpa only [dist_comm (v x) (u i x), dist_comm (u i y) (u i x)] using
          (dist_triangle (v y) (v x) (u i y)).trans
            (add_le_add_right (dist_triangle (v x) (u i x) (u i y)) _)
      _ < ε := by linarith [hvosc, hi y hyR]
  obtain ⟨hvh, hd⟩ := harmonic_derivative_convergence (l : Filter ι) U u v hU.2.1
    (fun x hx => by
      obtain ⟨r, hr, _, he⟩ := hballs x hx
      exact ⟨r, hr, he.mono fun i hi =>
        harmonic_restrict (hu i).1 isOpen_ball (ball_subset_closedBall.trans hi)⟩) hlocal
  exact ⟨v, hvh, fun x hx => (hv x hx).1, hlocal, hd⟩


theorem harmonic_subsequence_compactness : harmonic_subsequence_compactness_type := by
  intro U Uₙ u a M hU ha hexh hu hM
  obtain ⟨l, hl⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  obtain ⟨v, hv, hvn, hconv, _⟩ := harmonic_ultrafilter_compactness l U Uₙ u a M hU ha
    (fun K hK hKU => (hexh K hK hKU).filter_mono hl) hu (hM.filter_mono hl)
  -- The countable compact exhaustion gives a first-countable topology on
  -- total representatives, using only values on the limiting domain.
  let : LocallyCompactSpace U := hU.2.1.locallyCompactSpace
  let E := CompactExhaustion.choice U
  let K (n : ℕ) : Set ℂ := Subtype.val '' E n
  let S : Set (Set ℂ) := range K
  have hKsub (n : ℕ) : K n ⊆ U := by
    rintro z ⟨w, _, rfl⟩
    exact w.property
  have hKcomp (n : ℕ) : IsCompact (K n) := (E.isCompact n).image continuous_subtype_val
  have hKmono : Monotone K := fun _ _ h => image_mono (E.subset h)
  have hcofinal (L : Set ℂ) (hLU : L ⊆ U) (hL : IsCompact L) : ∃ n, L ⊆ K n := by
    have hp : IsCompact ((Subtype.val : U → ℂ) ⁻¹' L) :=
      Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hL
        (by simpa using hLU)
    obtain ⟨n, hn⟩ := E.exists_superset_of_isCompact hp
    exact ⟨n, fun x hx => ⟨⟨x, hLU hx⟩, hn hx, rfl⟩⟩
  let : IsCountablyGenerated (𝓤 (ℂ →ᵤ[S] ℝ)) :=
    UniformOnFun.isCountablyGenerated_uniformity S (fun n => mem_range_self n) hKmono
      (by rintro L ⟨n, rfl⟩; exact ⟨n, Subset.rfl⟩)
  let f : ℕ → (ℂ →ᵤ[S] ℝ) := fun n => UniformOnFun.ofFun S (u n)
  let g : ℂ →ᵤ[S] ℝ := UniformOnFun.ofFun S v
  have hfg : Tendsto f (l : Filter ℕ) (𝓝 g) := by
    apply UniformOnFun.tendsto_iff_tendstoUniformlyOn.mpr
    rintro _ ⟨n, rfl⟩
    exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hU.2.1).mp hconv
      (K n) (hKsub n) (hKcomp n)
  obtain ⟨φ, hφ, hφlim⟩ := (hfg.mapClusterPt.mono hl).tendsto_subseq
  have hφconv : TendstoLocallyUniformlyOn (fun n => u (φ n)) v atTop U := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hU.2.1).mpr
    intro L hLU hL
    obtain ⟨n, hn⟩ := hcofinal L hLU hL
    exact ((UniformOnFun.tendsto_iff_tendstoUniformlyOn.mp hφlim)
      (K n) (mem_range_self n)).mono hn
  have hlocal (x : ℂ) (hx : x ∈ U) :
      ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, HarmonicOn (ball x r) (u (φ n)) := by
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hU.2.1 x hx
    let r := R / 2
    have hs : closedBall x r ⊆ U := (closedBall_subset_ball (half_lt_self hR)).trans hsub
    refine ⟨r, half_pos hR, ?_⟩
    have he := hφ.tendsto_atTop.eventually (hexh _ (isCompact_closedBall x r) hs)
    exact he.mono fun n hn => harmonic_restrict (hu (φ n)).1 isOpen_ball
      (ball_subset_closedBall.trans hn)
  exact ⟨φ, v, hφ, hv, hvn, hφconv,
    (harmonic_derivative_convergence atTop U _ v hU.2.1 hlocal hφconv).2⟩

end YeChenExp
