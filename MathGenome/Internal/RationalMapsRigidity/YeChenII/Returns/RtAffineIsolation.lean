import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtAffineIsolation
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.BaseJoint
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.UniRadius
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.FiniteSphericalLimits

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.BaseJoint
open Filter Set Function
open scoped Topology

noncomputable section

namespace YeChenII

open RtAffineIsolationSpec
open RtTwoSpec
open LimitSpec (FreeUltrafilter freeFilter jointFilter chartInverse)
open IsolationSpec (SeparatedCriticalFamily JointIsolatedReturn ChartIdentityLimit ChartReturnOn IsolatedUpTo physicalPrefix chartPrefix chartPrefixDomain)
open private finite_iterate_holomorphic radius_eq_sSup from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.UniRadius
open private injOn_of_derivative_close from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence

private theorem affine_mem_disk {p s z : ℂ} {r : ℝ} (hs : s ≠ 0) :
    p + s * z ∈ disk p (‖s‖ * r) ↔ z ∈ disk 0 r := by
  change dist (p + s * z) p < _ ↔ dist z 0 < _
  rw [dist_zero_right, dist_eq_norm, add_sub_cancel_left, norm_mul]
  exact mul_lt_mul_iff_right₀ (norm_pos_iff.mpr hs)

private theorem affine_inverse_point {p s x : ℂ} (hs : s ≠ 0) :
    p + s * ((x - p) / s) = x := by
  field_simp
  ring

private theorem finite_in_affine_range {p s : ℂ} (hs : s ≠ 0) :
    returnChart p s '' univ = finiteChart.source := by
  ext y
  rcases D12Complex.sphere_eq_infty_or_finite y with rfl | ⟨x, rfl⟩
  · constructor
    · rintro ⟨z, -, hz⟩
      exact (OnePoint.coe_ne_infty _ hz).elim
    · exact fun h => (h rfl).elim
  · exact iff_of_true ⟨(x-p)/s, mem_univ _, congrArg sphereFinite (affine_inverse_point hs)⟩
      (OnePoint.coe_ne_infty _)

private theorem returnChart_injective {p s : ℂ} (hs : s ≠ 0) :
    Injective (returnChart p s) := by
  intro x y h
  exact mul_left_cancel₀ hs (add_left_cancel (D12Complex.sphereFinite_injective h))

private theorem affine_return_eq {f : S → S} {h : ℕ} {p s z : ℂ}
    (hz : z ∈ normalizedReturnDomain f h p s) :
    physicalPrefix f (returnChart p s) h z =
      returnChart p s (normalizedReturn f h p s z) := by
  rcases D12Complex.sphere_eq_infty_or_finite ((f^[h]) (returnChart p s z)) with hb | ⟨x, hb⟩
  · exact (hz.2 hb).elim
  · change (f^[h]) (returnChart p s z) = sphereFinite
      (p + s * ((finiteChart ((f^[h]) (returnChart p s z)) - p) / s))
    rw [hb]
    change sphereFinite x = sphereFinite (p + s * ((x - p) / s))
    rw [affine_inverse_point hz.1]

private theorem normalized_holomorphic {d : ℕ} (f : Rat d) (h : ℕ) {p s : ℂ} {r : ℝ}
    (hs : s ≠ 0) (hdom : disk 0 r ⊆ normalizedReturnDomain f.val h p s) :
    HolomorphicOn (disk 0 r) (normalizedReturn f.val h p s) := by
  have hf : MapsTo (ratIterate f h ∘ sphereFinite) (disk p (‖s‖ * r)) finiteChart.source := by
    intro x hx
    let z := (x - p) / s
    have he : p + s * z = x := affine_inverse_point hs
    have hz : z ∈ disk 0 r := (affine_mem_disk hs).mp (he ▸ hx)
    have hm := (hdom hz).2
    change ratIterate f h (sphereFinite (p + s * z)) ∈ finiteChart.source at hm
    rwa [he] at hm
  have hF := finite_iterate_holomorphic f h Metric.isOpen_ball hf
  refine ⟨Metric.isOpen_ball, fun z hz => ?_⟩
  have hA : DifferentiableAt ℂ (fun u : ℂ => p + s * u) z := by fun_prop
  have hD := (hF.2 _ ((affine_mem_disk hs).mpr hz)).comp z hA
  exact (hD.sub_const p).div_const s

private theorem radius_diverges {ι : Type} {l : Filter ι} {f : ι → AffineReturnMap}
    {h : ι → ℕ} {w s : ι → ℂ} (hh : ∀ᶠ i in l, 1 ≤ h i)
    (hc : AffineIdentityLimit l (fun i => (f i).map.val) h w s univ) :
    Tendsto (fun i => radiusInChart (f i) (h i) (w i) (s i)) l atTop := by
  apply tendsto_atTop.2
  intro b
  let r := max 1 b
  have hr : 0 < r := zero_lt_one.trans_le (le_max_left _ _)
  let K := Metric.closedBall (0 : ℂ) r
  let V := disk 0 (r + 1)
  let G := fun i => normalizedReturn (f i).map.val (h i) (w i) (s i)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKV : K ⊆ V := Metric.closedBall_subset_ball (lt_add_one r)
  have hV : IsOpen V := Metric.isOpen_ball
  have hloc : _root_.TendstoLocallyUniformlyOn G id l V := by
    apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).2
    intro L hLV hL
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      (hc.2 L hL (subset_univ L) ε hε).mono fun i hi z hz => by
        simpa only [dist_comm (id z)] using hi z hz
  have hdom := hc.1 (Metric.closedBall 0 (r + 1)) (isCompact_closedBall _ _) (subset_univ _)
  have hdata : ∀ᶠ i in l, s i ≠ 0 ∧
      V ⊆ normalizedReturnDomain (f i).map.val (h i) (w i) (s i) ∧
      HolomorphicOn V (G i) := by
    filter_upwards [hdom] with i hi
    have hsub := Metric.ball_subset_closedBall.trans hi
    have hs := (hsub (Metric.mem_ball_self (show 0 < r + 1 by linarith))).1
    exact ⟨hs, hsub, normalized_holomorphic (f i).map (h i) hs hsub⟩
  have hdiff : ∀ᶠ i in l, DifferentiableOn ℂ (G i) V :=
    hdata.mono fun i hi z hz => (hi.2.2.2 z hz).differentiableWithinAt
  have hder := (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).mp
    (hloc.deriv hdiff hV) K hKV hK
  filter_upwards [hh, hdata, (Metric.tendstoUniformlyOn_iff.mp hder) (1/2) (by norm_num)]
    with i hhi hdi hclose
  obtain ⟨hsi, hdomi, hGi⟩ := hdi
  have hsub : disk 0 r ⊆ V := Metric.ball_subset_closedBall.trans hKV
  have hinj : InjOn (G i) (disk 0 r) := by
    apply injOn_of_derivative_close (convex_ball _ _) (one_ne_zero : (1 : ℂ) ≠ 0)
    · exact fun z hz => hGi.2 z (hsub hz)
    · intro z hz
      have hz' := hclose z (Metric.ball_subset_closedBall hz)
      rw [dist_comm] at hz'
      simpa only [Function.comp_apply, dist_eq_norm, deriv_id, norm_one] using hz'.le
  let F := ratIterate (f i).map (h i) ∘ sphereFinite
  let ρ := ‖s i‖ * r
  have hfin : MapsTo F (disk (w i) ρ) finiteChart.source := by
    intro x hx
    let z := (x - w i) / s i
    have he : w i + s i * z = x := affine_inverse_point hsi
    have hz : z ∈ disk 0 r := (affine_mem_disk hsi).mp (he ▸ hx)
    have hm := (hdomi (hsub hz)).2
    change F (w i + s i * z) ∈ finiteChart.source at hm
    rwa [he] at hm
  have hadm : ρ ∈ iterateUnivalenceRadii (f i).map (h i) (w i) := by
    refine ⟨mul_pos (norm_pos_iff.mpr hsi) hr, hfin,
      finite_iterate_holomorphic (f i).map (h i) Metric.isOpen_ball hfin, ?_⟩
    intro x hx y hy heq
    let z := (x - w i) / s i
    let v := (y - w i) / s i
    have hz : w i + s i * z = x := affine_inverse_point hsi
    have hv : w i + s i * v = y := affine_inverse_point hsi
    have he : G i z = G i v := by
      change (finiteChart (F (w i + s i * z)) - w i) / s i =
        (finiteChart (F (w i + s i * v)) - w i) / s i
      rw [hz, hv]
      exact congrArg (fun a : ℂ => (a - w i) / s i) heq
    have hzv := hinj ((affine_mem_disk hsi).mp (hz ▸ hx))
      ((affine_mem_disk hsi).mp (hv ▸ hy)) he
    rw [← hz, ← hv, hzv]
  have hle := le_csSup (iterateUnivalenceRadii_bddAbove (f i).map _ (f i).degree_ge_two
    hhi (w i)) hadm
  change b ≤ radiusInChart (f i) (h i) (w i) (s i)
  rw [radiusInChart, dite_eq_left hhi]
  have hρ : RtRadiusDefSpec.iterateUnivalenceRadius (f i).map (h i) (f i).degree_ge_two
      (f i).infinity_critical hhi (w i) = sSup (iterateUnivalenceRadii (f i).map (h i) (w i)) :=
    radius_eq_sSup (f i).map (h i) (f i).degree_ge_two (f i).infinity_critical hhi (w i)
  rw [hρ, le_div_iff₀ (norm_pos_iff.mpr hsi)]
  have hb : b * ‖s i‖ ≤ ρ := by
    rw [mul_comm b]
    exact mul_le_mul_of_nonneg_left (le_max_right 1 b) (norm_nonneg (s i))
  exact hb.trans hle

private theorem affine_separated (f : ℕ → AffineReturnMap) {D : ℕ} {C : ℝ}
    (hb : ∀ l, (f l).degree ≤ D ∧ ‖(f l).finiteCriticalPoint‖ ≤ C) :
    SeparatedCriticalFamily (fun l => (f l).degree) (fun l => (f l).map) := by
  refine ⟨⟨D, fun l => ⟨(f l).degree_ge_two, (hb l).1⟩⟩, ?_⟩
  let η := Real.arcsin (1 / Real.sqrt (1 + C ^ 2))
  refine ⟨η, Real.arcsin_pos.mpr (by positivity), fun l => ?_⟩
  refine ⟨sphereFinite (f l).finiteCriticalPoint, (f l).finite_critical,
    sphereInfty, (f l).infinity_critical, ?_⟩
  change η ≤ Real.arcsin (D12Complex.Chordal.chordal
    (sphereFinite (f l).finiteCriticalPoint) sphereInfty)
  rw [(D12Complex.Chordal.chordal_infty.2 _).1]
  apply Real.arcsin_le_arcsin
  apply one_div_le_one_div_of_le (by positivity)
  apply Real.sqrt_le_sqrt
  nlinarith [(hb l).2, norm_nonneg (f l).finiteCriticalPoint,
    mul_nonneg (sub_nonneg.mpr (hb l).2)
      (add_nonneg (norm_nonneg (f l).finiteCriticalPoint)
        ((norm_nonneg (f l).finiteCriticalPoint).trans (hb l).2))]

private theorem affineIdentity_of_chartIdentity {ι : Type} {l : Filter ι}
    {f : ι → S → S} {h : ι → ℕ} {w s : ι → ℂ}
    (hs : ∀ᶠ i in l, s i ≠ 0)
    (hc : ChartIdentityLimit l f h (fun i => returnChart (w i) (s i))
      (fun _ => univ) univ) :
    AffineIdentityLimit l f h w s univ := by
  have hdom (i : ι) (hsi : s i ≠ 0) :
      IsolationSpec.chartPrefixDomain (f i) (returnChart (w i) (s i)) univ (h i) =
        normalizedReturnDomain (f i) (h i) (w i) (s i) := by
    ext z
    change (z ∈ univ ∧ (f i)^[h i] (returnChart (w i) (s i) z) ∈
      returnChart (w i) (s i) '' univ) ↔
      (s i ≠ 0 ∧ (f i)^[h i] (returnChart (w i) (s i) z) ∈ finiteChart.source)
    rw [finite_in_affine_range hsi]
    simp [hsi]
  refine ⟨fun K hK hKU => ?_, fun K hK hKU ε hε => ?_⟩
  · filter_upwards [hs, hc.1 K hK hKU] with i hsi hi
    simpa only [hdom i hsi] using hi
  · filter_upwards [hs, hc.1 K hK hKU, hc.2 K hK hKU ε hε] with i hsi hi herr
    intro z hz
    have hzd := hi hz
    rw [hdom i hsi] at hzd
    have he : chartPrefix (f i) (returnChart (w i) (s i)) univ (h i) z =
        normalizedReturn (f i) (h i) (w i) (s i) z := by
      change chartInverse univ (returnChart (w i) (s i))
        (physicalPrefix (f i) (returnChart (w i) (s i)) (h i) z) = _
      rw [affine_return_eq hzd]
      exact (returnChart_injective hsi).injOn.leftInvOn_invFunOn (mem_univ _)
    rw [← he]
    exact herr z hz

/-- Affine isolation for a successive limit, conditional on the affine form
of the joint isolation lemma. -/
theorem rtAffineIsolation_conditional (base : BaseJointSpec.baseJointAffine_type) :
    rtAffineIsolation_type := by
  intro f outer inner h w s hsetup hlocal
  obtain ⟨⟨D, C, hbound⟩, hinner⟩ := hsetup
  obtain ⟨R, hR, r₀, hr₀, hconv, hiso⟩ := hlocal
  let l := successiveReturnFilter outer inner
  let H := fun i : ℕ × ℕ => h i.1 i.2
  let P := fun i : ℕ × ℕ => returnChart (w i) (s i)
  let M := fun i : ℕ × ℕ => normalizedReturn (f i.1).map.val (H i) (w i) (s i)
  let r := R / 2
  let δ := min r₀ r
  have hr : 0 < r := half_pos hR
  have hrR : r < R := half_lt_self hR
  have hδ : 0 < δ := lt_min hr₀ hr
  have hsub : disk 0 r ⊆ disk 0 R := Metric.ball_subset_ball hrR.le
  have hball := hconv.1 (Metric.closedBall 0 r) (isCompact_closedBall _ _)
    (Metric.closedBall_subset_ball hrR)
  have hnear : ∀ᶠ i in l, s i ≠ 0 ∧ PlaneSphereUnivalentOn (disk 0 R) (P i) ∧
      HolomorphicOn (disk 0 r) (M i) ∧
      ChartReturnOn (f i.1).map.val (H i) (P i) (M i) (disk 0 R) (disk 0 r) ∧
      IsolatedUpTo (f i.1).map.val (H i) (P i '' disk 0 δ) := by
    filter_upwards [hball, hconv.2 _ (isCompact_closedBall (0 : ℂ) r)
      (Metric.closedBall_subset_ball hrR) r hr, hiso] with i hb hclose hi
    have hdom := Metric.ball_subset_closedBall.trans hb
    have hs := (hdom (Metric.mem_ball_self hr)).1
    refine ⟨hs, ⟨?_, (returnChart_injective hs).injOn⟩,
      normalized_holomorphic (f i.1).map (H i) hs hdom,
      ⟨hsub, ?_, fun z hz => affine_return_eq (hdom hz)⟩, hi.1, ?_⟩
    · apply D12Complex.FiniteSphericalLimits.finite_holomorphic_lift
      refine ⟨Metric.isOpen_ball, fun z _ => ?_⟩
      change DifferentiableAt ℂ (fun u : ℂ => w i + s i * u) z
      fun_prop
    · intro z hz
      change dist (M i z) 0 < R
      have he := hclose z (Metric.ball_subset_closedBall hz)
      change dist (M i z) z < r at he
      change dist z 0 < r at hz
      have ht := dist_triangle (M i z) z 0
      have hr₂ : r + r = R := by dsimp [r]; ring
      linarith
    · intro a b hab hb'
      have hincl : P i '' disk 0 δ ⊆ P i '' disk 0 r₀ :=
        image_mono (Metric.ball_subset_ball (min_le_left _ _))
      exact (hi.2 a b hab hb').mono (image_mono hincl) (image_mono hincl)
  let C₀ : ℕ → D12Complex.Mobius.Coefficients := fun _ => 1
  have hC : ∀ j, D12Complex.Mobius.Regular (C₀ j) ∧
      D12Complex.Mobius.mobiusMap (C₀ j) DiskSpec.sphereInfty ∈
        DegreeDefsSpec.criticalSet univ (f j).map.val := by
    intro j
    refine ⟨by simp [C₀, D12Complex.Mobius.Regular], ?_⟩
    simpa [C₀, D12Complex.Mobius.mobiusMap_one] using (f j).infinity_critical
  have hP (i : ℕ × ℕ) : mobiusSimilarityChart (C₀ i.1) (w i) (s i) = P i := by
    funext z
    simp [DiskSpec.mobiusSimilarityChart, C₀, D12Complex.Mobius.mobiusMap_one, P,
      RtTwoSpec.returnChart]
  have hJ : JointIsolatedReturn (fun j => (f j).degree) (fun j => (f j).map)
      outer inner H P M R r δ :=
    ⟨affine_separated f hbound, hδ, min_le_right _ _, hrR, hinner,
      hnear.mono fun _ hi => hi.2,
      fun K hK hKr => hconv.1 K hK (hKr.trans hsub) |>.mono
        (fun _ _ => hKr), fun K hK hKr => hconv.2 K hK (hKr.trans hsub)⟩
  have hchart := base (fun j => (f j).degree) (fun j => (f j).map) outer inner
    H C₀ w s M R r δ hC
  have hPeq : (fun i : ℕ × ℕ => mobiusSimilarityChart (C₀ i.1) (w i) (s i)) = P := funext hP
  dsimp only at hchart
  rw [hPeq] at hchart
  have hc := affineIdentity_of_chartIdentity (hnear.mono fun _ hi => hi.1) (hchart hJ)
  exact ⟨hc, radius_diverges (hiso.mono fun _ hi => hi.1) hc⟩

private theorem repeat_eventually {u : FreeUltrafilter} {P : ℕ → Prop} :
    (∀ᶠ i in successiveReturnFilter u u, P i.2) ↔ ∀ᶠ n in freeFilter u, P n := by
  let _ : (freeFilter u).NeBot := u.val.neBot
  change (∀ᶠ i in (freeFilter u).curry (freeFilter u), P i.2) ↔ _
  rw [eventually_curry_iff]
  change (∀ᶠ _ in freeFilter u, ∀ᶠ n in freeFilter u, P n) ↔ _
  exact eventually_const

private theorem fixed_affine_ultrafilter (base : BaseJointSpec.baseJointAffine_type)
    (f : AffineReturnMap) (u : FreeUltrafilter) (h : ℕ → ℕ) (w s : ℕ → ℂ)
    (hh : Tendsto h (freeFilter u) atTop)
    (hl : LocalAffineIsolation (freeFilter u) (fun _ => f.map.val) h w s) :
    AffineIsolationConclusion (freeFilter u) (fun _ => f) h w s := by
  have hsetup : SuccessiveReturnSetup (fun _ => f) u u (fun _ => h) :=
    ⟨⟨f.degree, ‖f.finiteCriticalPoint‖, fun _ => ⟨le_rfl, le_rfl⟩⟩,
      Eventually.of_forall fun _ => hh⟩
  obtain ⟨R, hR, r, hr, hlocal, hiso⟩ := hl
  have hj : LocalAffineIsolation (successiveReturnFilter u u) (fun _ => f.map.val)
      (fun i => h i.2) (fun i => w i.2) (fun i => s i.2) :=
    ⟨R, hR, r, hr, ⟨fun K hK hKU => repeat_eventually.mpr (hlocal.1 K hK hKU),
      fun K hK hKU ε hε => repeat_eventually.mpr (hlocal.2 K hK hKU ε hε)⟩,
      repeat_eventually.mpr hiso⟩
  obtain ⟨hc, hρ⟩ := rtAffineIsolation_conditional base (fun _ => f) u u
    (fun _ => h) (fun i => w i.2) (fun i => s i.2) hsetup hj
  exact ⟨⟨fun K hK hKU => repeat_eventually.mp (hc.1 K hK hKU),
      fun K hK hKU ε hε => repeat_eventually.mp (hc.2 K hK hKU ε hε)⟩,
    tendsto_atTop.2 fun b => repeat_eventually.mp (tendsto_atTop.1 hρ b)⟩

/-- In the fixed-map case the same family is repeated at every outer index.
For the ordinary limit every free ultrafilter is tested. -/
theorem rtAffineIsolationFixed_conditional (base : BaseJointSpec.baseJointAffine_type) :
    rtAffineIsolationFixed_type := by
  intro f u h w s hh hl
  cases u with
  | some u => exact fixed_affine_ultrafilter base f u h w s hh hl
  | none =>
    obtain ⟨R, hR, r, hr, hl, hi⟩ := hl
    have htest (v : Ultrafilter ℕ) (hv : v.toFilter ≤ atTop) :=
      fixed_affine_ultrafilter base f ⟨v, hv⟩ h w s (hh.mono_left hv)
        ⟨R, hR, r, hr, ⟨fun K hK hKU => hv (hl.1 K hK hKU),
          fun K hK hKU ε hε => hv (hl.2 K hK hKU ε hε)⟩, hv hi⟩
    refine ⟨⟨fun K hK hKU => ?_, fun K hK hKU ε hε => ?_⟩, tendsto_atTop.2 fun b => ?_⟩
    · exact Filter.mem_iff_ultrafilter.mpr fun v hv => (htest v hv).1.1 K hK hKU
    · exact Filter.mem_iff_ultrafilter.mpr fun v hv => (htest v hv).1.2 K hK hKU ε hε
    · exact Filter.mem_iff_ultrafilter.mpr fun v hv => tendsto_atTop.1 (htest v hv).2 b

private theorem shifted_chart {w s t z : ℂ} :
    returnChart (w + s * t) s (z - t) = returnChart w s z := by
  unfold RtTwoSpec.returnChart
  congr 1
  ring

private theorem shifted_return_dist {f : S → S} {h : ℕ} {w s t z : ℂ} (hs : s ≠ 0) :
    dist (normalizedReturn f h w s z) (id z) =
      dist (normalizedReturn f h (w + s * t) s (z - t)) (id (z - t)) := by
  simp only [dist_eq_norm, id_eq, RtTwoSpec.normalizedReturn, shifted_chart]
  congr 1
  field_simp
  ring

/-- A bounded translation of the charts preserves the plane limit and hence
the divergence of the univalence radius in the same units. -/
theorem rtAffineIsolationRecenter_conditional : rtAffineIsolationRecenter_type := by
  intro ι l f h w s t ht hc
  obtain ⟨C, hC⟩ := ht
  obtain ⟨hlim, hρ⟩ := hc
  have hbound (K : Set ℂ) (hK : IsCompact K) :
      ∃ L : Set ℂ, IsCompact L ∧ ∀ᶠ i in l, ∀ z ∈ K, z - t i ∈ L := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    refine ⟨Metric.closedBall 0 (R + C), isCompact_closedBall _ _, ?_⟩
    filter_upwards [hC] with i hi z hz
    have hz' := Metric.mem_closedBall.mp (hR hz)
    rw [dist_zero_right] at hz'
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_sub_le _ _).trans (add_le_add hz' hi)
  have hplane : AffineIdentityLimit l (fun i => (f i).map.val) h w s univ := by
    refine ⟨fun K hK _ => ?_, fun K hK _ ε hε => ?_⟩
    · obtain ⟨L, hL, hKL⟩ := hbound K hK
      filter_upwards [hKL, hlim.1 L hL (subset_univ _)] with i hi hdom z hz
      have hm := hdom (hi z hz)
      simpa only [RtTwoSpec.normalizedReturnDomain, mem_ofPred_eq, shifted_chart] using hm
    · obtain ⟨L, hL, hKL⟩ := hbound K hK
      filter_upwards [hKL, hlim.1 L hL (subset_univ _),
        hlim.2 L hL (subset_univ _) ε hε] with i hi hdom hval z hz
      rw [shifted_return_dist (hdom (hi z hz)).1]
      exact hval _ (hi z hz)
  refine ⟨hplane, radius_diverges ?_ hplane⟩
  filter_upwards [tendsto_atTop.1 hρ 1] with i hi
  by_contra hn
  simp only [radiusInChart, dite_eq_right hn] at hi
  norm_num at hi

end YeChenII

theorem _root_.«YeChenII».«rtAffineIsolation» : _root_.«YeChenII».«RtAffineIsolationSpec».«rtAffineIsolation_type» :=
  @_root_.«YeChenII».«rtAffineIsolation_conditional» (@_root_.«YeChenII».«baseJointAffine»)
theorem _root_.«YeChenII».«rtAffineIsolationFixed» : _root_.«YeChenII».«RtAffineIsolationSpec».«rtAffineIsolationFixed_type» :=
  @_root_.«YeChenII».«rtAffineIsolationFixed_conditional» (@_root_.«YeChenII».«baseJointAffine»)
theorem _root_.«YeChenII».«rtAffineIsolationRecenter» : _root_.«YeChenII».«RtAffineIsolationSpec».«rtAffineIsolationRecenter_type» :=
  @_root_.«YeChenII».«rtAffineIsolationRecenter_conditional»
