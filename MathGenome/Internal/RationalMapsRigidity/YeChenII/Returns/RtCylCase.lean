import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCylCase
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.CylPrimitive
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.LatNearest
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtLargest
import Mathlib.Analysis.Calculus.MeanValue

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.CylPrimitive
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.LatNearest
noncomputable section

open Filter Set Metric Function
open scoped Topology

namespace YeChenII

open DiskSpec RtTwoSpec RtShiftSpec RtRadiusDefSpec RtCylDataSpec RtFlowDataSpec
  LimitSpec RtIsometriesSpec RtCylCaseSpec

private theorem finiteChart_at_finite (z : ℂ) : DiskSpec.finiteChart (DiskSpec.sphereFinite z) = z := rfl

private theorem returnStep_of_finite {f : S → S} {a : ℕ} {x z : ℂ}
    (hz : (f^[a]) (DiskSpec.sphereFinite x) = DiskSpec.sphereFinite z) :
    RtTwoSpec.returnStep f a x = z - x := by
  unfold RtTwoSpec.returnStep
  rw [hz]
  rfl

private theorem longShift_at_center {d : ℕ} {f : RatdefsSpec.Rat d} {l : Filter ℕ}
    {x ℓ : ℕ → ℂ} {h : ℕ → ℕ} {η : ℕ → ℝ} {v : ℂ}
    (hs : SmallReturnShift l f x ℓ h η v) :
    (∀ᶠ n in l, 0 < ‖RtTwoSpec.returnStep f.val (h n) (x n)‖) ∧
    ScaleIsLittleO l (fun n => RtTwoSpec.returnStep f.val (h n) (x n)) (fun n => ‖ℓ n‖) := by
  obtain ⟨_, hℓ, _, _, hη, hηlim, hv, hc⟩ := hs
  have hzero : (0 : ℂ) ∈ ({0} : Set ℂ) := mem_singleton _
  have heq : ∀ᶠ n in l, RtTwoSpec.returnStep f.val (h n) (x n) =
      RtShiftSpec.smallReturnAffineConjugate f (h n) (x n) (ℓ n) 0 * ℓ n := by
    filter_upwards [hc.1 {0} (isCompact_singleton) (subset_univ _)] with n hn
    have hfin : RatdefsSpec.ratIterate f (h n) (DiskSpec.sphereFinite (x n)) ∈ DiskSpec.finiteChart.source := by
      simpa [smallReturnAffineDomain, RtShiftSpec.smallReturnAffineChart] using (hn hzero).2
    have he := DiskSpec.finiteChart.left_inv hfin
    rw [returnStep_of_finite he.symm]
    simp [RtShiftSpec.smallReturnAffineConjugate, RtShiftSpec.smallReturnAffineChart,
      (norm_pos_iff.mp (hℓ n))]
  let V := fun n => RtShiftSpec.smallReturnAffineConjugate f (h n) (x n) (ℓ n) 0 / (η n : ℂ)
  have hv' : Tendsto V l (𝓝 v) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [hc.2 {0} isCompact_singleton (subset_univ _) ε hε] with n hn
    simpa [V] using hn 0 hzero
  constructor
  · filter_upwards [heq, (Metric.tendsto_nhds.mp hv') 1 zero_lt_one] with n hn hV
    apply norm_pos_iff.mpr
    rw [hn]
    refine mul_ne_zero ?_ (norm_pos_iff.mp (hℓ n))
    intro hz
    simp [V, hz, dist_eq_norm, hv] at hV
  · refine ⟨Eventually.of_forall hℓ, Asymptotics.IsLittleO.of_bound ?_⟩
    intro ε hε
    have ht : Tendsto (fun n => V n * (η n : ℂ)) l (𝓝 0) := by
      simpa using hv'.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hηlim)
    filter_upwards [heq, (Metric.tendsto_nhds.mp ht) ε hε] with n hn hb
    rw [hn, norm_mul, norm_norm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    simpa [V, (Complex.ofReal_ne_zero.mpr (hη n).ne')] using
      (le_of_lt (show ‖V n * (η n : ℂ)‖ < ε by simpa using hb))

/-- The derivative bound controls the relative error of every secant in
the central window, even when its length is much smaller than the window. -/
private theorem windowSecant (W : ℂ → ℂ) (d : ℂ) (ε : ℝ)
    (hW : ∀ z ∈ closedBall (0 : ℂ) 8, DifferentiableAt ℂ W z)
    (hb : ∀ z ∈ closedBall (0 : ℂ) 8, ‖deriv W z / d - 1‖ ≤ ε)
    {z w : ℂ} (hz : z ∈ closedBall (0 : ℂ) 8) (hw : w ∈ closedBall (0 : ℂ) 8) :
    ‖(W w - W z) / d - (w - z)‖ ≤ ε * ‖w - z‖ := by
  let g := fun a : ℂ => W a / d - a
  have hg (a) (ha : a ∈ closedBall (0 : ℂ) 8) :
      HasDerivAt g (deriv W a / d - 1) a :=
    (((hW a ha).hasDerivAt.div_const d).sub (hasDerivAt_id a))
  have he := (convex_closedBall (0 : ℂ) 8).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun a ha => (hg a ha).hasDerivWithinAt) hb hz hw
  convert he using 2
  dsimp [g]
  ring

private theorem cylinderCenteredWindow {r : CylinderReturn} {C : CylinderData}
    (hg : CylinderGraph r C) :
    0 ∈ C.heights.withEnds ∧ C.graph 0 = 0 ∧ C.W 0 = r.p ∧
      C.step r 0 = r.displacement r.p := by
  obtain ⟨_, hy, h0, _, _, _, _, _, _, _, _, hc, _⟩ := hg
  have hzero : C.graph 0 = 0 := by simp [CylinderData.graph, h0]
  refine ⟨⟨hy.1.le, hy.2.le⟩, hzero, ?_, ?_⟩
  · simpa [CylinderData.center, hzero] using hc
  · simp [CylinderData.step, hc]

private theorem compact_mul_small {l : Filter ℕ} {σ : ℕ → ℂ}
    (hσ : Tendsto σ l (𝓝 0)) {K : Set ℂ} (hK : IsCompact K) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n in l, ∀ a ∈ K, ‖σ n * a‖ < c := by
  obtain ⟨M, hM, hB⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : ℂ)
  filter_upwards [(Metric.tendsto_nhds.mp hσ) (c / M) (div_pos hc hM)] with n hn a ha
  have hb : ‖a‖ ≤ M := by simpa using mem_closedBall.mp (hB ha)
  rw [norm_mul]
  exact ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_lt
    ((lt_div_iff₀ hM).mp (by simpa using hn)))

private theorem microscopicNormZero {l : Filter ℕ} {ℓ d : ℕ → ℂ}
    (hs : ScaleIsLittleO l ℓ (fun n => ‖d n‖)) :
    Tendsto (fun n => ℓ n / d n) l (𝓝 0) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  filter_upwards [hs.1, hs.2.bound (half_pos hε)] with n hn hb
  simp only [dist_zero_right, norm_div]
  apply ((div_le_iff₀ hn).2 ?_).trans_lt (half_lt_self hε)
  simpa using hb

private theorem scaledSecantError {A V v : ℂ} {e : ℝ} (hv : ‖v‖ = 1)
    (he : e ≤ 1 / 2) (h : ‖A - V‖ ≤ e * ‖V‖) (ha : ‖A - v‖ < e) :
    ‖V - v‖ < 4 * e := by
  have htriangle : ‖V - v‖ ≤ ‖A - V‖ + ‖A - v‖ := by
    simpa [norm_sub_rev V A, add_comm] using norm_sub_le_norm_sub_add_norm_sub V A v
  have hV : ‖V‖ ≤ ‖V - v‖ + 1 := by
    rw [← hv]
    simpa [add_comm, norm_sub_rev V v] using norm_le_insert v V
  have he₀ : 0 ≤ e := (norm_nonneg _).trans ha.le
  have hb := mul_le_mul_of_nonneg_left hV he₀
  have hc := mul_le_mul_of_nonneg_right he (norm_nonneg (V - v))
  nlinarith

private theorem microscopicCylinder (f : AffineReturnMap) (l : Filter ℕ)
    (x ℓ : ℕ → ℂ) (h : ℕ → ℕ) (η : ℕ → ℝ) (v : ℂ)
    (r : ℕ → CylinderReturn) (C : ℕ → CylinderData)
    (hs : SmallReturnShift l f.map x ℓ h η v)
    (hmatch : ∀ᶠ n in l, (r n).affineMap = f ∧ (r n).h = h n ∧ (r n).p = x n)
    (hC : CylinderPartOne l r C)
    (hscale : ScaleIsLittleO l ℓ (fun n => ‖(r n).displacement (r n).p‖)) :
    FlowMicroscopic l (fun n => .cylinder (C n)) η x ℓ
        (fun n => ℓ n / (r n).displacement (r n).p) v := by
  obtain ⟨_, hℓ, _, _, hη, _, hv, hshift⟩ := hs
  let d := fun n => (r n).displacement (r n).p
  let σ := fun n => ℓ n / d n
  let U := fun n a => ((C n).W (σ n * a) - x n) / ℓ n
  have hσ : Tendsto σ l (𝓝 0) := microscopicNormZero hscale
  have hNZ : ∀ᶠ n in l, d n ≠ 0 ∧ ℓ n ≠ 0 ∧ σ n ≠ 0 ∧ (η n : ℂ) ≠ 0 := by
    filter_upwards [hscale.1] with n hd
    have hd' : d n ≠ 0 := norm_pos_iff.mp hd
    have hℓ' := norm_pos_iff.mp (hℓ n)
    exact ⟨hd', hℓ', div_ne_zero hℓ' hd', Complex.ofReal_ne_zero.mpr (hη n).ne'⟩
  obtain ⟨hwindow, hτ, _, _, _, _, _, hder, _⟩ := hC
  have hcentral : ∀ᶠ n in l,
      0 ∈ (C n).heights.withEnds ∧ (C n).graph 0 = 0 ∧ (C n).W 0 = x n ∧
        (C n).step (r n) 0 = d n ∧ closedBall (0 : ℂ) 8 ⊆ (C n).windowDomain := by
    filter_upwards [hwindow, hmatch] with n hn hm
    obtain ⟨hy, hg, hW, hd⟩ := cylinderCenteredWindow hn.2.1
    exact ⟨hy, hg, hW.trans hm.2.2, hd, by simpa only [hg] using (hn.2.2.1.2 0 hy).1⟩
  have hsec (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in l, ∀ z ∈ closedBall (0 : ℂ) 8,
      ∀ w ∈ closedBall (0 : ℂ) 8,
      ‖((C n).W w - (C n).W z) / d n - (w - z)‖ ≤ ε * ‖w - z‖ := by
    filter_upwards [hcentral, hwindow, hder ε hε] with n hc hw hb z hz w hw'
    apply windowSecant _ _ ε (fun a ha => hw.2.2.1.1.2 a (hc.2.2.2.2 ha))
    · intro a ha
      simpa only [hc.2.1, zero_add, hc.2.2.2.1] using hb 0 hc.1 a ha
    · exact hz
    · exact hw'
  have hU : TendstoLocallyUniformlyOn l dist
      (fun n => {a | σ n * a ∈ (C n).windowDomain ∧ ℓ n ≠ 0}) U univ id := by
    constructor
    · intro K hK _
      filter_upwards [compact_mul_small hσ hK (by norm_num : (0 : ℝ) < 1), hcentral, hNZ]
        with n hb hc hn a ha
      exact ⟨hc.2.2.2.2 (mem_closedBall_zero_iff.mpr ((hb a ha).le.trans (by norm_num))), hn.2.1⟩
    · intro K hK _ ε hε
      obtain ⟨M, hM, hB⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : ℂ)
      filter_upwards [compact_mul_small hσ hK (by norm_num : (0 : ℝ) < 1),
        hcentral, hNZ, hsec (ε / (2 * M)) (by positivity)] with n hb hc hn he a ha
      have hs' := he 0 (mem_closedBall_self (by norm_num)) (σ n * a)
        (mem_closedBall_zero_iff.mpr ((hb a ha).le.trans (by norm_num)))
      rw [hc.2.2.1, sub_zero] at hs'
      have heq : ((C n).W (σ n * a) - x n) / d n - σ n * a = σ n * (U n a - a) := by
        dsimp [σ, U]
        field_simp [hn.1, hn.2.1]
      rw [heq, norm_mul, norm_mul] at hs'
      have hbound : ‖U n a - a‖ ≤ ε / (2 * M) * ‖a‖ := by
        apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn.2.2.1)
        simpa only [mul_left_comm] using hs'
      have hMa : ‖a‖ ≤ M := by simpa using mem_closedBall.mp (hB ha)
      rw [dist_eq_norm]
      exact hbound.trans_lt (by
        calc
          _ ≤ ε / (2 * M) * M := mul_le_mul_of_nonneg_left hMa (by positivity)
          _ = ε / 2 := by field_simp [hM.ne']
          _ < ε := half_lt_self hε)
  refine ⟨hv, hNZ.mono (fun _ hn => ⟨hn.2.1, hn.2.2.1⟩), hσ, hU, ?_⟩
  have hlocal (K : Set ℂ) (hK : IsCompact K) : ∀ᶠ n in l, ∀ a ∈ K,
      σ n * a ∈ (C n).heights.strip 4 ∧
      σ n * a ∈ closedBall (0 : ℂ) 8 ∧ (C n).lift (σ n * a) ∈ closedBall (0 : ℂ) 8 ∧
      (r n).iterate (r n).h ((C n).W (σ n * a)) =
        DiskSpec.sphereFinite ((C n).W ((C n).lift (σ n * a))) := by
    filter_upwards [compact_mul_small hσ hK (by norm_num : (0 : ℝ) < 1), hcentral, hwindow,
      (Metric.tendsto_nhds.mp hτ) 1 zero_lt_one] with n hb hc hw ht a ha
    have hz : σ n * a ∈ ball ((C n).graph 0) 4 := by
      rw [hc.2.1, mem_ball, dist_zero_right]
      exact (hb a ha).trans (by norm_num)
    have hx := hw.2.2.2.2.2.2 0 hc.1 _ hz
    have hΔ := hw.2.2.2.2.1.2.2 _ hx.1
    have ht' : (C n).τ < 1 := (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using ht)
    refine ⟨hx.1, mem_closedBall_zero_iff.mpr ((hb a ha).le.trans (by norm_num)), ?_, hx.2.2.2.1⟩
    apply mem_closedBall_zero_iff.mpr
    change ‖σ n * a + (C n).Δ (σ n * a)‖ ≤ 8
    exact (norm_add_le _ _).trans (by linarith [hb a ha])
  constructor
  · intro K hK _
    filter_upwards [hlocal K hK, hNZ] with n hl hn a ha
    exact ⟨(hl a ha).1, hn.2.2.1, (hη n).ne'⟩
  · intro K hK _ ε hε
    obtain ⟨M, hM, hB⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : ℂ)
    let e := min (ε / 4) (1 / 2 : ℝ)
    have he : 0 < e := lt_min (by positivity) (by norm_num)
    have he₁ : e ≤ 1 / 2 := min_le_right ..
    have he₂ : 4 * e ≤ ε := by linarith [min_le_left (ε / 4) (1 / 2 : ℝ)]
    filter_upwards [hlocal K hK, hNZ, hsec e he, hmatch,
      hU.2 K hK (subset_univ _) 1 zero_lt_one,
      hshift.2 (closedBall 0 (M + 1)) (isCompact_closedBall _ _) (subset_univ _) e he]
        with n hl hn hS hm hu hF a ha
    have hUa : U n a ∈ closedBall (0 : ℂ) (M + 1) := by
      have hx : ‖U n a - a‖ < 1 := by simpa [dist_eq_norm] using hu a ha
      have hMa : ‖a‖ ≤ M := by simpa using mem_closedBall.mp (hB ha)
      apply mem_closedBall_zero_iff.mpr
      have htri := norm_add_le (U n a - a) a
      rw [sub_add_cancel] at htri
      linarith
    obtain ⟨_, hz, hw, heq⟩ := hl a ha
    let z := σ n * a
    let w := (C n).lift z
    let A := ((C n).W w - (C n).W z) / (ℓ n * (η n : ℂ))
    let V := (C n).Δ z / (σ n * (η n : ℂ))
    have hEqA : (RtShiftSpec.smallReturnAffineConjugate f.map (h n) (x n) (ℓ n) (U n a) - U n a) /
        (η n : ℂ) = A := by
      have hchart : RtShiftSpec.smallReturnAffineChart (x n) (ℓ n) (U n a) = (C n).W z := by
        dsimp [RtShiftSpec.smallReturnAffineChart, U, z]
        field_simp [hn.2.1]
        ring
      have hit := heq
      change ((r n).affineMap.map.val^[(r n).h]) (DiskSpec.sphereFinite ((C n).W z)) =
        DiskSpec.sphereFinite ((C n).W w) at hit
      rw [hm.1, hm.2.1] at hit
      unfold RtShiftSpec.smallReturnAffineConjugate
      rw [hchart, show RatdefsSpec.ratIterate f.map (h n) (DiskSpec.sphereFinite ((C n).W z)) =
        DiskSpec.sphereFinite ((C n).W w) from hit, finiteChart_at_finite]
      dsimp [U, A, z]
      field_simp [hn.2.1, hn.2.2.2]
      ring
    have hA : ‖A - v‖ < e := by simpa only [dist_eq_norm, hEqA] using hF (U n a) hUa
    have hSb := hS z hz w hw
    have hdiff : w - z = (C n).Δ z := by dsimp [w, CylinderData.lift]; ring
    rw [hdiff] at hSb
    have hEqS : A - V = (((C n).W w - (C n).W z) / d n - (C n).Δ z) /
        (σ n * (η n : ℂ)) := by
      dsimp [A, V, σ]
      field_simp [hn.1, hn.2.1, hn.2.2.2]
    have hAV : ‖A - V‖ ≤ e * ‖V‖ := by
      rw [hEqS, norm_div, show ‖V‖ = ‖(C n).Δ z‖ / ‖σ n * (η n : ℂ)‖ from norm_div ..]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hSb (norm_nonneg _)
    change dist V v < ε
    rw [dist_eq_norm]
    exact (scaledSecantError hv he₁ hAV hA).trans_le he₂

/-- The fixed-map identity branch, conditional on the nearest-return and
primitive-cylinder theorems. -/
theorem rtCylCase_conditional
    (nearest : LatNearestSpec.latNearest_type)
    (primitive : CylPrimitiveSpec.cylPrimitiveFixed_type) : rtCylCase_type := by
  classical
  intro f u x ℓ h η v hh l R hs hsep hid
  have htime : Tendsto h l atTop :=
    largestDiskIdentityTime f.map f.degree_ge_two f.infinity_critical x ℓ h η v l hh hs hid
  have hR : ∀ᶠ n in l, 0 < R n :=
    (largestDiskScale f.map f.degree_ge_two f.infinity_critical x ℓ h η v l hh hs).2.2.1.mono
      fun _ hn => hn.1
  have hlarge : ∀ᶠ n in l, 2 ≤ h n := (tendsto_atTop.1 htime) 2
  have hfin : ∀ᶠ n in l, ∀ a ≤ h n, ∃ z : ℂ,
      (f.map.val^[a]) (DiskSpec.sphereFinite (x n)) = DiskSpec.sphereFinite z := by
    filter_upwards [hR] with n hn a ha
    have hf := (iterateUnivalenceRadius_prefix_univalent f.map (h n) f.degree_ge_two
      f.infinity_critical (hh n) (x n) hn a ha).1
        (show x n ∈ disk (x n) (R n) from mem_ball_self hn)
    exact ⟨_, (DiskSpec.finiteChart.left_inv hf).symm⟩
  let step := fun n a => RtTwoSpec.returnStep f.map.val a (x n)
  -- At indices with time one, use time two to give the cylinder data a proper short time.
  let H := fun n => max 2 (h n)
  have hmin : ∀ n, ∃ k : ℕ, 0 < k ∧ k < H n ∧
      ∀ a : ℕ, 0 < a → a < H n → ‖step n k‖ ≤ ‖step n a‖ := by
    intro n
    have hH : 1 < H n := lt_of_lt_of_le (by decide : 1 < 2) (le_max_left ..)
    obtain ⟨k, hk, hsmall⟩ := Finset.exists_min_image (Finset.Ico 1 (H n))
      (fun a => ‖step n a‖) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hH⟩⟩
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
    exact ⟨k, hk₁, hk₂, fun a ha ha' => hsmall a (Finset.mem_Ico.mpr ⟨ha, ha'⟩)⟩
  choose k hk₁ hk₂ hkmin using hmin
  let r : ℕ → CylinderReturn := fun n => ⟨f, H n, k n, ⟨hk₁ n, hk₂ n⟩, x n⟩
  let A : NearestReturnData := ⟨f.degree, f.map, f.degree_ge_two, f.infinity_critical, h, hh, x, k⟩
  have hmatch : ∀ᶠ n in l, H n = h n := hlarge.mono fun n hn => max_eq_right hn
  have hsep' (M : ℝ) (hM : 0 < M) : ∀ᶠ n in l, ∀ a : ℕ, 0 < a → a < h n →
      M * ‖ℓ n‖ ≤ ‖step n a‖ := by
    filter_upwards [hfin, hsep M hM] with n hf hs' a ha ha'
    obtain ⟨z, hz⟩ := hf a ha'.le
    rw [show step n a = z - x n from returnStep_of_finite hz]
    by_contra! hbad
    apply hs' a ha ha'
    exact ⟨z, Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hbad), hz.symm⟩
  have hℓ := hs.2.1
  have hpos : ∀ᶠ n in l, 0 < ‖step n (k n)‖ := by
    filter_upwards [hmatch, hsep' 1 zero_lt_one] with n hm he
    simpa using lt_of_lt_of_le (mul_pos zero_lt_one (hℓ n))
      (he (k n) (hk₁ n) (by simpa only [← hm] using hk₂ n))
  have hscale : ScaleIsLittleO l ℓ (fun n => ‖step n (k n)‖) := by
    refine ⟨hpos, Asymptotics.IsLittleO.of_bound ?_⟩
    intro ε hε
    filter_upwards [hmatch, hsep' ε⁻¹ (inv_pos.mpr hε)] with n hn he
    have hb := he (k n) (hk₁ n) (hn ▸ hk₂ n)
    rw [← div_eq_inv_mul, div_le_iff₀ hε] at hb
    simpa [mul_comm] using hb
  obtain ⟨hlongpos, hlong⟩ := longShift_at_center hs
  have hnear : NearestReturnHypotheses A l 1 := by
    refine ⟨htime, hR, zero_lt_one, hid, ?_, ⟨hpos, hlong.2.trans_isBigO hscale.2.isBigO.norm_left⟩⟩
    filter_upwards [hmatch, hpos] with n hn hp
    exact ⟨hk₁ n, show k n < h n from hn ▸ hk₂ n, hp, fun a ha ha' => hkmin n a ha (hn.symm ▸ ha')⟩
  obtain ⟨hsmall, _, htwo⟩ := nearest A u 1 hnear
  have hin : CylinderInput l r := by
    constructor
    · constructor
      · constructor
        · intro K hK hKU
          filter_upwards [hmatch, htwo.1.1 K hK hKU] with n hn he
          simpa only [r, hn] using he
        · intro K hK hKU ε hε
          filter_upwards [hmatch, htwo.1.2 K hK hKU ε hε] with n hn he
          simpa only [r, hn] using he
      · exact htwo.2
    · filter_upwards [hmatch, hfin] with n hn hf a ha ha'
      obtain ⟨z, hz⟩ := hf a (by simpa only [r, hn] using ha'.le)
      refine ⟨z, hz, ?_⟩
      have hb := hkmin n a ha ha'
      rw [show step n a = z - x n from returnStep_of_finite hz] at hb
      exact (half_le_self (norm_nonneg (step n (k n)))).trans hb
  have hdisp : ∀ᶠ n in l, (r n).displacement (r n).p = step n (k n) := by
    filter_upwards [hmatch, hfin] with n hn hf
    obtain ⟨z, hz⟩ := hf (k n) (hn ▸ (hk₂ n).le)
    rw [show step n (k n) = z - x n from returnStep_of_finite hz]
    change DiskSpec.finiteChart ((f.map.val^[k n]) (DiskSpec.sphereFinite (x n))) - x n = _
    rw [hz, finiteChart_at_finite]
  have hfixed : FixedReturnSetup f u (fun n => (r n).h) :=
    htime.congr' (hmatch.mono fun _ hn => hn.symm)
  have hη := Eventually.of_forall hs.2.2.2.2.1 (f := l)
  have hηlim := hs.2.2.2.2.2.1
  obtain ⟨mStar, C, hC, _, _⟩ :=
    primitive f u r η (fun _ => rfl) hfixed hin hη hηlim
  have hscale' : ScaleIsLittleO l ℓ (fun n => ‖(r n).displacement (r n).p‖) := by
    refine ⟨?_, hscale.2.congr' EventuallyEq.rfl (hdisp.mono fun _ hn => congrArg norm hn.symm)⟩
    filter_upwards [hscale.1, hdisp] with n hn he
    simpa only [he] using hn
  refine ⟨r, C, mStar, ⟨fun _ => rfl, hfixed, hin, ⟨hη, hηlim⟩, hC⟩, ?_,
    hscale', ⟨hsmall.1, hsmall.2.congr' (hdisp.mono fun _ hn => hn.symm) EventuallyEq.rfl⟩, ?_⟩
  · filter_upwards [hmatch, hlongpos] with n hn hp
    exact ⟨hn, rfl, hp, fun a ha ha' => hkmin n a ha (hn.symm ▸ ha')⟩
  · apply microscopicCylinder f l x ℓ h η v r C hs ?_ hC.1 hscale'
    exact hmatch.mono fun _ hn => ⟨rfl, hn, rfl⟩

end YeChenII

theorem _root_.«YeChenII».«rtCylCase» : _root_.«YeChenII».«RtCylCaseSpec».«rtCylCase_type» :=
  @_root_.«YeChenII».«rtCylCase_conditional» (@_root_.«YeChenII».«latNearest») (@_root_.«YeChenII».«cylPrimitiveFixed»)
