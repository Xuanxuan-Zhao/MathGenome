import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRealize
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.MeanValue

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.FlowShadow
noncomputable section

open Filter Set Function Metric
open scoped Topology ContDiff
open YeChenII.RtFlowDataSpec YeChenII.RtFlowBoundsSpec YeChenII.RtCylDataSpec
open YeChenII.FlowShadowSpec YeChenII.RtRealizeSpec

namespace YeChenII

private theorem retained_height {B : CylinderData} {c : ℝ} (hc : CylinderCaps B c)
    (hzero : 0 ∈ B.heights.interior) {z : ℂ} (hz : z ∈ B.truncatedHeights.strip 0) :
    z.im ∈ B.heights.interior := by
  simp only [CylinderInterval.strip, Set.mem_ofPred_eq, add_zero, sub_zero,
    CylinderData.truncatedHeights] at hz
  change B.heights.lower < (z.im : EReal) ∧ (z.im : EReal) < B.heights.upper
  have hzero' : B.heights.lower < ((0 : ℝ) : EReal) ∧ ((0 : ℝ) : EReal) < B.heights.upper := hzero
  constructor
  · by_cases h : B.heights.lower = ⊥
    · simp [h]
    · have he := EReal.coe_toReal (ne_of_lt (hzero'.1.trans (EReal.coe_lt_top 0))) h
      have ha := (hc.2 .lower _ he.symm).2.1
      exact lt_trans ha.1 (by simpa [h] using hz.1)
  · by_cases h : B.heights.upper = ⊤
    · simp [h]
    · have he := EReal.coe_toReal h (ne_of_gt ((EReal.bot_lt_coe 0).trans hzero'.2))
      have ha := (hc.2 .upper _ he.symm).2.1
      exact lt_trans (by simpa [h] using hz.2) ha.2

private theorem height_in_collar {B : CylinderData} {z : ℂ} (hz : z.im ∈ B.heights.interior) :
    z ∈ B.heights.strip 4 := by
  change B.heights.lower < (z.im : EReal) ∧ (z.im : EReal) < B.heights.upper at hz
  exact ⟨hz.1.trans_le (EReal.coe_le_coe_iff.mpr (by linarith)),
    lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (by linarith)) hz.2⟩

private theorem displacement_int_translation {B : CylinderData} (hB : CylinderLiftOnStrip B)
    {z : ℂ} (hz : z ∈ B.heights.strip 4) (j : ℤ) : B.Δ (z + (j : ℂ)) = B.Δ z := by
  classical
  let S := B.heights.strip 4
  have hmem (w : ℂ) (k : ℤ) : w + (k : ℂ) ∈ S ↔ w ∈ S := by
    simp [S, CylinderInterval.strip, Complex.add_im]
  let g : ℂ → ℂ := fun w => if w ∈ S then B.Δ w else 0
  have hg : Periodic g 1 := by
    intro w
    have hw : w + 1 ∈ S ↔ w ∈ S := by simpa using hmem w 1
    by_cases h : w ∈ S
    · simpa [g, h, hw.mpr h] using hB.2.1 w h
    · simp [g, h, mt hw.mp h]
  simpa [g, show z ∈ S from hz, (hmem z j).mpr hz, add_comm] using hg.int_mul j z

private def offset (B : CylinderData) (z : ℂ) : ℝ := z.re - B.x₀ z.im

private theorem offset_shift (B : CylinderData) (z : ℂ) (j : ℤ) :
    offset B (z + (j : ℂ)) = offset B z + (j : ℝ) := by
  simp [offset, Complex.add_re, Complex.add_im]
  ring

private theorem round_offset_zero {B : CylinderData} {z : ℂ} (hz : |offset B z| < 1 / 3) :
    round (offset B z) = 0 := by
  have hh := abs_lt.mp hz
  exact round_eq_zero_iff.mpr ⟨by linarith, by linarith⟩

private theorem rounded_in_window (B : CylinderData) (z : ℂ) (j : ℤ) :
    dist (z - (j : ℂ)) (B.graph z.im) = |offset B z - (j : ℝ)| := by
  rw [dist_eq_norm]
  have he : z - (j : ℂ) - B.graph z.im = ((offset B z - (j : ℝ) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [CylinderData.graph, offset, Complex.sub_re, Complex.add_re, Complex.mul_re]
      ring
    · simp [CylinderData.graph, Complex.sub_im, Complex.add_im, Complex.mul_im]
  rw [he, Complex.norm_real, Real.norm_eq_abs]

private theorem cylinder_step {r : CylinderReturn} {B : CylinderData}
    (hgraph : CylinderGraph r B) (hlift : CylinderLiftOnStrip B)
    (heq : CylinderLiftEquations r B)
    (hslope : ∀ y ∈ B.heights.withEnds, |derivWithin B.x₀ B.heights.withEnds y| ≤ 1)
    (hsmall : B.τ < 1 / 4)
    {z : ℂ} (hz : z.im ∈ B.heights.interior) (hz' : (B.lift z).im ∈ B.heights.interior) :
    let j := round (offset B z)
    let j' := round (offset B (B.lift z))
    |j' - j| ≤ 1 ∧ ∃ n : ℕ, 0 < n ∧
      (n : ℤ) = (r.h : ℤ) - (j' - j) * r.k ∧
      r.iterate n (B.W (z - (j : ℂ))) =
        DiskSpec.sphereFinite (B.W (B.lift z - (j' : ℂ))) := by
  let z' := B.lift z
  let j := round (offset B z)
  let j' := round (offset B z')
  change |j' - j| ≤ 1 ∧ ∃ n : ℕ, 0 < n ∧
    (n : ℤ) = (r.h : ℤ) - (j' - j) * r.k ∧
    r.iterate n (B.W (z - (j : ℂ))) = DiskSpec.sphereFinite (B.W (z' - (j' : ℂ)))
  have hsub : B.heights.interior ⊆ B.heights.withEnds :=
    fun _ hy => ⟨hy.1.le, hy.2.le⟩
  have hconv : Convex ℝ B.heights.withEnds :=
    convex_iff_ordConnected.mpr ⟨fun x hx y hy u hu =>
      ⟨hx.1.trans (EReal.coe_le_coe_iff.mpr hu.1),
        (EReal.coe_le_coe_iff.mpr hu.2).trans hy.2⟩⟩
  have hgraph' : ContDiffOn ℝ ∞ B.x₀ B.heights.withEnds := hgraph.2.2.2.1
  have hx := Convex.norm_image_sub_le_of_norm_derivWithin_le
    (hgraph'.differentiableOn (by simp)) (fun y hy => by simpa [Real.norm_eq_abs] using hslope y hy)
    hconv (hsub hz) (hsub hz')
  have hd : ‖z' - z‖ < 1 / 2 := by
    have h := hlift.2.2 z (height_in_collar hz)
    have he : z' - z = B.Δ z := by dsimp [z', CylinderData.lift]; ring
    rw [he]
    linarith
  have hre := (Complex.abs_re_le_norm (z' - z)).trans_lt hd
  have him := (Complex.abs_im_le_norm (z' - z)).trans_lt hd
  simp only [Complex.sub_re] at hre
  simp only [Complex.sub_im] at him
  simp only [Real.norm_eq_abs, one_mul] at hx
  change |B.x₀ z'.im - B.x₀ z.im| ≤ |z'.im - z.im| at hx
  have hoff : |offset B z' - offset B z| < 1 := by
    dsimp [offset]
    rw [show z'.re - B.x₀ z'.im - (z.re - B.x₀ z.im) =
        (z'.re - z.re) - (B.x₀ z'.im - B.x₀ z.im) by ring]
    have hx' := abs_lt.mp (hx.trans_lt him)
    rw [abs_lt] at hre ⊢
    constructor <;> linarith [hre.1, hre.2, hx'.1, hx'.2]
  have hj := abs_sub_round (offset B z)
  have hj' := abs_sub_round (offset B z')
  -- Each rounding error is at most one half, including at a tie.
  have hdiffR : |(j' : ℝ) - (j : ℝ)| < 2 := by
    change |offset B z - (j : ℝ)| ≤ 1 / 2 at hj
    change |offset B z' - (j' : ℝ)| ≤ 1 / 2 at hj'
    rw [abs_lt] at hoff ⊢
    rw [abs_le] at hj hj'
    constructor <;> linarith [hoff.1, hoff.2, hj.1, hj.2, hj'.1, hj'.2]
  have hdiff : |j' - j| ≤ 1 := by
    have hh : |j' - j| < (2 : ℤ) := by exact_mod_cast hdiffR
    omega
  have hwin : z - (j : ℂ) ∈ ball (B.graph z.im) 4 := by
    rw [mem_ball, rounded_in_window]
    linarith
  have hp' : B.lift (z - (j : ℂ)) = z' - (j : ℂ) := by
    have hp := displacement_int_translation hlift (height_in_collar hz) (-j)
    simp only [Int.cast_neg, ← sub_eq_add_neg] at hp
    simp [z', CylinderData.lift, hp]
    ring
  have he := heq.2 z.im (hsub hz) _ hwin
  have hk := r.times.1
  have hkh := r.times.2
  refine ⟨hdiff, ?_⟩
  rcases (show j' - j = 0 ∨ j' - j = 1 ∨ j' - j = -1 by
    have hh := abs_le.mp hdiff
    omega) with h | h | h
  · have hjj : j' = j := by omega
    exact ⟨r.h, hk.trans hkh, by simp [h], by rw [hjj]; simpa [hp'] using he.2.2.2.1⟩
  · have hjj : j' = j + 1 := by omega
    refine ⟨r.h - r.k, by omega, ?_, ?_⟩
    · simp [h, Nat.cast_sub hkh.le]
    · rw [he.2.2.2.2, hp', hjj]
      push_cast
      ring_nf
  · have hjj : j' = j - 1 := by omega
    have hwin' : z' - (j : ℂ) ∈ ball (B.graph z'.im) 4 := by
      rw [mem_ball, rounded_in_window]
      have hc : (j : ℝ) = (j' : ℝ) + 1 := by exact_mod_cast (show j = j' + 1 by omega)
      rw [hc, abs_lt]
      rw [abs_le] at hj'
      constructor <;> linarith [hj'.1, hj'.2]
    have ht := (heq.1 z'.im (hsub hz') _ hwin').2.2
    refine ⟨r.k + r.h, by omega, by push_cast; rw [h]; ring, ?_⟩
    change (r.affineMap.map.val^[r.k + r.h]) (DiskSpec.sphereFinite (B.W (z - (j : ℂ)))) = _
    rw [Function.iterate_add_apply]
    change (r.affineMap.map.val^[r.k]) (r.iterate r.h (B.W (z - (j : ℂ)))) = _
    rw [he.2.2.2.1, hp']
    change r.iterate r.k (B.W (z' - (j : ℂ))) = _
    rw [ht, hjj]
    push_cast
    ring_nf


private def physicalReturn (D : RtFlowDataSpec.FlowDomain) (f : DiskSpec.S → DiskSpec.S) (h k : ℕ) : Prop :=
  ∀ (m : ℕ) (x y : ℂ) (J : ℤ),
    0 < m → (match D with | .disk .. => J = 0 | .cylinder _ => |J| ≤ 1) →
    (∀ j ≤ m, D.lift^[j] x ∈ D.omegaLift) →
    flowGraphOffset D x → flowGraphOffset D y →
    D.lift^[m] x = y + (J : ℂ) →
    let n := ((m : ℤ) * h - J * k).toNat
    0 < n ∧ (n : ℤ) = (m : ℤ) * h - J * k ∧
    f^[n] (DiskSpec.sphereFinite (D.W x)) = DiskSpec.sphereFinite (D.W y)

private theorem disk_physicalReturn {W Δ : ℂ → ℂ} {f : DiskSpec.S → DiskSpec.S} {h k : ℕ}
    (hh : 0 < h)
    (heq : ∀ z ∈ DiskSpec.disk 0 (3 / 2), f^[h] (DiskSpec.sphereFinite (W z)) =
      DiskSpec.sphereFinite (W (flowLift Δ z))) :
    physicalReturn (.disk W Δ) f h k := by
  intro m x y J hm hJ horbit _ _ hend
  change J = 0 at hJ
  subst J
  simp only [Int.cast_zero, add_zero] at hend
  have aux : ∀ j ≤ m, f^[j * h] (DiskSpec.sphereFinite (W x)) =
      DiskSpec.sphereFinite (W ((flowLift Δ)^[j] x)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hz : (flowLift Δ)^[j] x ∈ DiskSpec.unitDisk := horbit j (by omega)
      have hz' : (flowLift Δ)^[j] x ∈ DiskSpec.disk 0 (3 / 2) := by
        exact ball_subset_ball (by norm_num) hz
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih (by omega),
        heq _ hz', Function.iterate_succ_apply']
  change (0 < ((m : ℤ) * h - (0 : ℤ) * k).toNat ∧ _)
  have htime : ((m : ℤ) * h - (0 : ℤ) * k).toNat = m * h := by
    rw [zero_mul, sub_zero, ← Int.natCast_mul, Int.toNat_natCast]
  rw [htime]
  exact ⟨Nat.mul_pos hm hh, by simp, (aux m le_rfl).trans (congrArg
    (DiskSpec.sphereFinite ∘ W) hend)⟩

private theorem cylinder_physicalReturn {r : CylinderReturn} {B : CylinderData}
    (hgraph : CylinderGraph r B) (hlift : CylinderLiftOnStrip B)
    (heq : CylinderLiftEquations r B)
    (hslope : ∀ y ∈ B.heights.withEnds, |derivWithin B.x₀ B.heights.withEnds y| ≤ 1)
    (hsmall : B.τ < 1 / 4) (hcaps : ∃ c, CylinderCaps B c) :
    physicalReturn (.cylinder B) r.affineMap.map.val r.h r.k := by
  intro m x y J hm _ horbit hx hy hend
  obtain ⟨c, hc⟩ := hcaps
  let z : ℕ → ℂ := fun l => B.lift^[l] x
  let j : ℕ → ℤ := fun l => round (offset B (z l))
  let X : ℕ → DiskSpec.S := fun l => DiskSpec.sphereFinite (B.W (z l - (j l : ℂ)))
  have hz (l : ℕ) (hl : l ≤ m) : (z l).im ∈ B.heights.interior :=
    retained_height hc hgraph.2.1 (horbit l hl)
  have hs (l : ℕ) : z (l + 1) = B.lift (z l) := Function.iterate_succ_apply' _ _ _
  have hj₀ : j 0 = 0 := round_offset_zero hx
  have hjm : j m = J := by
    change z m = y + (J : ℂ) at hend
    change round (offset B (z m)) = J
    rw [hend, offset_shift, round_add_intCast, round_offset_zero hy, zero_add]
  have hX₀ : X 0 = DiskSpec.sphereFinite (B.W x) := by simp [X, z, hj₀]
  have hXm : X m = DiskSpec.sphereFinite (B.W y) := by
    change z m = y + (J : ℂ) at hend
    simp only [X, hjm, hend, add_sub_cancel_right]
  -- The accumulated time depends on the current representative only through its index.
  have aux : ∀ l ≤ m, ∃ n : ℕ, (0 < l → 0 < n) ∧
      (n : ℤ) = (l : ℤ) * r.h - (j l - j 0) * r.k ∧
      r.affineMap.map.val^[n] (X 0) = X l := by
    intro l
    induction l with
    | zero => exact fun _ => ⟨0, by simp, by simp, rfl⟩
    | succ l ih =>
      intro hl
      obtain ⟨n, _, htime, hn⟩ := ih (by omega)
      obtain ⟨_, d, hdpos, hd, hstep⟩ :=
        cylinder_step hgraph hlift heq hslope hsmall (hz l (by omega)) (hs l ▸ hz (l + 1) hl)
      change (d : ℤ) = (r.h : ℤ) -
        (round (offset B (B.lift (z l))) - j l) * r.k at hd
      rw [← hs] at hd hstep
      refine ⟨d + n, fun _ => by omega, ?_, ?_⟩
      · change (d : ℤ) = (r.h : ℤ) - (j (l + 1) - j l) * r.k at hd
        push_cast
        rw [htime, hd]
        ring
      · rw [Function.iterate_add_apply, hn]
        exact hstep
  obtain ⟨n, hpos, htime, hiter⟩ := aux m le_rfl
  rw [hjm, hj₀, sub_zero] at htime
  have hn : ((m : ℤ) * r.h - J * r.k).toNat = n := by rw [← htime]; simp
  dsimp only
  rw [hn]
  exact ⟨hpos hm, htime, by simpa only [hX₀, hXm, RtFlowDataSpec.FlowDomain.W] using hiter⟩

private theorem physicalReturn_eventually {ι : Type*} {l : Filter ι} {D : ι → RtFlowDataSpec.FlowDomain}
    {η : ι → ℝ} {f : ι → DiskSpec.S → DiskSpec.S} {h k : ι → ℕ}
    (hin : PhysicalReturnInput l D η f h k) :
    positiveFlowSteps l η ∧ ∀ᶠ i in l, physicalReturn (D i) (f i) (h i) (k i) := by
  rcases hin with ⟨W, Δ, rfl, hd⟩ | ⟨r, B, mStar, rfl, hr, hB⟩
  · refine ⟨hd.1, ?_⟩
    filter_upwards [hd.2.1] with i hi
    exact disk_physicalReturn hi.1 (fun z hz => (hi.2.2.2.1 z hz).2)
  · refine ⟨hB.1, ?_⟩
    have hp : CylinderPartOne l r B := hB.2.1
    have hc : CylinderPartTwo l r η mStar B := hB.2.2
    filter_upwards [hp.1, hp.2.2.2.2.1 1 zero_lt_one, hc.1,
      hp.2.1.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)] with i hi hs hcap hτ
    obtain ⟨hf, hh, hk⟩ := hr i
    rw [← hf, ← hh, ← hk]
    exact cylinder_physicalReturn hi.2.1 hi.2.2.2.2.1 hi.2.2.2.2.2
      (fun y hy => (hs y hy).le) hτ ⟨_, hcap.2.1⟩


private theorem sampling_square_geometry {M a b : ℝ} (hM : 10000 < M)
    (hab : FlowReturnInterval M a b) {w : ℂ} (hw : w ∈ flowSamplingSquare M a b) :
    |w.re| < M / 16 ∧ w.im ∈ flowHalvedInterval a b ∧
      |w.re| < M / 200 ∧ |w.im| < M / 2 + M / 200 := by
  have hw' : |w.re| < M / 200 ∧ |w.im - (a + b) / 2| < M / 200 := hw
  obtain ⟨ha, hab', hb, hlen⟩ := hab
  have hv := abs_lt.mp hw'.2
  refine ⟨by linarith [hw'.1], ⟨?_, ?_⟩, hw'.1, abs_lt.mpr ⟨?_, ?_⟩⟩ <;>
    linarith [hv.1, hv.2]

private theorem timing_bound {η T s M : ℝ} (hM : 10000 < M) (hT : M / 2 ≤ T)
    (hη : 0 < η) (hη' : η < 1) (hs : |s| < 2) :
    let m := ⌊(T + s) / η⌋₊
    0 < m ∧ |(m : ℝ) * η - T - s| ≤ η := by
  have hs' := abs_lt.mp hs
  have hT' : 0 ≤ (T + s) / η := div_nonneg (by linarith [hs'.1]) hη.le
  dsimp
  constructor
  · have hle : 1 ≤ (T + s) / η := (le_div_iff₀ hη).mpr (by linarith [hs'.1])
    exact (Nat.le_floor_iff hT').2 (by simpa using hle)
  · have hlow := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one ((T + s) / η))
    have hupp := (le_div_iff₀ hη).mp (Nat.floor_le hT')
    rw [abs_le]
    constructor <;> linarith

private theorem realize_at {D : RtFlowDataSpec.FlowDomain} {f : DiskSpec.S → DiskSpec.S} {h k : ℕ}
    {η M a b T δ C : ℝ} {J : ℤ} {Φ₀ Φ : ℂ → ℂ}
    (hM : 10000 < M) (hη : 0 < η) (hη' : η < 1)
    (hδ : |δ| < 1) (herr : C * η ^ 2 * D.τ < 1)
    (hab : FlowReturnInterval M a b) (hT : M / 2 ≤ T)
    (hgraph : ∀ w ∈ flowClosedSquare M, flowGraphOffset D (Φ₀ w))
    (hedge : FlowRectangleEdges D M a b T δ J Φ₀ Φ)
    (hshadow : FlowShadowAt D η M a b T C Φ) (hphys : physicalReturn D f h k) :
    RealizedReturn D f h k η M a b T δ C J Φ₀ Φ := by
  obtain ⟨e, he⟩ := hshadow
  refine ⟨e, fun s => ((⌊(T + s) / η⌋₊ : ℤ) * h - J * k).toNat, ?_⟩
  intro s hs
  let m := ⌊(T + s) / η⌋₊
  let n := ((m : ℤ) * h - J * k).toNat
  obtain ⟨hm, htime⟩ := timing_bound hM hT hη hη' hs
  obtain ⟨hhol, hew⟩ := he s hs
  have data (w : ℂ) (hw : w ∈ flowSamplingSquare M a b) :
      let tEnd := w + (((m : ℝ) * η : ℝ) : ℂ) + e s w
      let wEnd := tEnd - (T : ℂ) + (δ : ℂ) * Complex.I
      ‖e s w‖ ≤ C * η ^ 2 * D.τ ∧
      D.lift^[m] (Φ w) = Φ tEnd ∧
      D.lift^[m] (Φ₀ w) = Φ₀ wEnd + (J : ℂ) ∧
      w ∈ flowClosedSquare (3 * M / 4) ∧ wEnd ∈ flowClosedSquare (3 * M / 4) ∧
      ‖wEnd - (w + (s : ℂ))‖ ≤ η + |δ| + C * η ^ 2 * D.τ ∧
      0 < n ∧ (n : ℤ) = (m : ℤ) * h - J * k ∧
      f^[n] (DiskSpec.sphereFinite (D.W (Φ₀ w))) = DiskSpec.sphereFinite (D.W (Φ₀ wEnd)) := by
    dsimp only
    obtain ⟨herror, horbit, htRe, htIm, hend⟩ := hew w hw
    let tEnd := w + (((m : ℝ) * η : ℝ) : ℂ) + e s w
    let wEnd := tEnd - (T : ℂ) + (δ : ℂ) * Complex.I
    obtain ⟨hwRe, hwIm, hr, hi⟩ := sampling_square_geometry hM hab hw
    have hleft := hedge.2.1 w hwRe hwIm
    have hright := hedge.2.2 tEnd htRe htIm
    have hlast : D.lift^[m] (Φ₀ w) = Φ₀ wEnd + (J : ℂ) := by
      rw [← hleft, hend, hright]
    have hnorm : ‖wEnd - (w + (s : ℂ))‖ ≤ η + |δ| + C * η ^ 2 * D.τ := by
      have hx : wEnd - (w + (s : ℂ)) =
          (((m : ℝ) * η - T - s : ℝ) : ℂ) + (δ : ℂ) * Complex.I + e s w := by
        dsimp [wEnd, tEnd]
        push_cast
        ring
      rw [hx]
      refine (norm_add_le _ _).trans (add_le_add ?_ herror)
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hI : ‖(δ : ℂ) * Complex.I‖ = |δ| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      rw [hI]
      exact add_le_add htime le_rfl
    have hclose : ‖wEnd - (w + (s : ℂ))‖ < 3 := hnorm.trans_lt (by linarith)
    have hb₀ : w ∈ flowClosedSquare (3 * M / 4) := ⟨by linarith, by linarith⟩
    have hb₁ : wEnd ∈ flowClosedSquare (3 * M / 4) := by
      have hreal := (Complex.abs_re_le_norm _).trans_lt hclose
      have himag := (Complex.abs_im_le_norm _).trans_lt hclose
      simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at hreal
      simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, add_zero] at himag
      rw [abs_lt] at hreal himag hr hi hs
      exact ⟨abs_le.mpr ⟨by linarith [hreal.1, hr.1, hs.1], by linarith [hreal.2, hr.2, hs.2]⟩,
        abs_le.mpr ⟨by linarith [himag.1, hi.1], by linarith [himag.2, hi.2]⟩⟩
    have hg₀ := hgraph w ⟨hb₀.1.trans (by linarith), hb₀.2.trans (by linarith)⟩
    have hg₁ := hgraph wEnd ⟨hb₁.1.trans (by linarith), hb₁.2.trans (by linarith)⟩
    refine ⟨herror, hend, hlast, hb₀, hb₁, hnorm,
      hphys m _ _ J hm hedge.1 ?_ hg₀ hg₁ hlast⟩
    intro l hl
    rw [← hleft, (horbit l hl).2.2]
    exact (horbit l hl).2.1.1
  have hc : flowPoint 0 ((a + b) / 2) ∈ flowSamplingSquare M a b := by
    change |(flowPoint 0 ((a + b) / 2)).re| < M / 200 ∧
      |(flowPoint 0 ((a + b) / 2)).im - (a + b) / 2| < M / 200
    have hp : 0 < M / 200 := by linarith
    simpa [RtFlowDataSpec.flowPoint, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] using hp
  have hn := (data _ hc).2.2.2.2.2.2
  refine ⟨hn.1, hn.2.1, hhol, ?_⟩
  intro w hw
  obtain ⟨he', htime', hlast, hb₀, hb₁, hnorm, _, _, hiter⟩ := data w hw
  exact ⟨he', htime', hlast, hb₀, hb₁, hnorm, hiter⟩

universe u

theorem realizeFlowReturn_conditional (shadow : FlowShadowSpec.flowShadow_type.{u}) :
    RtRealizeSpec.realizeFlowReturn_type.{u} := by
  intro ι l hl D f h k η M σ p inverse U hM hinput hbounds hana hext hinit hperiod hends
  obtain ⟨hstep, hphys⟩ := physicalReturn_eventually hinput
  obtain ⟨C, hC, hlim, _, a, b, hab, F, T, δ, hδ, hreturn⟩ :=
    shadow l D η M σ p inverse U hM hstep hbounds hana hext hinit hperiod hends
  have herror : Tendsto (fun i => C * η i ^ 2 * (D i).τ) l (𝓝 0) := by
    have ht := (hstep.2.pow 2).mul hlim
    simpa [mul_comm, mul_left_comm, mul_assoc] using ht
  refine ⟨C, hC, a, b, hab, F, T, δ, hδ, ?_, ?_⟩
  · have hh := (hstep.2.add hδ.abs).add herror
    simpa using hh
  · have hevent := hphys.and (hinit.and (hstep.1.and
        ((hstep.2.eventually_lt_const zero_lt_one).and
          ((hδ.abs.eventually_lt_const (by simp : |(0 : ℝ)| < 1)).and
            (herror.eventually_lt_const zero_lt_one)))))
    refine hreturn.mp (hevent.mono ?_)
    intro i hi hi'
    obtain ⟨hp, hchart, hη, hη', hδ', herr⟩ := hi
    obtain ⟨hcomplete, hlen, hfirst, J, Φ, hrectangle, hshadow⟩ := hi'
    refine ⟨hcomplete, hlen, hfirst, J, Φ, hrectangle,
      realize_at hM hη hη' ?_ herr hfirst.1 hfirst.2.1 ?_ hrectangle.2.2.2.2.2.2
        hshadow hp⟩
    · simpa using hδ'
    · intro w hw
      obtain ⟨_, _, _, _, _, _, _, hsq, _, _, _, _, _, hgraph⟩ := hchart.1
      exact (hgraph w (hsq hw)).2

end YeChenII

universe v8_closure_a93966b517ee56fe_u0
theorem _root_.«YeChenII».«realizeFlowReturn» : _root_.«YeChenII».«RtRealizeSpec».«realizeFlowReturn_type».{v8_closure_a93966b517ee56fe_u0} :=
  @_root_.«YeChenII».«realizeFlowReturn_conditional».{v8_closure_a93966b517ee56fe_u0} (@_root_.«YeChenII».«flowShadow».{v8_closure_a93966b517ee56fe_u0})
