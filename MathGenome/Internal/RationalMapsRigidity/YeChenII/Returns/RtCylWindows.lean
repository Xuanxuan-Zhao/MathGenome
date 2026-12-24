import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCylWindows
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtTrack
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtInterp
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtStraightGraph
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtLift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtCap
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtImprove
noncomputable section

open Filter Set Metric
open scoped Topology ContDiff

namespace YeChenII

open RtCylDataSpec RtTwoSpec RtTrackSpec RtInterpSpec RtStraightGraphSpec
  RtCapSpec RtImproveSpec RtCylWindowsSpec LimitSpec
open DiskSpec (finiteChart sphereFinite HolomorphicOn)

namespace RtCylWindows

open private prefixOnRadius holomorphicFinite from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtTrack
open private iterate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.UniRadius

private theorem weakTests {r : CylinderReturn} {T : CylinderTrajectory} {α τ : ℝ}
    (h : StoppedCylinderCurve r α τ T) (he : CylinderStopEndpoints r α τ T)
    {t : ℝ} (ht : t ∈ T.time.withEnds) :
    r.iterate r.k (T.w t) ∈ finiteChart.source ∧ T.d r t ≠ 0 ∧
    ‖T.d r t‖ ≤ α * r.radius (T.w t) ∧
    ‖deriv r.displacement (T.w t)‖ ≤ α ∧ CylinderStopLongReturnBound r τ (T.w t) := by
  have hl : T.time.lower ≤ (t : EReal) := ht.1
  have hu : (t : EReal) ≤ T.time.upper := ht.2
  rcases hl.lt_or_eq with hl | hl
  · rcases hu.lt_or_eq with hu | hu
    · obtain ⟨hf, hd, hr, _, hder, b, hb, hlong⟩ := h.2.1 t ⟨hl, hu⟩
      exact ⟨hf, hd, hr.le, hder.le, fun u hu =>
        ⟨(hlong u hu).1, (hlong u hu).2.trans hb.le⟩⟩
    · obtain ⟨_, hf, hd, _, hr, _, hder, hlong, _⟩ := he .upper t hu.symm
      exact ⟨hf, hd, hr, hder, hlong⟩
  · obtain ⟨_, hf, hd, _, hr, _, hder, hlong, _⟩ := he .lower t hl
    exact ⟨hf, hd, hr, hder, hlong⟩

private theorem normalizedDisplacement_differentiable
    {r : CylinderReturn} {T : CylinderTrajectory} {t : ℝ}
    (hf : ∀ u ∈ closedBall (0 : ℂ) 100,
      r.iterate r.k (T.w t + T.d r t * u) ∈ finiteChart.source) :
    DifferentiableOn ℂ (velocityAt r T t) (ball 0 100) := by
  intro u hu
  have hg := holomorphicFinite r r.k _ (hf u (ball_subset_closedBall hu))
  exact ((((hg.sub differentiableAt_id).comp u
    ((differentiableAt_const (T.w t)).add
      ((differentiableAt_const (T.d r t)).mul differentiableAt_id))).div_const
      (T.d r t))).differentiableWithinAt

private theorem velocityBound {r : CylinderReturn} {T : CylinderTrajectory} (K b : ℝ)
    (hD : ∀ w : ℂ, r.displacement w ≠ 0 →
      ‖r.displacement w‖ ≤ b * r.radius w → ‖deriv r.displacement w‖ ≤ b →
      ∀ u ∈ closedBall (0 : ℂ) 100,
        r.iterate r.k (w + r.displacement w * u) ∈ finiteChart.source ∧
        ‖normalizedDisplacement r w u - 1‖ ≤ K * b ∧
        ‖deriv (normalizedDisplacement r w) u‖ ≤ K * b)
    (hw : ∀ t ∈ T.time.withEnds, T.d r t ≠ 0 ∧
        ‖T.d r t‖ ≤ b * r.radius (T.w t) ∧ ‖deriv r.displacement (T.w t)‖ ≤ b) :
    NormalizedCylinderVelocity r T (K * b) := by
  intro t ht
  obtain ⟨hd, hr, hder⟩ := hw t ht
  have hh := hD (T.w t) hd hr hder
  exact ⟨hd, normalizedDisplacement_differentiable (fun u hu => (hh u hu).1), hh⟩

private theorem existsCutoff : ∃ χ, InterpolationCutoff χ := by
  refine ⟨fun x : ℝ => Real.smoothTransition (2 * x - 1 / 2), ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)
  · exact fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · exact fun x hx => Real.smoothTransition.zero_of_nonpos (by linarith)
  · exact fun x hx => Real.smoothTransition.one_of_one_le (by linarith)

private theorem interpolationInput {r : CylinderReturn} {T : CylinderTrajectory}
    {α τ e η : ℝ} {χ : ℝ → ℝ} {Ψ J : ℂ → ℂ}
    (h : StoppedCylinderCurve r α τ T) (he : CylinderStopEndpoints r α τ T)
    (hΨ : ComplexCylinderFlow r T Ψ e)
    (hJ : CylinderInterpolation r T χ Ψ J η) :
    StraightGraphInput r T J η := by
  have hdom : interpolationRectangle T = interpolationDomain T := by
    ext z
    rfl
  rw [StraightGraphInput, hdom]
  refine ⟨h.1, fun t ht => ⟨(weakTests h he ht).1, (weakTests h he ht).2.1⟩,
    hJ.1, ?_, ?_, hJ.2.2.1, ?_⟩
  · intro z hz
    have hh := (hJ.2.2.2.1 z hz)
    exact ⟨norm_pos_iff.mp ((norm_nonneg _).trans_lt hh.1), hh.2.1⟩
  · intro z hz hz'
    simp [interpolationDilatation, ((hJ.2.2.2.1 z hz).2.2 hz').2]
  · intro t ht
    have hit : RtInterpSpec.imaginaryTime t ∈ interpolationDomain T := by
      have hh : (RtInterpSpec.imaginaryTime t).im = t ∧ (RtInterpSpec.imaginaryTime t).re = 0 := by
        simp [RtInterpSpec.imaginaryTime, Complex.mul_im, Complex.mul_re]
      exact ⟨⟨by rw [hh.1]; exact ht.1.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith)),
        by rw [hh.1]; exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le ht.2⟩,
        by rw [hh.2]; norm_num, by rw [hh.2]; norm_num⟩
    have hre : |(RtInterpSpec.imaginaryTime t).re| < 1 / 4 := by
      norm_num [RtInterpSpec.imaginaryTime, Complex.mul_re]
    refine ⟨(((hJ.2.2.2.1 _ hit).2.2 hre).1).trans (hΨ.2 t ht).1, ?_⟩
    intro v hv
    have hv' := hJ.2.2.2.2 t ht v hv
    refine ⟨hv'.1, ?_⟩
    let j : ℂ → ℂ := fun u => (J (RtInterpSpec.imaginaryTime t + u) - T.w t) / T.d r t
    change ‖fderiv ℝ (j - id) v‖ ≤ η
    have hj : DifferentiableAt ℝ j v := by
      have hsub : RtInterpSpec.imaginaryTime t + v ∈ interpolationDomain T := by
        have hvn : ‖v‖ ≤ 14 := mem_closedBall_zero_iff.mp hv
        have hvr := Complex.abs_re_le_norm v
        have hvi := Complex.abs_im_le_norm v
        rw [abs_le] at hvr hvi
        have hr : (RtInterpSpec.imaginaryTime t + v).re = v.re := by
          simp [RtInterpSpec.imaginaryTime, Complex.mul_re]
        have hi : (RtInterpSpec.imaginaryTime t + v).im = t + v.im := by
          simp [RtInterpSpec.imaginaryTime, Complex.mul_im]
        exact ⟨⟨by rw [hi]; exact ht.1.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith)),
          by rw [hi]; exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le ht.2⟩,
          by rw [hr]; linarith, by rw [hr]; linarith⟩
      have hopen : IsOpen (interpolationDomain T) := by
        exact (isOpen_lt continuous_const
          (continuous_coe_real_ereal.comp (Complex.continuous_im.add continuous_const))).inter
          (isOpen_lt
            (continuous_coe_real_ereal.comp (Complex.continuous_im.sub continuous_const))
            continuous_const) |>.inter
          ((isOpen_lt continuous_const Complex.continuous_re).inter
            (isOpen_lt Complex.continuous_re continuous_const))
      have hdiff := (hJ.1.differentiableOn (by simp) _ hsub).differentiableAt
        (hopen.mem_nhds hsub)
      unfold j
      exact (hdiff.comp v ((differentiableAt_const _).add differentiableAt_id)).sub_const _
        |>.mul_const ((T.d r t)⁻¹)
    rw [fderiv_sub hj differentiableAt_id, fderiv_id]
    exact hv'.2

private theorem weakTestsAtHeight {r : CylinderReturn} {C : CylinderData} {α : ℝ}
    (hg : CylinderGraph r C)
    (h : StoppedCylinderCurve r α C.τ C.trajectory)
    (he : CylinderStopEndpoints r α C.τ C.trajectory) {y : ℝ}
    (hy : y ∈ C.heights.withEnds) :
    ‖C.step r y‖ ≤ α * r.radius (C.center y) ∧
    ‖deriv r.displacement (C.center y)‖ ≤ α ∧
    CylinderStopLongReturnBound r C.τ (C.center y) := by
  obtain ⟨_, _, _, _, _, _, _, _, hb, hi, _, _, hc⟩ := hg
  obtain ⟨t, ht, rfl⟩ := hb.surjOn hy
  have hty := hb.mapsTo ht
  unfold CylinderData.step
  rw [(hc _ hty).1, hi.1 ht]
  exact (weakTests h he ht).2.2


private theorem windowGraph (E : ℝ) (hE : 0 < E) :
    ∃ e > (0 : ℝ), ∀ (r : CylinderReturn) (T : CylinderTrajectory) (α τ : ℝ),
      StoppedCylinderCurve r α τ T → CylinderStopEndpoints r α τ T →
      NormalizedCylinderVelocity r T e →
      ∃ C : CylinderData,
        C.trajectory = T ∧ C.τ = τ ∧ CylinderGraph r C ∧ FixedCylinderWindows r C E ∧
        (∀ y ∈ C.heights.withEnds, |derivWithin C.x₀ C.heights.withEnds y| ≤ E) ∧
        (∀ t ∈ T.time.withEnds,
          |derivWithin C.heightAtTime T.time.withEnds t - 1| ≤ E) ∧
        ∀ s : CylinderEnd, (C.heights.infinite s ↔ T.time.infinite s) ∧
          ∀ e : ℝ, T.time.endpoint s = (e : EReal) →
            C.heights.endpoint s = (C.heightAtTime e : EReal) := by
  obtain ⟨χ, hχ⟩ := existsCutoff
  obtain ⟨K₀, hK₀, d₁, hd₁, hf⟩ := complexCylinderFlow
  let K := max K₀ 1
  have hK : 0 < K := hK₀.trans_le (le_max_left _ _)
  obtain ⟨L, hL, d₂, hd₂, hj⟩ := cylinderInterpolation χ hχ
  obtain ⟨d₃, hd₃, hg⟩ := cylinder_straight_graph E hE
  let e := min (d₁ / 2) (min (d₂ / (2 * K)) (d₃ / (2 * L * K)))
  have he : 0 < e := by
    dsimp [e]
    exact lt_min (by positivity) (lt_min (by positivity) (by have := hd₃.1; positivity))
  have heb₁ : e ≤ d₁ / 2 := min_le_left _ _
  have heb₂ : e ≤ d₂ / (2 * K) := (min_le_right _ _).trans (min_le_left _ _)
  have heb₃ : e ≤ d₃ / (2 * L * K) := (min_le_right _ _).trans (min_le_right _ _)
  have heK : 0 < K * e := mul_pos hK he
  refine ⟨e, he, ?_⟩
  intro r T α τ hT hEnd hV
  obtain ⟨Ψ, hΨ₀⟩ := hf r T α τ e he (by linarith) hT hEnd hV
  have hΨ : ComplexCylinderFlow r T Ψ (K * e) := by
    refine ⟨hΨ₀.1, fun t ht => ⟨(hΨ₀.2 t ht).1, ?_⟩⟩
    intro v hv
    have hmono := mul_le_mul_of_nonneg_right (le_max_left K₀ (1 : ℝ)) he.le
    exact ⟨((hΨ₀.2 t ht).2 v hv).1.trans hmono, ((hΨ₀.2 t ht).2 v hv).2.trans hmono⟩
  have hV' : NormalizedCylinderVelocity r T (K * e) := by
    intro t ht
    obtain ⟨hd, hf', hv⟩ := hV t ht
    refine ⟨hd, hf', fun u hu => ?_⟩
    obtain ⟨hfin, hval, hder⟩ := hv u hu
    have hmono : e ≤ K * e := by
      simpa using mul_le_mul_of_nonneg_right (le_max_right K₀ (1 : ℝ)) he.le
    exact ⟨hfin, hval.trans hmono, hder.trans hmono⟩
  have hb₂ := (le_div_iff₀ (by positivity : 0 < 2 * K)).mp heb₂
  obtain ⟨J, hJ⟩ := hj r T α τ (K * e) heK (by linarith) hT hEnd hV' Ψ hΨ
  have hb₃ := (le_div_iff₀ (by positivity : 0 < 2 * L * K)).mp heb₃
  have h₃ : L * (K * e) ≤ d₃ := by nlinarith [hd₃.1]
  obtain ⟨μ, β, H, C, _, _, _, _, _, _, _, hCT, hCτ, hCG, hH, hEnds, hX, _, _, _, hW⟩ :=
    hg r T J (L * (K * e)) τ (mul_nonneg hL.le heK.le) h₃ (interpolationInput hT hEnd hΨ hJ)
  exact ⟨C, hCT, hCτ, hCG, hW, hX, fun t ht => (hH t ht).2.2, hEnds⟩


private theorem slowLongReturn {ι : Type} (l : Filter ι) (index : ι → ℕ)
    (hi : Tendsto index l atTop) (r : ι → CylinderReturn) (θ : ι → ℝ)
    (hr : TwoReturnInput l r) (hθ : ∀ᶠ i in l, 0 < θ i) (hlim : Tendsto θ l (𝓝 0)) :
    ∃ (m : ℝ → ℝ) (τ : ι → ℝ),
      (∀ s : ℝ, 0 < s → s < 1 / 100 → IsCapBound s (m s)) ∧
      (∀ i, 0 < τ i ∧ τ i < 1 / 100) ∧ SlowLongReturn l r τ ∧
      ScaleIsLittleO l θ (m ∘ τ) := by
  obtain ⟨m, hm⟩ := capBounds
  let d := fun i => returnStep (r i).affineMap.map.val (r i).k (r i).p
  let M := fun i => normalizedReturn (r i).affineMap.map.val (r i).h (r i).p (d i)
  let U := fun i => normalizedReturnDomain (r i).affineMap.map.val (r i).h (r i).p (d i)
  have hM : TendstoLocallyUniformlyOn l dist U M univ id := hr.1
  have hhol (i : ι) : HolomorphicOn (U i) (M i) := by
    let v : ℂ → ℂ := fun u => (r i).p + d i * u
    have hv : Continuous v := by fun_prop
    have hf : ∀ u ∈ U i, DifferentiableAt ℂ (M i) u := by
      intro u hu
      have hg := holomorphicFinite (r i) (r i).h (v u) hu.2
      exact ((hg.comp u (by fun_prop : DifferentiableAt ℂ v u)).sub_const _).div_const _
    refine ⟨?_, hf⟩
    by_cases hd : d i = 0
    · have he : U i = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => hu.1 hd
      rw [he]
      exact isOpen_empty
    · have he : U i = (fun u => (r i).iterate (r i).h (v u)) ⁻¹' finiteChart.source :=
        Set.ext fun _ => ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩
      rw [he]
      apply D12Complex.finiteChart_homeomorph.1.preimage
      have hcont : Continuous ((r i).affineMap.map.val^[(r i).h]) := by
        let F := RatdefsSpec.ratIterate (r i).affineMap.map (r i).h
        exact continuous_iff_continuousAt.mpr fun x =>
          (((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ F).mp
            (iterate_holomorphic (r i).affineMap.map (r i).h)).2 x (mem_univ x)).1
      exact hcont.comp (D12Complex.continuous_sphereFinite.comp hv)
  obtain ⟨τ, hτ, hτlim, hθτ, hsmall⟩ :=
    slowParameter l index hi θ M U hθ hlim hhol hM m hm
  refine ⟨m, τ, hm, hτ, ⟨hτlim, .of_forall fun i => (hτ i).1, ?_⟩, hθτ⟩
  intro R ε hε
  let R' := max 1 R
  have hR' : 0 < R' := zero_lt_one.trans_le (le_max_left _ _)
  have hconv := hM.2 (closedBall 0 R') (isCompact_closedBall _ _) (subset_univ _) 1 zero_lt_one
  have hbound := (hsmall R' hR').2.def hε
  filter_upwards [hconv, hbound] with i hi hb u hu
  have hsub := closedBall_subset_closedBall (le_max_right 1 R) hu
  have hle : ‖M i u - u‖ ≤ diskError (M i) R' := by
    exact le_csSup ⟨1, by
      rintro _ ⟨z, hz, rfl⟩
      simpa [dist_eq_norm] using (hi z hz).le⟩ (mem_image_of_mem _ hsub)
  exact hle.trans ((le_abs_self _).trans (by
    simpa [Real.norm_eq_abs, abs_of_pos (hτ i).1] using hb))

private theorem existsDiagonal {ι : Type} {l : Filter ι} {index : ι → ℕ}
    (hi : Tendsto index l atTop) {P : ι → ℕ → Prop}
    (hP : ∀ n, ∀ᶠ i in l, P i n) :
    ∃ d : ι → ℕ, Tendsto d l atTop ∧ ∀ᶠ i in l, P i (d i) := by
  classical
  let A (i : ι) := (Finset.range (index i + 1)).filter fun n => n = 0 ∨ P i n
  have hA (i : ι) : (A i).Nonempty := ⟨0, by simp [A]⟩
  let d (i : ι) := (A i).max' (hA i)
  have hd : Tendsto d l atTop := tendsto_atTop.2 fun n => by
    filter_upwards [hi.eventually (eventually_ge_atTop n), hP n] with i hi hn
    exact (A i).le_max' n (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), Or.inr hn⟩)
  refine ⟨d, hd, ?_⟩
  filter_upwards [hd.eventually (eventually_ge_atTop 1)] with i hi
  exact (Finset.mem_filter.mp ((A i).max'_mem (hA i))).2.resolve_left (Nat.ne_of_gt (show 0 < d i from hi))


open private cylinderInterval_uniqueDiff from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtStraightGraph

private theorem graphCenters {r : CylinderReturn} {C : CylinderData}
    (hg : CylinderGraph r C) :
    (∀ y ∈ C.heights.withEnds, C.timeAtHeight y ∈ C.trajectory.time.withEnds ∧
      C.center y = C.trajectory.w (C.timeAtHeight y) ∧ C.step r y ≠ 0) ∧
    (∀ t ∈ C.trajectory.time.withEnds, C.heightAtTime t ∈ C.heights.withEnds ∧
      C.center (C.heightAtTime t) = C.trajectory.w t) := by
  obtain ⟨_, _, _, _, _, _, _, _, hb, hi, _, _, hc⟩ := hg
  constructor
  · intro y hy
    obtain ⟨t, ht, rfl⟩ := hb.surjOn hy
    rw [hi.1 ht]
    exact ⟨ht, by simpa [hi.1 ht] using (hc _ (hb.mapsTo ht)).1,
      (hc _ (hb.mapsTo ht)).2.2⟩
  · intro t ht
    refine ⟨hb.mapsTo ht, ?_⟩
    rw [(hc _ (hb.mapsTo ht)).1, hi.1 ht]

private theorem intervalError {J : CylinderInterval} {g : ℝ → ℝ} {a E : ℝ}
    (h₀ : 0 ∈ J.interior) (hg : ContDiffOn ℝ 1 g J.withEnds) (hg₀ : g 0 = 0)
    (hder : ∀ t ∈ J.withEnds, |derivWithin g J.withEnds t - a| ≤ E) :
    ∀ t ∈ J.withEnds, |g t - a * t| ≤ E * |t| := by
  have hc : Convex ℝ J.withEnds := by
    apply convex_iff_ordConnected.mpr
    constructor
    intro x hx z hz y hy
    exact ⟨hx.1.trans (EReal.coe_le_coe hy.1), (EReal.coe_le_coe hy.2).trans hz.2⟩
  let f : ℝ → ℝ := fun t => g t - a * t
  have hf (x : ℝ) (hx : x ∈ J.withEnds) :
      HasDerivWithinAt f (derivWithin g J.withEnds x - a) J.withEnds x := by
    have ha : HasDerivAt (fun t : ℝ => a * t) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    exact ((hg.differentiableOn (by norm_num) x hx).hasDerivWithinAt.sub ha.hasDerivWithinAt)
  intro t ht
  have hz : (0 : ℝ) ∈ J.withEnds := ⟨h₀.1.le, h₀.2.le⟩
  have he := hc.norm_image_sub_le_of_norm_hasDerivWithin_le hf
    (fun x hx => by rw [Real.norm_eq_abs]; exact hder x hx) hz ht
  simpa [f, hg₀, Real.norm_eq_abs] using he

private theorem heightError {r : CylinderReturn} {C : CylinderData} {E : ℝ}
    (hg : CylinderGraph r C)
    (hh : ∀ t ∈ C.trajectory.time.withEnds,
      |derivWithin C.heightAtTime C.trajectory.time.withEnds t - 1| ≤ E) :
    ∀ t ∈ C.trajectory.time.withEnds, |C.heightAtTime t - t| ≤ E * |t| := by
  have h := intervalError hg.1.1 hg.2.2.2.2.2.1 hg.2.2.2.2.1 hh
  simpa only [one_mul] using h

private theorem graphError {r : CylinderReturn} {C : CylinderData} {E : ℝ}
    (hg : CylinderGraph r C)
    (hx : ∀ y ∈ C.heights.withEnds, |derivWithin C.x₀ C.heights.withEnds y| ≤ E) :
    ∀ y ∈ C.heights.withEnds, |C.x₀ y| ≤ E * |y| := by
  have hh : ContDiffOn ℝ 1 C.x₀ C.heights.withEnds := hg.2.2.2.1.of_le (by simp)
  have h := intervalError hg.2.1 hh hg.2.2.1 (a := 0) (by simpa using hx)
  simpa only [zero_mul, sub_zero] using h

private theorem heightsContain {r : CylinderReturn} {C : CylinderData} {E B : ℝ}
    (hg : CylinderGraph r C)
    (hh : ∀ t ∈ C.trajectory.time.withEnds,
      |derivWithin C.heightAtTime C.trajectory.time.withEnds t - 1| ≤ E)
    (hE : E ≤ 1 / 4) (hB : 0 < B)
    (ht : Icc (-(2 * B)) (2 * B) ⊆ C.trajectory.time.interior) :
    Icc (-B) B ⊆ C.heights.interior := by
  have hleft := ht (left_mem_Icc.mpr (by linarith))
  have hright := ht (right_mem_Icc.mpr (by linarith))
  have hh₁ := heightError hg hh _ ⟨hleft.1.le, hleft.2.le⟩
  have hh₂ := heightError hg hh _ ⟨hright.1.le, hright.2.le⟩
  rw [abs_neg, abs_of_pos (show 0 < 2 * B by linarith), abs_le] at hh₁
  rw [abs_of_pos (show 0 < 2 * B by linarith), abs_le] at hh₂
  have hl : C.heightAtTime (-(2 * B)) ≤ -B := by nlinarith [hh₁.2]
  have hu : B ≤ C.heightAtTime (2 * B) := by nlinarith [hh₂.1]
  have hm := hg.2.2.2.2.2.2.2.1.mapsTo
  intro y hy
  exact ⟨(hm hleft).1.trans_le (EReal.coe_le_coe (hl.trans hy.1)),
    (EReal.coe_le_coe (hy.2.trans hu)).trans_lt (hm hright).2⟩


private theorem translate_mem_ball {C : CylinderData} {y R : ℝ} {u : ℂ}
    (hu : u ∈ ball (0 : ℂ) R) : C.graph y + u ∈ ball (C.graph y) R := by
  simpa [mem_ball, dist_eq_norm] using hu

private theorem windowCapTriple {r : CylinderReturn} {C : CylinderData} {y E : ℝ}
    (hτ' : C.τ < 1 / 100) (hg : CylinderGraph r C)
    (hw : FixedCylinderWindows r C E) (hE₀ : E ≤ 1 / 4)
    (hl : CylinderLiftOnStrip C) (heq : CylinderLiftEquations r C)
    (hy : y ∈ C.heights.withEnds)
    (hrad : 200 * ‖C.step r y‖ ≤ r.radius (C.center y))
    (hstop : CylinderStopLongReturnBound r C.τ (C.center y))
    (hsat : ∃ u ∈ closedBall (0 : ℂ) 100,
      ‖r.finiteIterate r.h (C.chart r y u) - C.chart r y u‖ = C.τ * ‖C.step r y‖) :
    ∃ P ∈ family C.τ, ∀ u ∈ D 3, value P.2.2 u = C.Δ (C.graph y + u) := by
  let d := C.step r y
  let A := C.chart r y
  let M : ℂ → ℂ := fun u => C.inverseChart r y (r.finiteIterate r.h (A u))
  let U : ℂ → ℂ := fun u => C.inverseChart r y (C.W (C.graph y + u))
  let B : ℂ → ℂ := fun u => C.Δ (C.graph y + u)
  have hd : d ≠ 0 := (hg.2.2.2.2.2.2.2.2.2.2.2.2 y hy).2.2
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hr : 0 < r.radius (C.center y) := (by positivity : 0 < 200 * ‖d‖).trans_le hrad
  obtain ⟨_, hF⟩ := prefixOnRadius r (C.center y) hr r.h le_rfl
  have hA : MapsTo A (D 200) (ball (C.center y) (r.radius (C.center y))) := by
    intro u hu
    have hnu := mem_ball_zero_iff.mp hu
    have h : ‖d‖ * ‖u‖ < 200 * ‖d‖ := by
      simpa [mul_comm] using mul_lt_mul_of_pos_right hnu hdn
    rw [mem_ball, dist_eq_norm]
    change ‖C.center y + d * u - C.center y‖ < _
    rw [add_sub_cancel_left, norm_mul]
    exact h.trans_le hrad
  have hM : DiskSpec.UnivalentOn (D 200) M := by
    refine ⟨⟨isOpen_ball, fun u hu => ?_⟩, ?_⟩
    · have hfa := hF.1.2 _ (hA hu)
      exact ((hfa.comp u (by unfold A CylinderData.chart; fun_prop)).sub_const _).div_const _
    · intro u hu v hv huv
      have he := hF.2 (hA hu) (hA hv) (by
        have h := congrArg (fun z : ℂ => C.center y + d * z) huv
        simpa [M, CylinderData.inverseChart, d, hd, mul_comm d,
          div_mul_cancel₀] using h)
      exact mul_left_cancel₀ hd (add_left_cancel he)
  have hout : ∀ u ∈ D 6, C.graph y + u ∈ C.windowDomain := fun u hu =>
    (hw.1.2 y hy).1
      (closedBall_subset_closedBall (by norm_num : (6 : ℝ) ≤ 10)
        (ball_subset_closedBall (translate_mem_ball hu)))
  have hU : HolomorphicOn (D 6) U := by
    exact ⟨isOpen_ball, fun u hu =>
      ((((hw.1.1.2 _ (hout u hu)).comp u (by fun_prop)).sub_const _).div_const _)⟩
  have hBd : ∀ u ∈ D 3, C.graph y + u ∈ C.heights.strip 4 := by
    intro u hu
    exact (heq.2 y hy _ (ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4)
      (translate_mem_ball hu))).1
  have hB : HolomorphicOn (D 3) B := by
    refine ⟨isOpen_ball, fun u hu => ?_⟩
    have h : C.lift - id = C.Δ := by ext z; simp [CylinderData.lift]
    rw [show B = C.Δ ∘ (C.graph y + ·) from rfl, ← h]
    exact ((hl.1.2 _ (hBd u hu)).sub differentiableAt_id).comp u (by fun_prop)
  have hMformula (u : ℂ) : M u - u = (r.finiteIterate r.h (A u) - A u) / d := by
    unfold M A CylinderData.chart CylinderData.inverseChart d
    field_simp [show C.step r y ≠ 0 from hd]
    ring
  have hval (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) 100) : ‖M u - u‖ ≤ C.τ := by
    rw [hMformula, norm_div, div_le_iff₀ hdn]
    exact (hstop u hu).2
  obtain ⟨u₀, hu₀, hsat₀⟩ := hsat
  have hsat' : ‖M u₀ - u₀‖ = C.τ := by
    rw [hMformula, norm_div, hsat₀, mul_div_cancel_right₀ _ hdn.ne']
  have hUder (u : ℂ) (hu : u ∈ D 6) : ‖deriv U u - 1‖ ≤ 1 / 4 := by
    have hchain : HasDerivAt (fun v : ℂ => C.graph y + v) 1 u := by
      simpa using (hasDerivAt_id u).const_add (C.graph y)
    have hder := (((hw.1.1.2 _ (hout u hu)).hasDerivAt.comp u hchain).sub_const
      (C.center y)).div_const d
    rw [mul_one] at hder
    rw [show deriv U u = _ from hder.deriv]
    exact (hw.2.2.1 y hy u
      (closedBall_subset_closedBall (by norm_num : (6 : ℝ) ≤ 10) (ball_subset_closedBall hu))).trans hE₀
  have hBbound (u : ℂ) (hu : u ∈ D 3) : ‖B u‖ ≤ 2 * C.τ :=
    hl.2.2 _ (hBd u hu)
  have hcomp (u : ℂ) (hu : u ∈ D 3) : M (U u) = U (u + B u) := by
    have hAu : A (U u) = C.W (C.graph y + u) := by
      unfold A U CylinderData.chart CylinderData.inverseChart
      field_simp [show C.step r y ≠ 0 from hd]
      ring
    have h := (heq.2 y hy _ (ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4)
      (translate_mem_ball hu))).2.2.2.1
    have he : C.lift (C.graph y + u) = C.graph y + (u + B u) := by
      unfold CylinderData.lift B
      ring
    rw [he] at h
    unfold M
    rw [hAu]
    simp [CylinderReturn.finiteIterate, h, U, DiskSpec.finiteChart, D12Complex.finiteChart,
      DiskSpec.sphereFinite]
  let P : Triple :=
    (⟨M ∘ Subtype.val, (show ContinuousOn _ _ from fun z hz => (hM.1.2 z hz).continuousAt.continuousWithinAt).domRestrict⟩,
      ⟨U ∘ Subtype.val, (show ContinuousOn _ _ from fun z hz => (hU.2 z hz).continuousAt.continuousWithinAt).domRestrict⟩,
      ⟨B ∘ Subtype.val, (show ContinuousOn _ _ from fun z hz => (hB.2 z hz).continuousAt.continuousWithinAt).domRestrict⟩)
  have eM : EqOn (value P.1) M (D 200) := fun u hu => by rw [value, dite_eq_left hu]; rfl
  have eU : EqOn (value P.2.1) U (D 6) := fun u hu => by rw [value, dite_eq_left hu]; rfl
  have eB : EqOn (value P.2.2) B (D 3) := fun u hu => by rw [value, dite_eq_left hu]; rfl
  have diffEq {a : ℝ} {f g : ℂ → ℂ} (h : EqOn f g (D a)) {z : ℂ} (hz : z ∈ D a) :
      f =ᶠ[𝓝 z] g := (eventually_of_mem (isOpen_ball.mem_nhds hz) h)
  have h100 : closedBall (0 : ℂ) 100 ⊆ D 200 := closedBall_subset_ball (by norm_num)
  refine ⟨P, ?_, eB⟩
  refine ⟨⟨⟨isOpen_ball, fun z hz => (hM.1.2 z hz).congr_of_eventuallyEq (diffEq eM hz)⟩,
    fun u hu v hv h => hM.2 hu hv (by simpa only [eM hu, eM hv] using h)⟩,
    fun z hz => (eM (h100 hz)).symm ▸ hval z hz,
    ⟨u₀, hu₀, (eM (h100 hu₀)).symm ▸ hsat'⟩, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨isOpen_ball, fun z hz => (hU.2 z hz).congr_of_eventuallyEq (diffEq eU hz)⟩
  · rw [eU (mem_ball_self (by norm_num : (0 : ℝ) < 6))]
    simp [U, CylinderData.center, CylinderData.inverseChart]
  · intro z hz
    rw [(diffEq eU hz).deriv_eq]
    exact hUder z hz
  · exact ⟨isOpen_ball, fun z hz => (hB.2 z hz).congr_of_eventuallyEq (diffEq eB hz)⟩
  · intro z hz
    rw [eB hz]
    exact hBbound z hz
  · intro z hz
    have hzu : z ∈ D 6 := ball_subset_ball (by norm_num : (3 : ℝ) ≤ 6) hz
    have hnorm := mem_ball_zero_iff.mp hz
    have hUZ : U z ∈ D 200 := by
      apply mem_ball_zero_iff.mpr
      have hV := hw.2.1 y hy z
        (closedBall_subset_closedBall (by norm_num : (3 : ℝ) ≤ 10) (ball_subset_closedBall hz))
      have h := norm_add_le (U z - z) z
      rw [sub_add_cancel] at h
      change ‖U z - z‖ ≤ E at hV
      linarith
    have hsum : z + B z ∈ D 6 := by
      exact mem_ball_zero_iff.mpr ((norm_add_le _ _).trans_lt (by linarith [hBbound z hz]))
    rw [eB hz, eU hzu, eM hUZ, eU hsum]
    exact hcomp z hz


private def capOffset (s : CylinderEnd) (e y : ℝ) : Prop :=
  (match s with | .lower => y - e | .upper => e - y) ∈ Icc (1 : ℝ) 2

private theorem finiteCap {C : CylinderData} {m : ℝ} {s : CylinderEnd} {e : ℝ}
    (hcap : IsCapBound C.τ m) (hstrip : CylinderLiftOnStrip C)
    (hspan : Icc (-3 : ℝ) 3 ⊆ C.heights.interior)
    (hend : C.heights.endpoint s = (e : EReal))
    {P : Triple} (hP : P ∈ family C.τ)
    (hB : ∀ u ∈ D 3, value P.2.2 u = C.Δ (C.graph e + u)) :
    ∃ y ∈ C.heights.interior,
      capOffset s e y ∧
      ∀ x : ℝ, m ≤ ‖C.Δ ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
  let b := match s with
    | .lower => true
    | .upper => false
  obtain ⟨t, ht, h⟩ := hcap.2.2 P hP b
  let v : ℝ := if b then t else -t
  let y := e + v
  have hlow := (hspan (left_mem_Icc.mpr (by norm_num))).1
  have hupp := (hspan (right_mem_Icc.mpr (by norm_num))).2
  have hy : y ∈ C.heights.interior := by
    rcases ht with ⟨ht₁, ht₂⟩
    cases s with
    | lower =>
      change C.heights.lower = (e : EReal) at hend
      have he : e < -3 := EReal.coe_lt_coe_iff.mp (hend ▸ hlow)
      change C.heights.lower < (y : EReal) ∧ (y : EReal) < C.heights.upper
      rw [hend]
      refine ⟨EReal.coe_lt_coe_iff.mpr ?_, (EReal.coe_lt_coe_iff.mpr ?_).trans hupp⟩ <;>
        dsimp [y, v, b] <;> linarith
    | upper =>
      change C.heights.upper = (e : EReal) at hend
      have he : 3 < e := EReal.coe_lt_coe_iff.mp (hend ▸ hupp)
      change C.heights.lower < (y : EReal) ∧ (y : EReal) < C.heights.upper
      rw [hend]
      refine ⟨hlow.trans (EReal.coe_lt_coe_iff.mpr ?_), EReal.coe_lt_coe_iff.mpr ?_⟩ <;>
        dsimp [y, v, b] <;> linarith
  refine ⟨y, hy, ?_, ?_⟩
  · cases s with
    | lower => simpa [capOffset, y, v, b] using ht
    | upper => simpa [capOffset, y, v, b] using ht
  · let line : ℝ → ℂ := fun x => C.Δ ((x : ℂ) + (y : ℂ) * Complex.I)
    have hp : Function.Periodic line 1 := by
      intro x
      have hz : ((x : ℂ) + (y : ℂ) * Complex.I) ∈ C.heights.strip 4 := by
        have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by
          simp [Complex.mul_im]
        exact ⟨by rw [him]; exact hy.1.trans (EReal.coe_lt_coe_iff.mpr (by linarith)),
          by rw [him]; exact (EReal.coe_lt_coe_iff.mpr (by linarith)).trans hy.2⟩
      have hp₀ := hstrip.2.1 _ hz
      convert hp₀ using 2
      push_cast
      ring
    intro x
    let a := x - C.x₀ e
    have ha : Int.fract a ∈ Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hD : linePoint b (Int.fract a) t ∈ D 3 := by
      apply mem_ball_zero_iff.mpr
      have hvnorm : ‖(if b then (t : ℂ) else (-t : ℂ)) * Complex.I‖ ≤ 2 := by
        rw [norm_mul, Complex.norm_I, mul_one]
        cases b <;> simpa [abs_of_nonneg (zero_le_one.trans ht.1)] using ht.2
      have hh := norm_add_le ((Int.fract a : ℝ) : ℂ)
        ((if b then (t : ℂ) else (-t : ℂ)) * Complex.I)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1] at hh
      change ‖linePoint b (Int.fract a) t‖ ≤ _ at hh
      linarith [Int.fract_lt_one a]
    have hline : C.graph e + linePoint b (Int.fract a) t =
        ((x - (⌊a⌋ : ℝ) : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
      unfold CylinderData.graph linePoint
      dsimp [y, v]
      simp only [← Int.self_sub_floor]
      have ha' : (a : ℂ) = (x : ℂ) - (C.x₀ e : ℂ) := by simp [a]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> rw [ha'] <;> ring
    have hh := h (Int.fract a) ha
    rw [hB _ hD, hline] at hh
    change m ≤ ‖line (x - (⌊a⌋ : ℝ))‖ at hh
    rwa [show line (x - (⌊a⌋ : ℝ)) = line x by
      simpa using hp.sub_zsmul_eq (x := x) ⌊a⌋] at hh

private structure GraphStage (r : CylinderReturn) (T : CylinderTrajectory)
    (α τ E : ℝ) (C : CylinderData) : Prop where
  trajectory : C.trajectory = T
  tolerance : C.τ = τ
  stopped : StoppedWindowBounds r C α
  slope : ∀ y ∈ C.heights.withEnds, |derivWithin C.x₀ C.heights.withEnds y| ≤ E
  speed : ∀ t ∈ T.time.withEnds, |derivWithin C.heightAtTime T.time.withEnds t - 1| ≤ E
  windows : FixedCylinderWindows r C E
  endpoints : ∀ s : CylinderEnd, (C.heights.infinite s ↔ T.time.infinite s) ∧
    ∀ e : ℝ, T.time.endpoint s = (e : EReal) →
      C.heights.endpoint s = (C.heightAtTime e : EReal)

private theorem graphAtError {ι : Type} {l : Filter ι}
    {r : ι → CylinderReturn} {T : ι → CylinderTrajectory} {τ : ι → ℝ}
    {α E : ℝ} (hE : 0 < E) (hEα : E ≤ α) (hτ : ∀ i, 0 < τ i)
    (hT : ∀ᶠ i in l, StoppedCylinderCurve (r i) α (τ i) (T i) ∧
      CylinderStopEndpoints (r i) α (τ i) (T i))
    (hV : ∀ e > (0 : ℝ), ∀ᶠ i in l, NormalizedCylinderVelocity (r i) (T i) e) :
    ∀ᶠ i in l, ∃ C, GraphStage (r i) (T i) α (τ i) E C := by
  obtain ⟨e, he, hw⟩ := windowGraph E hE
  filter_upwards [hT, hV e he] with i hi hVi
  obtain ⟨C, hCT, hCτ, hCG, hW, hX, hH, hEnds⟩ :=
    hw _ _ _ _ hi.1 hi.2 hVi
  have hweak (y : ℝ) (hy : y ∈ C.heights.withEnds) := weakTestsAtHeight hCG (by simpa [hCT, hCτ] using hi.1)
    (by simpa [hCT, hCτ] using hi.2) hy
  have hW' : FixedCylinderWindows (r i) C α :=
    ⟨hW.1, fun y hy u hu => (hW.2.1 y hy u hu).trans hEα,
      fun y hy u hu => (hW.2.2.1 y hy u hu).trans hEα, hW.2.2.2⟩
  exact ⟨C, hCT, hCτ, ⟨by rw [hCτ]; exact hτ i, hCG, hW', hweak⟩, hX, hH, hW, hEnds⟩

private theorem selectEventually {ι β : Type} [Nonempty β] {l : Filter ι} {P : ι → β → Prop}
    (h : ∀ᶠ i in l, ∃ b, P i b) :
    ∃ b : ι → β, ∀ᶠ i in l, P i (b i) := by
  classical
  let b (i : ι) := if h : ∃ b, P i b then h.choose else Classical.arbitrary β
  exact ⟨b, h.mono fun i hi => by simpa only [b, dite_eq_left hi] using hi.choose_spec⟩

private instance : Nonempty CylinderData :=
  ⟨⟨⟨⟨⊥, ⊤⟩, 0⟩, ⟨⊥, ⊤⟩, 0, 0, 0, univ, 0, 0, 0, 0, 0⟩⟩

private theorem graphVelocity {ι : Type} {l : Filter ι}
    {r : ι → CylinderReturn} {T : ι → CylinderTrajectory} {C : ι → CylinderData}
    (hG : ∀ᶠ i in l, (C i).trajectory = T i ∧ CylinderGraph (r i) (C i))
    (hi : ImprovedCylinderBounds l r C) :
    ∀ e > (0 : ℝ), ∀ᶠ i in l, NormalizedCylinderVelocity (r i) (T i) e := by
  obtain ⟨K, b₀, hK, hb₀, hd⟩ := RtTrack.distortion
  intro e he
  let b := min (b₀ / 2) (e / K)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hb₁ : b < b₀ := (min_le_left _ _).trans_lt (by linarith)
  have hb₂ : K * b ≤ e := by
    have hh := (le_div_iff₀ hK).mp (min_le_right (b₀ / 2) (e / K))
    simpa [mul_comm] using hh
  filter_upwards [hG, hi.1 _ hb, hi.2 _ hb] with i hg hratio hder
  obtain ⟨hCT, hgraph⟩ := hg
  have hv := velocityBound (r := r i) (T := (C i).trajectory) K b
    (hd (r i) b · hb hb₁) (by
      intro t ht
      obtain ⟨hy, hyw⟩ := (graphCenters hgraph).2 t ht
      have hb' := hratio _ hy
      have hd' := hder _ hy
      have hn := ((graphCenters hgraph).1 _ hy).2.2
      unfold CylinderData.step at hb' hn
      rw [hyw] at hb' hd' hn
      exact ⟨hn, ((div_lt_iff₀ hb'.1).mp hb'.2).le, hd'.le⟩)
  rw [hCT] at hv
  intro t ht
  obtain ⟨hn, hf, h⟩ := hv t ht
  exact ⟨hn, hf, fun u hu =>
    ⟨(h u hu).1, (h u hu).2.1.trans hb₂, (h u hu).2.2.trans hb₂⟩⟩

private theorem firstVelocity {ι : Type} {l : Filter ι}
    {r : ι → CylinderReturn} {T : ι → CylinderTrajectory} {τ : ι → ℝ}
    {α K b₀ e : ℝ} (hα : 0 < α) (hα₀ : α < b₀) (hKe : K * α ≤ e)
    (hd : ∀ (r : CylinderReturn) (b : ℝ) (w : ℂ), 0 < b → b < b₀ →
      r.displacement w ≠ 0 → ‖r.displacement w‖ ≤ b * r.radius w →
      ‖deriv r.displacement w‖ ≤ b →
      ∀ u ∈ closedBall (0 : ℂ) 100,
        r.iterate r.k (w + r.displacement w * u) ∈ finiteChart.source ∧
        ‖normalizedDisplacement r w u - 1‖ ≤ K * b ∧
        ‖deriv (normalizedDisplacement r w) u‖ ≤ K * b)
    (hT : ∀ᶠ i in l, StoppedCylinderCurve (r i) α (τ i) (T i) ∧
      CylinderStopEndpoints (r i) α (τ i) (T i)) :
    ∀ᶠ i in l, NormalizedCylinderVelocity (r i) (T i) e := by
  filter_upwards [hT] with i hi
  have hf := velocityBound (r := r i) (T := T i) K α (hd (r i) α · hα hα₀)
    (fun t ht => let w := weakTests hi.1 hi.2 ht; ⟨w.2.1, w.2.2.1, w.2.2.2.1⟩)
  intro t ht
  obtain ⟨hn, hd, hv⟩ := hf t ht
  exact ⟨hn, hd, fun u hu => ⟨(hv u hu).1, (hv u hu).2.1.trans hKe, (hv u hu).2.2.trans hKe⟩⟩

private theorem boundedWindowValues {ι : Type} {l : Filter ι}
    {r : ι → CylinderReturn} {T : ι → CylinderTrajectory} {C : ι → CylinderData}
    (hT : TrackConvergence l r T)
    (hg : ∀ᶠ i in l, (C i).trajectory = T i ∧ CylinderGraph (r i) (C i))
    (hsmall : ∀ E > (0 : ℝ), ∀ᶠ i in l, FixedCylinderWindows (r i) (C i) E ∧
      (∀ y ∈ (C i).heights.withEnds, |derivWithin (C i).x₀ (C i).heights.withEnds y| ≤ E) ∧
      ∀ t ∈ (C i).trajectory.time.withEnds,
        |derivWithin (C i).heightAtTime (C i).trajectory.time.withEnds t - 1| ≤ E) :
    ∀ H ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in l,
      ∀ y ∈ (C i).heights.withEnds, |y| ≤ H → ∀ z ∈ closedBall ((C i).graph y) 9,
        ‖((C i).W z - (r i).p) / (r i).displacement (r i).p - z‖ < ε := by
  intro H hH ε hε
  let E := min (1 / 4) (ε / (2 * (12 + 3 * H)))
  have hE : 0 < E := lt_min (by norm_num) (by positivity)
  have hE₁ : E ≤ 1 / 4 := min_le_left _ _
  have herror : E * (12 + 3 * H) ≤ ε / 2 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * (12 + 3 * H))).mp
      (min_le_right (1 / 4 : ℝ) (ε / (2 * (12 + 3 * H))))
    linarith
  filter_upwards [hg, hsmall E hE, hT.2 (2 * H + 1) (by positivity) E hE] with i hi he ht
  obtain ⟨hCT, hgraph⟩ := hi
  obtain ⟨hw, hx, hh⟩ := he
  intro y hy hyH z hz
  let t := (C i).timeAtHeight y
  have htime := (graphCenters hgraph).1 y hy
  have hyt : (C i).heightAtTime t = y := hgraph.2.2.2.2.2.2.2.2.2.1.2 hy
  have ht' := heightError hgraph hh t htime.1
  rw [hyt] at ht'
  have htb : |t| ≤ 2 * H := by
    have h := abs_sub_abs_le_abs_sub t y
    rw [abs_sub_comm t y] at h
    nlinarith [mul_le_mul_of_nonneg_right hE₁ (abs_nonneg t)]
  have htB : t ∈ Icc (-(2 * H + 1)) (2 * H + 1) := by
    exact abs_le.mp (htb.trans (by linarith))
  have htx := ht t htB
  rw [← hCT] at htx
  let d₀ := (r i).displacement (r i).p
  let d := (C i).step (r i) y
  let u := z - (C i).graph y
  have hu : ‖u‖ ≤ 9 := by simpa [u, dist_eq_norm] using mem_closedBall.mp hz
  have hz' : (C i).graph y + u = z := by dsimp [u]; ring
  have hstep : (C i).trajectory.d (r i) t = d := by
    change (r i).displacement ((C i).trajectory.w t) = (r i).displacement ((C i).center y)
    rw [htime.2.1]
  rw [← htime.2.1, hstep] at htx
  have hD : ‖d / d₀‖ ≤ 2 := by
    have h := norm_add_le (d / d₀ - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at h
    linarith [htx.2]
  have hwin := hw.2.1 y hy u (mem_closedBall_zero_iff.mpr (hu.trans (by norm_num)))
  rw [hz'] at hwin
  let U := (C i).inverseChart (r i) y ((C i).W z)
  have htx' : ‖(t : ℂ) * Complex.I - (C i).graph y‖ ≤ 3 * H * E := by
    have hEq : (t : ℂ) * Complex.I - (C i).graph y =
        ((t - y : ℝ) : ℂ) * Complex.I - ((C i).x₀ y : ℂ) := by
      unfold CylinderData.graph
      push_cast
      ring
    rw [hEq]
    have h := norm_sub_le (((t - y : ℝ) : ℂ) * Complex.I) ((C i).x₀ y : ℂ)
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Complex.norm_I, mul_one, abs_sub_comm t y] at h
    have hx' := graphError hgraph hx y hy
    nlinarith [mul_le_mul_of_nonneg_left htb hE.le,
      mul_le_mul_of_nonneg_left hyH hE.le]
  have hsum :
      ((C i).W z - (r i).p) / d₀ - z =
        (d / d₀) * (U - u) + (d / d₀ - 1) * u +
        (((C i).center y - (r i).p) / d₀ - Complex.I * (t : ℂ)) +
        ((t : ℂ) * Complex.I - (C i).graph y) := by
    unfold U CylinderData.inverseChart
    rw [← show d = (C i).step (r i) y from rfl, mul_comm (d / d₀) (_ - u), sub_mul]
    have hcancel : (C i).W z - (C i).center y =
        ((C i).W z - (C i).center y) / d * d := by
      rw [div_mul_cancel₀ _ htime.2.2]
    rw [← mul_div_assoc, ← hcancel]
    dsimp [u]
    ring
  change ‖((C i).W z - (r i).p) / d₀ - z‖ < ε
  rw [hsum]
  have hb₁ : ‖d / d₀ * (U - u)‖ ≤ 2 * E := by
    rw [norm_mul]
    exact mul_le_mul hD hwin (norm_nonneg _) (by norm_num)
  have hb₂ : ‖(d / d₀ - 1) * u‖ ≤ E * 9 := by
    rw [norm_mul]
    exact mul_le_mul htx.2.le hu (norm_nonneg _) hE.le
  have hb₃ := norm_add_le
    ((d / d₀) * (U - u) + (d / d₀ - 1) * u)
    (((C i).center y - (r i).p) / d₀ - Complex.I * (t : ℂ))
  have hb₄ := norm_add_le ((d / d₀) * (U - u)) ((d / d₀ - 1) * u)
  exact (norm_add_le _ _).trans_lt (by nlinarith [htx.1])

private theorem boundedDerivatives {ι : Type} {l : Filter ι}
    {r : ι → CylinderReturn} {C : ι → CylinderData}
    (hW : ∀ᶠ i in l, CylinderWindowsOn (C i) 10)
    (hV : ∀ H ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ i in l,
      ∀ y ∈ (C i).heights.withEnds, |y| ≤ H → ∀ z ∈ closedBall ((C i).graph y) 9,
        ‖((C i).W z - (r i).p) / (r i).displacement (r i).p - z‖ < ε) :
    CylinderBoundedHeightConvergence l r C := by
  intro H hH n R hR ε hε
  have hR' : R ≤ 8 := by split at hR <;> linarith
  let η := ε / (2 * n.factorial)
  have hn : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hη : 0 < η := by positivity
  filter_upwards [hW, hV H hH η hη] with i hWi hVi y hy hyH z hz
  let f : ℂ → ℂ := fun v => ((C i).W v - (r i).p) / (r i).displacement (r i).p
  have hsub : closedBall z 1 ⊆ closedBall ((C i).graph y) 9 := by
    intro v hv
    exact mem_closedBall.mpr ((dist_triangle v z _).trans (by
      linarith [mem_closedBall.mp hv, mem_closedBall.mp hz]))
  have hhol (v : ℂ) (hv : v ∈ closedBall z 1) : DifferentiableAt ℂ f v :=
    ((hWi.1.2 _ ((hWi.2 y hy).1
      (closedBall_subset_closedBall (by norm_num : (9 : ℝ) ≤ 10) (hsub hv)))).sub_const _).div_const _
  have hdiff : DiffContOnCl ℂ (f - id) (ball z 1) := by
    apply DiffContOnCl.mk
    · exact fun v hv => ((hhol v (ball_subset_closedBall hv)).sub differentiableAt_id).differentiableWithinAt
    · rw [closure_ball z (by norm_num : (1 : ℝ) ≠ 0)]
      exact fun v hv => ((hhol v hv).sub differentiableAt_id).continuousAt.continuousWithinAt
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n zero_lt_one hdiff
    (fun v hv => (hVi y hy hyH v (hsub (sphere_subset_closedBall hv))).le)
  have hf : ContDiffAt ℂ n f z :=
    ((show DifferentiableOn ℂ f (ball z 1) from fun v hv =>
      (hhol v (ball_subset_closedBall hv)).differentiableWithinAt).analyticAt
        (ball_mem_nhds _ zero_lt_one)).contDiffAt
  rw [iteratedDeriv_sub hf contDiffAt_id, one_pow, div_one] at hc
  have heη : (n.factorial : ℝ) * η = ε / 2 := by dsimp [η]; field_simp
  exact hc.trans_lt (by rw [heη]; linarith)

private theorem finiteTimeEndpoint {r : CylinderReturn} {C : CylinderData} {s : CylinderEnd}
    {e : ℝ} (hg : CylinderGraph r C)
    (hs : C.heights.infinite s ↔ C.trajectory.time.infinite s)
    (he : C.heights.endpoint s = (e : EReal)) :
    ∃ t : ℝ, C.trajectory.time.endpoint s = (t : EReal) ∧ t ∈ C.trajectory.time.withEnds := by
  have hnot : ¬ C.trajectory.time.infinite s := fun ht => by
    have h := hs.mpr ht
    cases s <;> simp_all [CylinderInterval.infinite, CylinderInterval.endpoint]
  have h₀ := hg.1.1
  cases s with
  | lower =>
    have hfin := EReal.coe_toReal (ne_top_of_lt h₀.1) hnot
    exact ⟨C.trajectory.time.lower.toReal, hfin.symm,
      ⟨hfin.ge, hfin.le.trans (h₀.1.trans h₀.2).le⟩⟩
  | upper =>
    have hfin := EReal.coe_toReal hnot (ne_bot_of_gt h₀.2)
    exact ⟨C.trajectory.time.upper.toReal, hfin.symm,
      ⟨(h₀.1.trans h₀.2).le.trans hfin.ge, hfin.le⟩⟩

private theorem installCaps {r : CylinderReturn} {C : CylinderData} {α E m : ℝ}
    (hG : GraphStage r C.trajectory α C.τ E C)
    (hE : E ≤ 1 / 4) (hτ' : C.τ < 1 / 100) (hcap : IsCapBound C.τ m)
    (hl : CylinderLiftOnStrip C) (heq : CylinderLiftEquations r C)
    (hspan : Icc (-3 : ℝ) 3 ⊆ C.heights.interior)
    (hEnd : CylinderStopEndpoints r α C.τ C.trajectory)
    (himp : ∀ y ∈ C.heights.withEnds, 0 < r.radius (C.center y) ∧
      ‖C.step r y‖ / r.radius (C.center y) < min α (1 / 200) ∧
      ‖deriv r.displacement (C.center y)‖ < α) :
    ∃ c : CylinderEnd → ℝ, CylinderCaps {C with capHeight := c} m := by
  have hg := hG.stopped.2.1
  have hh (s : CylinderEnd) (e : ℝ) (he : C.heights.endpoint s = (e : EReal)) :
      ∃ y ∈ C.heights.interior,
      capOffset s e y ∧
        ∀ x : ℝ, m ≤ ‖C.Δ ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
    obtain ⟨t, ht, ht'⟩ := finiteTimeEndpoint hg (hG.endpoints s).1 he
    have het : e = C.heightAtTime t := EReal.coe_injective (he.symm.trans ((hG.endpoints s).2 t ht))
    have hcenter := (graphCenters hg).2 t ht'
    have hy : e ∈ C.heights.withEnds := het ▸ hcenter.1
    have hcw : C.center e = C.trajectory.w t := het ▸ hcenter.2
    obtain ⟨hr, hrat, hder⟩ := himp e hy
    have hrα := (div_lt_iff₀ hr).mp (hrat.trans_le (min_le_left _ _))
    have hr200 := (div_lt_iff₀ hr).mp (hrat.trans_le (min_le_right _ _))
    -- The small radius ratio and derivative rule out the first two saturated tests.
    have hsat := (hEnd s t ht).2.2.2.2.2.2.2.2
    have hsat' : ∃ u ∈ closedBall (0 : ℂ) 100,
        ‖r.finiteIterate r.h (C.chart r e u) - C.chart r e u‖ =
          C.τ * ‖C.step r e‖ := by
      simp only [CylinderData.chart, CylinderData.step, hcw]
      rcases hsat with h | h | h
      · exact False.elim (hrα.ne (by simpa [CylinderData.step, CylinderTrajectory.d, hcw] using h))
      · exact False.elim (hder.ne (by simpa [hcw] using h))
      · exact h
    obtain ⟨P, hP, hB⟩ := windowCapTriple hτ' hg hG.windows hE hl heq hy
      (by linarith) (hG.stopped.2.2.2 e hy).2.2 hsat'
    exact finiteCap hcap hl hspan he hP hB
  classical
  let c (s : CylinderEnd) : ℝ :=
    if h : ∃ e : ℝ, C.heights.endpoint s = (e : EReal) then
      (hh s h.choose h.choose_spec).choose
    else 0
  refine ⟨c, hcap.1, ?_⟩
  intro s e he
  have h : ∃ e : ℝ, C.heights.endpoint s = (e : EReal) := ⟨e, he⟩
  have he' : h.choose = e := EReal.coe_injective (h.choose_spec.symm.trans he)
  have hc := (hh s h.choose h.choose_spec).choose_spec
  have hcy : c s = (hh s h.choose h.choose_spec).choose := by simp only [c, dite_eq_left h]
  have hco : capOffset s e (c s) := by rw [hcy, ← he']; exact hc.2.1
  have hci : c s ∈ C.heights.interior := hcy.symm ▸ hc.1
  have hcb : ∀ x : ℝ, m ≤ ‖C.Δ ((x : ℂ) + (c s : ℂ) * Complex.I)‖ := hcy.symm ▸ hc.2.2
  refine ⟨?_, hci, hcb⟩
  cases s <;> exact hco

private theorem liftAtGraph {r : CylinderReturn} {C : CylinderData} {α E : ℝ}
    (h : StoppedWindowBounds r C α) (hw : FixedCylinderWindows r C E)
    (hE : 0 ≤ E) (hE' : E ≤ 1 / 4) (hτ : C.τ < 1 / 100) :
    ∃ Δ, let C' := {C with Δ := Δ}
      CylinderLiftOnStrip C' ∧ CylinderLiftDerivativeBound C' 2 ∧ CylinderLiftEquations r C' := by
  obtain ⟨_, Δ, _, hstrip, hd, heq⟩ :=
    cylinder_lift r C E hE hE' h.1 hτ h.2.1 hw (fun y hy => (h.2.2.2 y hy).2.2)
  exact ⟨Δ, hstrip, hd, heq⟩

private theorem construct {ι : Type} (l : Filter ι) (index : ι → ℕ)
    (hi : Tendsto index l atTop) (r : ι → CylinderReturn) (θ : ι → ℝ)
    (hInput : CylinderInput l r) (hθ : ∀ᶠ i in l, 0 < θ i)
    (hθlim : Tendsto θ l (𝓝 0))
    (hImprove : ∃ β > (0 : ℝ), ∀ C : ι → CylinderData,
      Tendsto (fun i => (C i).τ) l (𝓝 0) →
      (∀ᶠ i in l, StoppedWindowBounds (r i) (C i) β) →
      CylinderImprovement l r C) :
    WindowConstruction l r θ := by
  classical
  obtain ⟨m, τ, hm, hτ, hslow, hθm⟩ := slowLongReturn l index hi r θ hInput.1 hθ hθlim
  obtain ⟨β, hβ, himp⟩ := hImprove
  obtain ⟨α₀, hα₀, htrack⟩ := RtTrack.stoppedTrack
  obtain ⟨K, b₀, hK, hb₀, hd⟩ := RtTrack.distortion
  obtain ⟨v, hv, hwin⟩ := windowGraph β hβ
  let α := min β (min (α₀ / 2) (min (b₀ / 2) (v / K)))
  have hα : 0 < α := by
    dsimp [α]
    exact lt_min hβ (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hαβ : α ≤ β := min_le_left _ _
  have hα₁ : α < α₀ := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have hα₂ : α < b₀ := (min_le_right _ _).trans_lt
    ((min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith)))
  have hα₃ : K * α ≤ v := by
    have h := (min_le_right β _).trans ((min_le_right (α₀ / 2) _).trans
      (min_le_right (b₀ / 2) (v / K)))
    simpa [mul_comm] using (le_div_iff₀ hK).mp h
  obtain ⟨T, hT, htrack⟩ := htrack l r τ hInput.1 hslow α hα hα₁
  obtain ⟨C₀, h₀⟩ := selectEventually (P := fun i C =>
      C.trajectory = T i ∧ C.τ = τ i ∧ StoppedWindowBounds (r i) C β) (by
    filter_upwards [hT, firstVelocity hα hα₂ hα₃ hd hT] with i ht hvel
    obtain ⟨C, hCT, hCτ, hg, hw, _, _, _⟩ := hwin _ _ _ _ ht.1 ht.2 hvel
    refine ⟨C, hCT, hCτ, by rw [hCτ]; exact (hτ i).1, hg, hw, fun y hy => ?_⟩
    obtain ⟨hr, hd, hl⟩ := weakTestsAtHeight hg (by simpa [hCT, hCτ] using ht.1)
      (by simpa [hCT, hCτ] using ht.2) hy
    have hr' : 0 ≤ (r i).radius (C.center y) := by
      by_contra! hh
      exact (not_lt_of_ge ((norm_nonneg _).trans hr)) (mul_neg_of_pos_of_neg hα hh)
    exact ⟨hr.trans (mul_le_mul_of_nonneg_right hαβ hr'), hd.trans hαβ, hl⟩)
  -- Improvements in the moving charts depend only on the physical centers.
  -- They therefore give velocity bounds on the same stopped time interval.
  have hv' := graphVelocity (h₀.mono fun i h => ⟨h.1, h.2.2.2.1⟩)
    (himp C₀ (hslow.1.congr' (h₀.mono fun _ h => h.2.1.symm)) (h₀.mono fun _ h => h.2.2)).2.2.2
  let E (n : ℕ) := min (min α (1 / 4)) (1 / ((n : ℝ) + 1))
  have hE (n) : 0 < E n ∧ E n ≤ α ∧ E n ≤ 1 / 4 :=
    ⟨lt_min (lt_min hα (by norm_num)) (by positivity),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _)⟩
  -- Choose a single graph family with vanishing errors on the improved trajectory.
  have htE : Tendsto E atTop (𝓝 0) := by
    have hmin : 0 ≤ min α (1 / 4 : ℝ) := le_min hα.le (by norm_num)
    simpa only [E, min_eq_right hmin] using
      (tendsto_const_nhds.min tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun n : ℕ => min (min α (1 / 4)) (1 / ((n : ℝ) + 1))) atTop
          (𝓝 (min (min α (1 / 4)) 0)))
  have hmake (n : ℕ) := graphAtError (hE n).1 (hE n).2.1 (fun i => (hτ i).1) hT hv'
  obtain ⟨j, hj, hg⟩ := existsDiagonal hi hmake
  obtain ⟨C₁, h₁⟩ := selectEventually hg
  have h₁β : ∀ᶠ i in l, StoppedWindowBounds (r i) (C₁ i) β := by
    filter_upwards [h₁] with i h
    obtain ⟨hp, hg, hW, hs⟩ := h.stopped
    refine ⟨hp, hg, ⟨hW.1, fun y hy u hu => (hW.2.1 y hy u hu).trans hαβ,
      fun y hy u hu => (hW.2.2.1 y hy u hu).trans hαβ, hW.2.2.2⟩, fun y hy => ?_⟩
    obtain ⟨hr, hd, hl⟩ := hs y hy
    have hr' : 0 ≤ (r i).radius ((C₁ i).center y) := by
      by_contra! hh
      exact (not_lt_of_ge ((norm_nonneg _).trans hr)) (mul_neg_of_pos_of_neg hα hh)
    exact ⟨hr.trans (mul_le_mul_of_nonneg_right hαβ hr'), hd.trans hαβ, hl⟩
  have hτlim : Tendsto (fun i => (C₁ i).τ) l (𝓝 0) :=
    hslow.1.congr' (h₁.mono fun _ h => h.tolerance.symm)
  obtain ⟨⟨δ, hδ, hmargin⟩, hF, hG, hImp⟩ := himp C₁ hτlim h₁β
  have hspan (B : ℝ) (hB : 0 < B) : ∀ᶠ i in l, Icc (-B) B ⊆ (C₁ i).heights.interior := by
    have ht := htrack.1 (2 * B) (by positivity)
    filter_upwards [h₁, ht] with i h hi
    exact heightsContain h.stopped.2.1 (by simpa [h.trajectory] using h.speed)
      (hE (j i)).2.2 hB (by simpa [h.trajectory] using hi)
  have hratio := hImp.1 _ (lt_min hα (by norm_num : (0 : ℝ) < 1 / 200))
  have hder := hImp.2 α hα
  obtain ⟨out, hout⟩ := selectEventually (β := (ℂ → ℂ) × (CylinderEnd → ℝ))
    (P := fun i f =>
      let C := {C₁ i with Δ := f.1, capHeight := f.2}
      CylinderLiftOnStrip C ∧ CylinderLiftDerivativeBound C 2 ∧
      CylinderLiftEquations (r i) C ∧ CylinderCaps C (m C.τ)) (by
    filter_upwards [h₁, hT, hspan 3 (by norm_num), hratio, hder] with i hg ht hs hr hd
    have hτ' : (C₁ i).τ < 1 / 100 := by rw [hg.tolerance]; exact (hτ i).2
    obtain ⟨Δ, hL, hLd, hLe⟩ := liftAtGraph hg.stopped hg.windows (hE _).1.le (hE _).2.2 hτ'
    let C := {C₁ i with Δ := Δ}
    have hg' : GraphStage (r i) C.trajectory α C.τ (E (j i)) C :=
      ⟨rfl, rfl, hg.stopped, hg.slope, by simpa [C, hg.trajectory] using hg.speed,
        hg.windows, by simpa [C, hg.trajectory] using hg.endpoints⟩
    obtain ⟨c, hc⟩ := installCaps hg' (hE _).2.2 hτ' (hm _ hg.stopped.1 hτ') hL hLe hs
      (by simpa [C, hg.trajectory, hg.tolerance] using ht.2) (fun y hy =>
        ⟨(hr y hy).1, (hr y hy).2, hd y hy⟩)
    exact ⟨(Δ, c), hL, hLd, hLe, hc⟩)
  let C i := {C₁ i with Δ := (out i).1, capHeight := (out i).2}
  have hsmall (e : ℝ) (he : 0 < e) : ∀ᶠ i in l,
      FixedCylinderWindows (r i) (C i) e ∧
      (∀ y ∈ (C i).heights.withEnds, |derivWithin (C i).x₀ (C i).heights.withEnds y| ≤ e) ∧
      ∀ t ∈ (C i).trajectory.time.withEnds,
        |derivWithin (C i).heightAtTime (C i).trajectory.time.withEnds t - 1| ≤ e := by
    filter_upwards [h₁, ((htE.comp hj).eventually (gt_mem_nhds he))] with i h hi
    refine ⟨⟨h.windows.1, fun y hy u hu => (h.windows.2.1 y hy u hu).trans hi.le,
      fun y hy u hu => (h.windows.2.2.1 y hy u hu).trans hi.le, h.windows.2.2.2⟩,
      fun y hy => (h.slope y hy).trans hi.le, fun t ht => ?_⟩
    have hs' : |derivWithin (C i).heightAtTime (T i).time.withEnds t - 1| ≤ E (j i) :=
      h.speed t (by simpa [C, h.trajectory] using ht)
    exact (show _ ≤ E (j i) from by simpa [C, h.trajectory] using hs').trans hi.le
  refine ⟨α, hα, m, C, ?_, hImp, ?_, ?_⟩
  · refine ⟨?_, hτlim, ?_, ?_, ?_, ?_, ?_, ?_, hF, hG, ?_, ?_, ?_⟩
    · filter_upwards [h₁, hout] with i hg hl
      have hw : CylinderWindowsOn (C i) 8 := ⟨hg.windows.1.1, fun y hy =>
        let h := hg.windows.1.2 y hy
        ⟨(closedBall_subset_closedBall (by norm_num : (8 : ℝ) ≤ 10)).trans h.1,
          h.2.mono (closedBall_subset_closedBall (by norm_num : (8 : ℝ) ≤ 10))⟩⟩
      refine ⟨hg.stopped.1, hg.stopped.2.1, hw, fun y hy => ?_, hl.1, hl.2.2.1⟩
      simpa [C, CylinderData.step, CylinderData.center, CylinderData.graph] using (hg.stopped.2.2.2 y hy).2.2 0
        (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 100))
    · refine EReal.tendsto_nhds_bot_iff_real.mpr fun x => ?_
      have hB : 0 < |x| + 1 := by positivity
      filter_upwards [hspan _ hB] with i hi
      have hh := (hi (left_mem_Icc.mpr (by linarith))).1
      exact hh.trans (EReal.coe_lt_coe_iff.mpr (by linarith [neg_abs_le x]))
    · refine EReal.tendsto_nhds_top_iff_real.mpr fun x => ?_
      have hB : 0 < |x| + 1 := by positivity
      filter_upwards [hspan _ hB] with i hi
      have hh := (hi (right_mem_Icc.mpr (by linarith))).2
      exact (EReal.coe_lt_coe_iff.mpr (by linarith [le_abs_self x])).trans hh
    · intro e he
      exact (hsmall _ (half_pos he)).mono fun i h y hy => (h.2.1 y hy).trans_lt (half_lt_self he)
    · intro e he
      exact (hsmall _ (half_pos he)).mono fun i h t ht => (h.2.2 t ht).trans_lt (half_lt_self he)
    · intro e he
      exact (hsmall _ he).mono fun i h y hy u hu =>
        h.1.2.1 y hy u (closedBall_subset_closedBall (by norm_num : (8 : ℝ) ≤ 10) hu)
    · intro e he
      exact (hsmall _ he).mono fun i h y hy u hu =>
        h.1.2.2.1 y hy u (closedBall_subset_closedBall (by norm_num : (8 : ℝ) ≤ 10) hu)
    · exact ⟨δ, hδ, hmargin.mono fun _ h => h.2.1⟩
    · exact ⟨2, by norm_num, hout.mono fun _ h => h.2.1⟩
    · exact boundedDerivatives (h₁.mono fun _ h => h.windows.1)
        (boundedWindowValues htrack (h₁.mono fun _ h => ⟨h.trajectory, h.stopped.2.1⟩) hsmall)
  · filter_upwards [h₁, hT, hout] with i h ht hl
    exact ⟨by simpa [C, h.trajectory, h.tolerance] using ht.1,
      by simpa [C, h.trajectory, h.tolerance] using ht.2, h.stopped, hl.2.2.2⟩
  · refine ⟨?_, hθm.2.congr' EventuallyEq.rfl ?_⟩
    · exact (hout.mono fun _ h => h.2.2.2.1)
    · exact h₁.mono fun _ h => congrArg m h.tolerance.symm

end RtCylWindows

theorem rtCylWindows_conditional (improve : rtImprove_type) : rtCylWindows_type := by
  intro f outer inner r θ hf hsetup hinput hθ hθlim
  have hi : Tendsto (Prod.fst : ℕ × ℕ → ℕ) (successiveReturnFilter outer inner) atTop := by
    refine tendsto_atTop.2 fun n => Filter.eventually_curry_iff.mpr ?_
    have hn : ∀ᶠ i in freeFilter outer, n ≤ i := outer.property (eventually_ge_atTop n)
    exact hn.mono fun _ h => .of_forall fun _ => h
  apply RtCylWindows.construct _ Prod.fst hi r θ hinput hθ hθlim
  obtain ⟨β, hβ, h⟩ := improve
  exact ⟨β, hβ, fun C => h f outer inner r C hf hsetup hinput⟩

theorem rtCylWindowsFixed_conditional (improve : rtImproveFixed_type) : rtCylWindowsFixed_type := by
  intro f u r θ hf hsetup hinput hθ hθlim
  have hi : Tendsto (id : ℕ → ℕ) (fixedReturnFilter u) atTop := by
    cases u with
    | none => exact tendsto_id
    | some u => exact tendsto_id.mono_left u.property
  apply RtCylWindows.construct _ id hi r θ hinput hθ hθlim
  obtain ⟨β, hβ, h⟩ := improve
  exact ⟨β, hβ, fun C => h f u r C hf hsetup hinput⟩

end YeChenII

theorem _root_.«YeChenII».«rtCylWindows» : _root_.«YeChenII».«RtCylWindowsSpec».«rtCylWindows_type» :=
  @_root_.«YeChenII».«rtCylWindows_conditional» (@_root_.«YeChenII».«rtImprove»)
theorem _root_.«YeChenII».«rtCylWindowsFixed» : _root_.«YeChenII».«RtCylWindowsSpec».«rtCylWindowsFixed_type» :=
  @_root_.«YeChenII».«rtCylWindowsFixed_conditional» (@_root_.«YeChenII».«rtImproveFixed»)
