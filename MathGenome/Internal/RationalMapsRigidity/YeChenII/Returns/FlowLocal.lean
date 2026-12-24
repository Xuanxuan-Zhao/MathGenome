import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.FlowLocal
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Flowbox
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.FlowPeriods
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.FlowStep
import Mathlib.Analysis.Complex.AbsMax
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtRealize
noncomputable section

open Filter Metric Set
open scoped Topology

namespace YeChenII

universe u

open RtFlowDataSpec RtFlowBoundsSpec RtCylDataSpec RtRealizeSpec FlowboxSpec FlowLocalSpec
open FlowStepSpec FlowPeriodsSpec LimitSpec RtTwoSpec

private theorem compact_flowSquare {M : ℝ} :
    IsCompact (flowClosedSquare M) := by
  apply isCompact_iff_isClosed_bounded.mpr
  refine ⟨(isClosed_le Complex.continuous_re.abs continuous_const).inter
    (isClosed_le Complex.continuous_im.abs continuous_const), ?_⟩
  apply isBounded_closedBall.subset (show flowClosedSquare M ⊆ closedBall 0 (2 * M) from ?_)
  intro w hw
  change |w.re| ≤ M ∧ |w.im| ≤ M at hw
  rw [mem_closedBall, dist_zero_right]
  exact (Complex.norm_le_abs_re_add_abs_im w).trans (by linarith [hw.1, hw.2])

/-- A map close to a rotation on the unit circle about the ideal preimage
takes the desired value on the corresponding closed disk. -/
private theorem covers_near_rotation {G : ℂ → ℂ} {v q : ℂ} (hv : ‖v‖ = 1)
    (hd : ∀ w ∈ closedBall q 1, DifferentiableAt ℂ G w)
    (he : ∀ w ∈ closedBall q 1, ‖G w - v * w‖ < 1 / 4) :
    ∃ w ∈ closedBall q 1, G w = v * q := by
  by_contra! hn
  let A := fun w => (G w - v * q)⁻¹
  have hdA : ∀ w ∈ closedBall q 1, DifferentiableAt ℂ A w :=
    fun w hw => ((hd w hw).sub_const _).inv (sub_ne_zero.mpr (hn w hw))
  have hbound : ∀ w ∈ frontier (ball q 1), ‖A w‖ ≤ 2 := by
    rw [frontier_ball q (by norm_num : (1 : ℝ) ≠ 0)]
    intro w hw
    have hnorm : ‖v * w - v * q‖ = 1 := by
      rw [← mul_sub, norm_mul, hv, one_mul, ← dist_eq_norm, mem_sphere.mp hw]
    have hdiff := norm_sub_le (v * w - G w) (v * q - G w)
    have hsmall := he w (sphere_subset_closedBall hw)
    rw [show v * w - G w - (v * q - G w) = v * w - v * q by ring, hnorm,
      norm_sub_rev (v * w) (G w), norm_sub_rev (v * q) (G w)] at hdiff
    rw [show ‖A w‖ = ‖G w - v * q‖⁻¹ by simp [A]]
    apply (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (sub_ne_zero.mpr
      (hn w (sphere_subset_closedBall hw))))).mpr
    linarith
  have hdc : DiffContOnCl ℂ A (ball q 1) := by
    refine ⟨fun w hw => (hdA w (ball_subset_closedBall hw)).differentiableWithinAt, ?_⟩
    rw [closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
    exact fun w hw => (hdA w hw).continuousAt.continuousWithinAt
  have hq : q ∈ ball q 1 := mem_ball_self zero_lt_one
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    hdc hbound (subset_closure hq)
  have hsmall := he q (ball_subset_closedBall hq)
  have hpos : 0 < ‖G q - v * q‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (hn q (ball_subset_closedBall hq)))
  rw [show ‖A q‖ = ‖G q - v * q‖⁻¹ by simp [A], inv_le_iff_one_le_mul₀ hpos] at hmax
  linarith

private theorem normalized_chart {ι : Type*} {l : Filter ι} {D : ι → FlowDomain}
    {η : ι → ℝ} {M : ℝ} {center scale σ : ι → ℂ} {v : ℂ}
    {p inverse : ι → ℂ → ℂ} {U : ι → Set ℂ}
    (hm : FlowMicroscopic l D η center scale σ v)
    (hs : ∀ᶠ i in l, FlowInitialSquare (D i) (η i) M (σ i) (p i) (U i) (inverse i))
    (hc : FlowInverseConvergence l M U inverse v)
    (hW : ∀ᶠ i in l, ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (RtFlowDataSpec.FlowDomain.W (D i)) z) :
    let G := fun i w =>
      (RtFlowDataSpec.FlowDomain.W (D i) (RtFlowDataSpec.flowInitialChart (σ i) (inverse i) w)
        - center i) / scale i
    (∀ᶠ i in l, ∀ w ∈ flowClosedSquare M, DifferentiableAt ℂ (G i) w) ∧
    ∀ ε > 0, ∀ᶠ i in l, ∀ w ∈ flowClosedSquare M, ‖G i w - v * w‖ < ε := by
  dsimp only
  have hinv : ∀ᶠ i in l, ∀ w ∈ flowClosedSquare M,
      inverse i w ∈ closedBall (0 : ℂ) (3 * M) ∧ DifferentiableAt ℂ (inverse i) w := by
    filter_upwards [hs] with i hi w hw
    obtain ⟨_, _, _, _, _, _, _, hsub, holo, hrange, _⟩ := hi
    exact ⟨ball_subset_closedBall (hrange (hsub hw)), holo.2 _ (hsub hw)⟩
  constructor
  · have ht : Tendsto (fun i => ‖σ i‖ * (3 * M)) l (𝓝 (0 * (3 * M))) :=
      by simpa only [norm_zero] using hm.2.2.1.norm.mul_const (3 * M)
    have ht' : ∀ᶠ i in l, ‖σ i‖ * (3 * M) < 1 :=
      ht.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hinv, hW, ht'] with i hi hWi hti w hw
    obtain ⟨hb, hd⟩ := hi w hw
    have hz : RtFlowDataSpec.flowInitialChart (σ i) (inverse i) w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, RtFlowDataSpec.flowInitialChart, norm_mul]
      rw [mem_closedBall, dist_zero_right] at hb
      exact (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_lt hti
    exact (((hWi _ hz).comp w (hd.const_mul _)).sub_const _).div_const _
  · intro ε hε
    have hvals := (hc 0).2 _ compact_flowSquare Subset.rfl (ε / 2) (by positivity)
    have hmic := hm.2.2.2.1.2 _ (isCompact_closedBall (0 : ℂ) (3 * M))
      (subset_univ _) (ε / 2) (by positivity)
    filter_upwards [hinv, hvals, hmic] with i hi hvi hmi w hw
    have h₁ := hmi (inverse i w) (hi w hw).1
    have h₂ := hvi w hw
    simp only [iteratedDeriv_zero, dist_eq_norm] at h₂
    simp only [dist_eq_norm, id_eq] at h₁
    have htriangle := dist_triangle
      ((RtFlowDataSpec.FlowDomain.W (D i) (σ i * inverse i w) - center i) / scale i) (inverse i w) (v * w)
    simp only [dist_eq_norm] at htriangle
    exact htriangle.trans_lt (by linarith)

private theorem sampling_preimage {M a b R : ℝ} {v u : ℂ}
    (hM : 10000 * (1 + R) < M) (hR : 0 < R) (hv : ‖v‖ = 1)
    (hu : u ∈ closedBall (v * RtFlowDataSpec.flowPoint 0 ((a + b) / 2)) R) :
    let q := v⁻¹ * u
    v * q = u ∧ closedBall q 1 ⊆ RtFlowDataSpec.flowSamplingSquare M a b := by
  dsimp only
  have hv₀ : v ≠ 0 := by intro h; simp [h] at hv
  have hmul (z : ℂ) : v * (v⁻¹ * z) = z := by rw [← mul_assoc, mul_inv_cancel₀ hv₀, one_mul]
  refine ⟨hmul u, ?_⟩
  let c := RtFlowDataSpec.flowPoint 0 ((a + b) / 2)
  have hq : ‖v⁻¹ * u - c‖ ≤ R := by
    have hu' : ‖u - v * c‖ ≤ R := by simpa [dist_eq_norm, c] using hu
    rwa [← hmul u, ← mul_sub, norm_mul, hv, one_mul] at hu'
  intro w hw
  have hw' : ‖w - c‖ < M / 200 := by
    rw [mem_closedBall, dist_eq_norm] at hw
    exact (dist_eq_norm w c) ▸ (dist_triangle w (v⁻¹ * u) c).trans_lt (by
      rw [dist_eq_norm, dist_eq_norm]; linarith)
  have hre : c.re = 0 := by simp [c, RtFlowDataSpec.flowPoint]
  have him : c.im = (a + b) / 2 := by simp [c, RtFlowDataSpec.flowPoint]
  have hr := (Complex.abs_re_le_norm (w - c)).trans_lt hw'
  have hi := (Complex.abs_im_le_norm (w - c)).trans_lt hw'
  simpa [RtFlowDataSpec.flowSamplingSquare, Complex.sub_re, Complex.sub_im, hre, him] using And.intro hr hi

private theorem transfer_return {ι : Type u} {l : Filter ι} {D : ι → FlowDomain}
    {f : ι → DiskSpec.S → DiskSpec.S} {h k : ι → ℕ}
    {η : ι → ℝ} {M R : ℝ} {center scale σ : ι → ℂ} {v : ℂ}
    (realize : RtRealizeSpec.realizeFlowReturn_type.{u})
    (hM : 10000 * (1 + R) < M) (hR : 0 < R)
    (hm : FlowMicroscopic l D η center scale σ v)
    (hphys : PhysicalReturnInput l D η f h k) (hb : FlowBounds l D η)
    (ha : ∀ᶠ i in l, AnalyticOnNhd ℂ (RtFlowDataSpec.FlowDomain.Δ (D i))
      (RtFlowDataSpec.FlowDomain.displacementDomain (D i)))
    (he : ∃ c > 0, ∀ᶠ i in l, HasFlowStepExtension (D i) (η i) c)
    (hp : FlowPeriodsAlong l D η)
    (hgeom : ∀ᶠ i in l, match D i with
      | .disk .. => True
      | .cylinder C =>
        C.heights.lower ≠ ⊤ ∧ C.heights.upper ≠ ⊥ ∧
        (∃ s : CylinderEnd, ∃ y : ℝ, C.heights.endpoint s = (y : EReal)) ∧
        C.truncatedHeights.lower < ((0 : ℝ) : EReal) ∧
        ((0 : ℝ) : EReal) < C.truncatedHeights.upper ∧
        (∃ m : ℝ, CylinderCaps C m) ∧ CylinderLiftOnStrip C)
    (hbox : InitialFlowbox l D η σ v M)
    (hW : ∀ᶠ i in l, ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (RtFlowDataSpec.FlowDomain.W (D i)) z)
    [l.NeBot] : LocalTranslations l f center scale v R := by
  classical
  have hlarge : 10000 < M := by linarith
  obtain ⟨_, p, inverse, U, hinit, hconv, _⟩ := hbox
  obtain ⟨C, _, a, b, hab, F, T, δ, _, htime, hreturn⟩ :=
    realize l D f h k η M σ p inverse U hlarge hphys hb ha he hinit hp hgeom
  let G := fun i w =>
    (RtFlowDataSpec.FlowDomain.W (D i) (RtFlowDataSpec.flowInitialChart (σ i) (inverse i) w)
      - center i) / scale i
  let E := fun i => η i + |δ i| + C * η i ^ 2 * RtFlowDataSpec.FlowDomain.τ (D i)
  let P := fun i (j : ℝ → ℕ) => ∀ s : ℝ, |s| < 2 → 0 < j s ∧
    ∀ w ∈ RtFlowDataSpec.flowSamplingSquare M a b, ∃ w' ∈ flowClosedSquare (3 * M / 4),
      ‖w' - (w + (s : ℂ))‖ ≤ E i ∧
      (f i)^[j s] (DiskSpec.sphereFinite
        (RtFlowDataSpec.FlowDomain.W (D i) (RtFlowDataSpec.flowInitialChart (σ i) (inverse i) w))) =
        DiskSpec.sphereFinite (RtFlowDataSpec.FlowDomain.W (D i) (RtFlowDataSpec.flowInitialChart (σ i) (inverse i) w'))
  have hgood : ∃ᶠ i in l, ∃ j, P i j := by
    apply hreturn.mono
    intro i hi
    obtain ⟨_, _, _, J, Φ, _, H⟩ := hi
    obtain ⟨e, j, H⟩ := H
    refine ⟨j, fun s hs => ⟨(H s hs).1, ?_⟩⟩
    intro w hw
    have H' := (H s hs).2.2.2 w hw
    exact ⟨_, H'.2.2.2.2.1, H'.2.2.2.2.2.1, H'.2.2.2.2.2.2⟩
  let A : Set ι := {i | ∃ j, P i j}
  let l' := l ⊓ Filter.principal A
  have hl' : l' ≤ l := inf_le_left
  have hP : ∀ᶠ i in l', i ∈ A := (eventually_principal.mpr fun _ h => h).filter_mono inf_le_right
  have hl'₀ : l'.NeBot := frequently_mem_iff_neBot.mp hgood
  let j : ι → ℝ → ℕ := fun i => if hi : i ∈ A then Classical.choose hi else fun _ => 1
  have hj : ∀ᶠ i in l', P i (j i) := hP.mono fun i hi => by
    simpa [j, dite_eq_left hi] using (Classical.choose_spec hi)
  have hscale := (hm.2.1.mono fun _ h => h.1).filter_mono hl'
  have ⟨hd, hG⟩ := normalized_chart hm (hinit.mono fun _ h => h.1) hconv hW
  have hsample : RtFlowDataSpec.flowSamplingSquare M a b ⊆ flowClosedSquare M := by
    intro w hw
    -- The sampling interval is centered on the original transversal.
    have hr := hw.1
    have hi := abs_le.mp (le_of_lt hw.2)
    exact ⟨by linarith, abs_le.mpr ⟨by linarith [hi.1, hab.1, hab.2.1], by linarith [hi.2, hab.2.1, hab.2.2.1]⟩⟩
  refine ⟨v * RtFlowDataSpec.flowPoint 0 ((a + b) / 2), j, l', hl', hl'₀,
    (hscale.and hj).mono (fun i hi => ⟨hi.1, fun s hs => (hi.2 s hs).1⟩), ?_⟩
  intro ε hε
  have hE : ∀ᶠ i in l', E i < ε / 3 :=
    (htime.eventually (gt_mem_nhds (show 0 < ε / 3 by positivity))).filter_mono hl'
  filter_upwards [hscale, hj, hd.filter_mono hl', (hG (1 / 4) (by norm_num)).filter_mono hl',
    (hG (ε / 3) (by positivity)).filter_mono hl', hE] with i hsi hji hdi hGi hεi hEi
  intro s hs u hu
  obtain ⟨hq, hB⟩ := sampling_preimage hM hR hm.1 hu
  obtain ⟨w, hw, hwu⟩ := covers_near_rotation hm.1
    (fun w hw => hdi w (hsample (hB hw))) (fun w hw => hGi w (hsample (hB hw)))
  rw [hq] at hwu
  have hwu' : G i w = u := hwu
  have hwB := hB hw
  obtain ⟨w', hw', herr, heq⟩ := (hji s hs).2 w hwB
  have hw'M : w' ∈ flowClosedSquare M :=
    ⟨hw'.1.trans (by linarith), hw'.2.trans (by linarith)⟩
  have hrep (t : ℂ) :
      RtFlowDataSpec.FlowDomain.W (D i) (RtFlowDataSpec.flowInitialChart (σ i) (inverse i) t) = center i + scale i * G i t := by
    have H := (div_eq_iff hsi).mp (rfl : G i t =
      (RtFlowDataSpec.FlowDomain.W (D i) (RtFlowDataSpec.flowInitialChart (σ i) (inverse i) t) - center i) / scale i).symm
    simpa [add_comm, mul_comm] using sub_eq_iff_eq_add.mp H
  refine ⟨G i w', ?_, ?_⟩
  · rw [← hwu', ← hrep w, ← hrep w']
    exact heq
  · rw [← hwu']
    have h₁ := hεi w' hw'M
    have h₂ := hεi w (hsample hwB)
    have h₃ : ‖v * (w' - (w + (s : ℂ)))‖ < ε / 3 := by
      rw [norm_mul, hm.1, one_mul]
      exact herr.trans_lt hEi
    calc
      ‖G i w' - G i w - (s : ℂ) * v‖ =
        ‖(G i w' - v * w') + (v * (w' - (w + (s : ℂ))) + (v * w - G i w))‖ := by ring_nf
      _ ≤ ‖G i w' - v * w'‖ + (‖v * (w' - (w + (s : ℂ)))‖ + ‖v * w - G i w‖) :=
        (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ < ε := by rw [norm_sub_rev (v * w) (G i w)]; linarith

open private displacement_analytic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.Form

private theorem cylinder_transfer {ι : Type u} {l : Filter ι} [hl : l.NeBot]
    {f : ι → DiskSpec.S → DiskSpec.S} {r : ι → CylinderReturn} {C : ι → CylinderData}
    {η : ι → ℝ} {mStar : ℝ → ℝ} {center scale σ : ι → ℂ} {v : ℂ} {R M : ℝ}
    (realize : RtRealizeSpec.realizeFlowReturn_type.{u})
    (hr : ∀ i, (r i).affineMap.map.val = f i)
    (H : CylinderFlowInput l r C η mStar)
    (hm : FlowMicroscopic l (fun i => .cylinder (C i)) η center scale σ v)
    (hR : 0 < R) (hM : 10000 * (1 + R) < M)
    (hp : FlowPeriodsAlong l (fun i => .cylinder (C i)) η)
    (hbox : InitialFlowbox l (fun i => .cylinder (C i)) η σ v M) :
    LocalTranslations l f center scale v R := by
  obtain ⟨hb, hl, hu⟩ := cylinderFlowBounds l r C η mStar H
  have hlo := H.2.1.2.2.1.eventually_lt_const (bot_lt_top : (⊥ : EReal) < ⊤)
  have hhi := H.2.1.2.2.2.1.eventually_const_lt (bot_lt_top : (⊥ : EReal) < ⊤)
  have hgeom : ∀ᶠ i in l, (C i).heights.lower ≠ ⊤ ∧ (C i).heights.upper ≠ ⊥ ∧
      (∃ s : CylinderEnd, ∃ y : ℝ, (C i).heights.endpoint s = (y : EReal)) ∧
      (C i).truncatedHeights.lower < ((0 : ℝ) : EReal) ∧
      ((0 : ℝ) : EReal) < (C i).truncatedHeights.upper ∧
      (∃ m : ℝ, CylinderCaps (C i) m) ∧ CylinderLiftOnStrip (C i) := by
    filter_upwards [hlo, hhi, H.2.2.1, H.2.1.1,
      hl.eventually_lt_const (EReal.bot_lt_coe (0 : ℝ)),
      hu.eventually_const_lt (EReal.coe_lt_top (0 : ℝ))] with i hlo hhi hw hL hl hu
    exact ⟨hlo.ne, hhi.ne', hw.1, hl, hu, ⟨_, hw.2.1⟩, hL.2.2.2.2.1⟩
  have hW : ∀ᶠ i in l, ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (C i).W z := by
    filter_upwards [H.2.1.1] with i hi z hz
    have hg := hi.2.1
    have hwin := hi.2.2.1
    have h0 : (0 : ℝ) ∈ (C i).heights.withEnds := ⟨hg.2.1.1.le, hg.2.1.2.le⟩
    apply hwin.1.2 _ ((hwin.2 0 h0).1 _)
    have hgraph : (C i).graph 0 = 0 := by simp [CylinderData.graph, hg.2.2.1]
    rw [hgraph]
    exact ball_subset_closedBall (ball_subset_ball (by norm_num) hz)
  exact transfer_return realize hM hR hm
    (Or.inr ⟨r, C, mStar, rfl, fun i => ⟨hr i, rfl, rfl⟩, H⟩)
    hb (H.2.1.1.mono fun i hi => displacement_analytic hi.2.2.2.2.1.1)
    (cylinderFlowStep l r C η mStar H) hp hgeom hbox hW

theorem flowLocalDisk_conditional (realize : RtRealizeSpec.realizeFlowReturn_type.{u}) :
    FlowLocalSpec.flowLocalDisk_type.{u} := by
  intro ι l _ f h W Δ η center scale σ v R H hm hR
  let M : ℝ := 10000 * (1 + R) + 1
  have hM : 10000 * (1 + R) < M := by dsimp [M]; linarith
  exact transfer_return (k := fun _ => 0) realize hM hR hm (Or.inl ⟨W, Δ, rfl, H⟩)
    (diskFlowBounds l f h W Δ η H)
    (H.2.1.mono fun i hi => displacement_analytic hi.2.2.1)
    (diskFlowStep l f h W Δ η H) (diskFlowPeriods l f h W Δ η H)
    (Eventually.of_forall fun _ => True.intro)
    (diskInitialFlowbox l f h W Δ η center scale σ v R M H hm hR (by norm_num; exact hM))
    (H.2.1.mono fun i hi z hz => hi.2.1.1.2 z (ball_subset_ball (by norm_num) hz))

theorem flowLocalFixedCylinder_conditional (realize : RtRealizeSpec.realizeFlowReturn_type.{0}) :
    FlowLocalSpec.flowLocalFixedCylinder_type := by
  intro f u r C η mStar center scale σ v R
  dsimp only
  intro H hm hR
  let M : ℝ := 10000 * (1 + R) + 1
  have hM : 10000 * (1 + R) < M := by dsimp [M]; linarith
  have hne : (fixedReturnFilter u).NeBot := by
    cases u with
    | none => exact (inferInstance : (atTop : Filter ℕ).NeBot)
    | some u => exact (inferInstance : u.val.toFilter.NeBot)
  exact cylinder_transfer (hl := hne) realize (fun i => congrArg (fun g : AffineReturnMap => g.map.val) (H.1 i))
    H.2.2.2 hm hR hM (fixedCylinderFlowPeriods f u r C η mStar H)
    (fixedCylinderInitialFlowbox f u r C η mStar center scale σ v R M H hm hR
      (by norm_num; exact hM))

theorem flowLocalSuccessiveCylinder_conditional (realize : RtRealizeSpec.realizeFlowReturn_type.{0}) :
    FlowLocalSpec.flowLocalSuccessiveCylinder_type := by
  intro f outer inner r C η mStar center scale σ v R
  dsimp only
  intro H hm hR
  let M : ℝ := 10000 * (1 + R) + 1
  have hM : 10000 * (1 + R) < M := by dsimp [M]; linarith
  have hne : (successiveReturnFilter outer inner).NeBot := by
    change (outer.val.toFilter.curry inner.val.toFilter).NeBot
    apply (frequently_true_iff_neBot _).mp
    rw [frequently_curry_iff]
    exact (Eventually.of_forall fun _ =>
      (Eventually.of_forall fun _ : ℕ => True.intro :
        ∀ᶠ _ in inner.val.toFilter, True).frequently :
      ∀ᶠ _ in outer.val.toFilter, ∃ᶠ _ in inner.val.toFilter, True).frequently
  exact cylinder_transfer (hl := hne) realize (fun i => congrArg (fun g : AffineReturnMap => g.map.val) (H.1 i))
    H.2.2.2 hm hR hM (successiveCylinderFlowPeriods f outer inner r C η mStar H)
    (successiveCylinderInitialFlowbox f outer inner r C η mStar center scale σ v R M H hm hR
      (by norm_num; exact hM))

end YeChenII

universe v8_closure_9430b47622c9869e_u0
theorem _root_.«YeChenII».«flowLocalDisk» : _root_.«YeChenII».«FlowLocalSpec».«flowLocalDisk_type».{v8_closure_9430b47622c9869e_u0} :=
  @_root_.«YeChenII».«flowLocalDisk_conditional».{v8_closure_9430b47622c9869e_u0} (@_root_.«YeChenII».«realizeFlowReturn».{v8_closure_9430b47622c9869e_u0})
theorem _root_.«YeChenII».«flowLocalFixedCylinder» : _root_.«YeChenII».«FlowLocalSpec».«flowLocalFixedCylinder_type» :=
  @_root_.«YeChenII».«flowLocalFixedCylinder_conditional» (@_root_.«YeChenII».«realizeFlowReturn».{0})
theorem _root_.«YeChenII».«flowLocalSuccessiveCylinder» : _root_.«YeChenII».«FlowLocalSpec».«flowLocalSuccessiveCylinder_type» :=
  @_root_.«YeChenII».«flowLocalSuccessiveCylinder_conditional» (@_root_.«YeChenII».«realizeFlowReturn».{0})
