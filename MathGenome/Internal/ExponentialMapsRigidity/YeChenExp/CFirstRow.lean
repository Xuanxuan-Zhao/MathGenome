import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CFirstRow
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.COneShift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CCommonCount
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CMass
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Poisson
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter Set D12Complex MeasureTheory
open scoped ENNReal BigOperators

namespace YeChenExp

open Classical

open Specs.YeChenExp.CShiftData
open Specs.YeChenExp.CPuzzleDef
open Specs.YeChenExp.CHeightDef
open Specs.YeChenExp.CEnergyDef
open Specs.YeChenExp.CMomentDef
open Specs.YeChenExp.COneShift
open Specs.YeChenExp.CFirstRow

private theorem sum_measure_le {ι : Type*} (S : Finset ι) (B : ι → Set ℂ)
    (μ : Measure ℂ) (hB : ∀ i ∈ S, MeasurableSet (B i))
    (X : Set ℂ) (hX : ∀ i ∈ S, B i ⊆ X) {Q : ℝ}
    (hm : ∀ w : ℂ, ((S.filter (fun i => w ∈ B i)).card : ℝ) ≤ Q) :
    ∑ i ∈ S, μ (B i) ≤ ENNReal.ofReal Q * μ X := by
  classical
  calc
    (∑ i ∈ S, μ (B i)) =
        ∫⁻ w, ∑ i ∈ S, (B i).indicator (fun _ => (1 : ℝ≥0∞)) w ∂μ := by
      rw [lintegral_finsetSum S
        (fun i hi => measurable_const.indicator (hB i hi))]
      exact Finset.sum_congr rfl (fun i hi => (lintegral_indicator_one (hB i hi)).symm)
    _ ≤ ∫⁻ w, X.indicator (fun _ => ENNReal.ofReal Q) w ∂μ := by
      apply lintegral_mono
      intro w
      by_cases hw : w ∈ X
      · rw [Set.indicator_of_mem hw]
        have h := ENNReal.ofReal_le_ofReal (hm w)
        simpa [Finset.sum_filter, Set.indicator_apply] using h
      · rw [Set.indicator_of_notMem hw]
        exact le_of_eq (Finset.sum_eq_zero fun i hi =>
          Set.indicator_of_notMem (fun h => hw (hX i hi h)) _)
    _ ≤ _ := lintegral_indicator_const_le X _


private theorem row_multiplicity {c : ℂ} {Γ : Set ℂ} {s : ShiftInterval}
    {g : ShiftProgression} {j b : ℕ} {p : ShiftParameters}
    {a θ K C : ℝ}
    (hcount : ∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m lo hi lo' hi' : ℕ)
      (η θ κ C₀ : ℝ) (V : Set ℂ) (S : Finset ℕ),
      0 < η → ShortIntervalMultiplicityBound c Γ x q m lo hi η p.M →
      lo ≤ lo' → lo' ≤ hi' → hi' ≤ hi → (hi' : ℝ) ≤ (1 + η) * (lo' : ℝ) →
      S ⊆ Finset.Icc lo' hi' → IsOpen V → IsSimplyConnected V → V ≠ univ →
      0 < θ → θ ≤ 1 → 0 < κ → κ ≤ K → Real.exp 1 ≤ C₀ →
      (∀ t ∈ S, 0 ∈ lagPiece c Γ x q m t ∧ lagPoint c x q t ∈ V ∧
        a * θ * conformalRadius V (lagPoint c x q t) ≤ lagRadius c Γ x q m t ∧
        lagRadius c Γ x q m t ≤ conformalRadius V (lagPoint c x q t)) →
      ∀ w, (↑(S.filter (fun t => w ∈ hyperbolicBall V
        (lagPoint c x q t) (ENNReal.ofReal (κ * θ)))).card : ℝ) ≤ C * Real.log (C₀ / θ))
    (ha : 0 < a) (hη : 0 < p.η) (hC₀ : Real.exp 1 ≤ p.C₀) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (hs : EnergyInterval c Γ s.x s.q s.m s.lo s.hi s.rStar)
    (hshort : ShortIntervalMultiplicityBound c Γ s.x s.q s.m s.lo s.hi p.η p.M)
    (hg : IsShiftProgression c Γ s g)
    (hb : b = shiftBlock g) (hbj : b ≤ j) (hjN : j + b ≤ g.N)
    (hlag : (shiftLag g (j + b) : ℝ) ≤ (1 + p.η) * shiftLag g j)
    (he : ∀ i, j - b ≤ i → i ≤ j → a * θ ≤ shiftRadiusRatio c Γ s g i b) :
    let V := shiftPiece c Γ s g j
    (∀ k ≤ b, shiftPoint c s g (j - k) ∈ V) ∧
    IsOpen V ∧ IsSimplyConnected V ∧ V ≠ univ ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ K → ∀ w : ℂ,
      (↑((Finset.range (b + 1)).filter (fun k =>
        w ∈ hyperbolicBall V (shiftPoint c s g (j - k))
          (ENNReal.ofReal (κ * θ)))).card : ℝ) ≤ C * Real.log (p.C₀ / θ) := by
  classical
  dsimp only
  have hl : StrictMono (shiftLag g) := by
    intro i i' hii'
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hii' hg.2.2.1) _
  have ht (i : ℕ) (hi : i ≤ g.N) := hg.2.2.2.2.2.1 i hi
  have hlo (i : ℕ) (hi : i ≤ g.N) : s.lo ≤ shiftLag g i :=
    (Nat.le_add_right ..).trans (Finset.mem_Icc.mp (ht i hi).1).1
  have hhi (i : ℕ) (hi : i ≤ g.N) : shiftLag g i ≤ s.hi :=
    (Finset.mem_Icc.mp (ht i hi).1).2
  have hz (i : ℕ) (hi : i ≤ g.N) :
      PuzzlePieceDefined c Γ (s.m + shiftLag g i) (shiftMark c s g i) :=
    hs.2.1 _ (ht i hi).2.1
  have hzero (i : ℕ) (hi : i ≤ g.N) : 0 ∈ shiftPiece c Γ s g i :=
    (ht i hi).2.2
  have hdom (i : ℕ) (hi : i ≤ g.N) :
      IsDomain (shiftPiece c Γ s g i) ∧ IsSimplyConnected (shiftPiece c Γ s g i) ∧
        shiftPiece c Γ s g i ≠ univ :=
    puzzlePiece_domain hs.1 (hz i hi)
  have hnest (i j' : ℕ) (hij : i ≤ j') (hj' : j' ≤ g.N) :
      shiftPiece c Γ s g j' ⊆ shiftPiece c Γ s g i :=
    puzzlePiece_nested hs.1 (Nat.add_le_add_left (hl.monotone hij) _)
      ⟨0, hzero j' hj', hzero i (hij.trans hj')⟩
  have hj : j ≤ g.N := by omega
  have hmark (i : ℕ) (hi : i ≤ g.N) : shiftMark c s g i ∈ shiftPiece c Γ s g i :=
    mem_connectedComponentIn (hz i hi)
  have hbetween (k : ℕ) (hk : k ≤ b) :
      j ≤ j - k + b ∧ j - k + b ≤ j + b := by omega
  have hmem (k : ℕ) (hk : k ≤ b) :
      shiftMark c s g (j - k + b) ∈ shiftPiece c Γ s g j := by
    have h := hbetween k hk
    have hi := h.2.trans hjN
    exact hnest _ _ h.1 hi (hmark _ hi)
  have hcr (i : ℕ) (hi : i ≤ g.N) {z : ℂ} (hz : z ∈ shiftPiece c Γ s g i) :
      IsRiemannComponent (shiftPiece c Γ s g i) z :=
    isRiemannComponent_of_domain (hdom i hi).1.2.1 (hdom i hi).2.1 (hdom i hi).2.2 hz
  have hcrmono (i j' : ℕ) (hij : i ≤ j') (hj' : j' ≤ g.N)
      {z : ℂ} (hz : z ∈ shiftPiece c Γ s g j') :
      conformalRadius (shiftPiece c Γ s g j') z ≤ conformalRadius (shiftPiece c Γ s g i) z := by
    have hsub := hnest i j' hij hj'
    have hU := hcr j' hj' hz
    have hV := hcr i (hij.trans hj') (hsub hz)
    have hhol : HolomorphicOn (connectedComponentIn (shiftPiece c Γ s g j') z) id :=
      ⟨hU.1.connectedComponentIn, fun _ _ => differentiableAt_id⟩
    simpa using conformalRadius_comp_le hU hV hhol
      (connectedComponentIn_mono z hsub : MapsTo id _ _)
  have hpoint (i : ℕ) : Specs.YeChenExp.CShiftData.shiftPoint c s g i =
      shiftMark c s g (i + b) := by
    rw [hb]
    rfl
  refine ⟨fun k hk => by simpa only [hpoint] using hmem k hk,
    (hdom j hj).1.2.1, (hdom j hj).2.1, (hdom j hj).2.2, ?_⟩
  intro κ hκ hκK w
  let B := Finset.range (b + 1)
  let lag := fun k : ℕ => shiftLag g (j - k + b)
  have hinj : Set.InjOn lag ↑B := by
    intro k hk k' hk' heq
    have hk₁ := Finset.mem_range.mp (show k ∈ B from hk)
    have hk₂ := Finset.mem_range.mp (show k' ∈ B from hk')
    have heq' := hl.injective heq
    omega
  let F := B.image lag
  have hF : F ⊆ Finset.Icc (shiftLag g j) (shiftLag g (j + b)) := by
    intro t ht'
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht'
    have hk' : k ≤ b := by have := Finset.mem_range.mp hk; omega
    exact Finset.mem_Icc.mpr ⟨hl.monotone (hbetween k hk').1, hl.monotone (hbetween k hk').2⟩
  have hbound := hcount c Γ s.x s.q s.m s.lo s.hi (shiftLag g j) (shiftLag g (j + b))
    p.η θ κ p.C₀ (shiftPiece c Γ s g j) F hη hshort (hlo j hj)
    (hl.monotone (by omega)) (hhi _ hjN) hlag hF (hdom j hj).1.2.1
    (hdom j hj).2.1 (hdom j hj).2.2 hθ hθ₁ hκ hκK hC₀
  have hbound' := hbound (by
    intro t ht'
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ht'
    have hk' : k ≤ b := by have := Finset.mem_range.mp hk; omega
    have hkj := hbetween k hk'
    have hi : j - k + b ≤ g.N := hkj.2.trans hjN
    have hm := hmark _ hi
    have hpos := conformalRadius_pos (hcr (j-k) (by omega) (hnest _ _ (by omega) hi hm))
    have hratio := he (j-k) (by omega) (by omega)
    simp only [shiftRadiusRatio] at hratio
    change a * θ ≤ conformalRadius (shiftPiece c Γ s g (j-k+b))
      (shiftMark c s g (j-k+b)) /
        conformalRadius (shiftPiece c Γ s g (j-k)) (shiftMark c s g (j-k+b)) at hratio
    refine ⟨hzero _ hi, hmem k hk', ?_, hcrmono j _ hkj.1 hi hm⟩
    exact (mul_le_mul_of_nonneg_left
      (hcrmono (j-k) j (by omega) hj (hmem k hk')) (mul_pos ha hθ).le).trans ((le_div_iff₀ hpos).mp hratio)) w
  have heq : (B.filter (fun k => w ∈ hyperbolicBall (shiftPiece c Γ s g j)
      (shiftPoint c s g (j-k)) (ENNReal.ofReal (κ * θ)))).image lag =
      F.filter (fun t => w ∈ hyperbolicBall (shiftPiece c Γ s g j)
        (lagPoint c s.x s.q t) (ENNReal.ofReal (κ * θ))) := by
    ext t
    simp only [Finset.mem_image, Finset.mem_filter, F]
    constructor
    · rintro ⟨k, ⟨hk, hw⟩, rfl⟩
      exact ⟨⟨k, hk, rfl⟩, by simpa only [lag, hpoint, Specs.YeChenExp.CShiftData.shiftMark] using hw⟩
    · rintro ⟨⟨k, hk, rfl⟩, hw⟩
      exact ⟨k, ⟨hk, by simpa only [lag, hpoint, Specs.YeChenExp.CShiftData.shiftMark] using hw⟩, rfl⟩
  rw [← heq, Finset.card_image_of_injOn (hinj.mono (by
    intro k hk
    exact (Finset.mem_filter.mp hk).1))] at hbound'
  exact hbound'

open private plane_cover_of_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private disk_distance_lt_real_iff density_disk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
open private ball_simplyConnected ball_proper from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
open private weightedArea_aemeasurable from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CMass

private theorem ball_in_small_hyperbolicBall {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    {w : ℂ} (hw : w ∈ Metric.ball 0 (s / 4)) :
    w ∈ hyperbolicBall unitDisk 0 (ENNReal.ofReal s) := by
  have hr : ‖w‖ < s / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hw
  have h1 : ‖w‖ < 1 := by linarith
  have hd : w ∈ unitDisk := by simpa [unitDisk, Specs.YeChenExp.Base.unitDisk,
    Specs.YeChenExp.Base.disk, Metric.mem_ball, dist_zero_right] using h1
  change Specs.YeChenExp.Geometry.hyperbolicDistance _ _ _ < ENNReal.ofReal s
  rw [hyperbolicDistance_unitDisk (Metric.mem_ball_self zero_lt_one) hd]
  have hphi : DiskPhi 0 w = w := by simp [DiskPhi]
  rw [hphi, ENNReal.ofReal_lt_ofReal_iff hs, Real.artanh_eq_half_log
    ⟨by linarith [norm_nonneg w], h1.le⟩]
  have hp : 0 < (1 + ‖w‖) / (1 - ‖w‖) := by positivity
  have hlog := Real.log_le_sub_one_of_pos hp
  have hdiv : (1 + ‖w‖) / (1 - ‖w‖) ≤ 1 + 4 * ‖w‖ := by
    apply (div_le_iff₀ (sub_pos.mpr h1)).2
    nlinarith [mul_nonneg (norm_nonneg w) (show 0 ≤ 1 - 2 * ‖w‖ by linarith)]
  linarith

private theorem row_ball_chart {V : Set ℂ} {y : ℂ} (hVo : IsOpen V)
    (hVs : IsSimplyConnected V) (hVp : V ≠ univ) (hy : y ∈ V) (s : ℝ) :
    let f := (normalizedRiemannPair V y).1
    let g := (normalizedRiemannPair V y).2
    BiholomorphicPair unitDisk V f g ∧ f 0 = y ∧
    hyperbolicBall V y (ENNReal.ofReal s) =
      f '' Metric.ball 0 (Real.tanh (s / 2)) ∧
    IsOpen (hyperbolicBall V y (ENNReal.ofReal s)) ∧
    hyperbolicBall V y (ENNReal.ofReal s) ⊆ V := by
  dsimp only
  let f := (normalizedRiemannPair V y).1
  let g := (normalizedRiemannPair V y).2
  obtain ⟨_, hpair, h0, _⟩ := normalized_riemann_pair
    (isRiemannComponent_of_domain hVo hVs hVp hy)
  have hc := hVs.isPathConnected.isConnected.2.connectedComponentIn hy
  have hcover := plane_cover_of_pair hpair
  rw [hc] at hpair
  have hB := hyperbolicBall_image hVo ⟨hcover, h0⟩ (ENNReal.ofReal s)
  have hrad : Metric.ball (0 : ℂ) (Real.tanh (s / 2)) ⊆ unitDisk :=
    Metric.ball_subset_ball (Real.tanh_lt_one _).le
  have hball : hyperbolicBall unitDisk 0 (ENNReal.ofReal s) =
      Metric.ball 0 (Real.tanh (s / 2)) := by
    ext w
    simpa [hyperbolicBall, Specs.YeChenExp.Geometry.hyperbolicBall, Metric.mem_ball,
      dist_zero_right] using (disk_distance_lt_real_iff (z := w) (r := s))
  change Specs.YeChenExp.Geometry.hyperbolicBall _ _ _ = _ at hball
  rw [hball] at hB
  change hyperbolicBall V y (ENNReal.ofReal s) = f '' _ at hB
  refine ⟨hpair, h0, hB, ?_, ?_⟩
  · change BiholomorphicPair unitDisk V f g at hpair
    have he : f '' Metric.ball 0 (Real.tanh (s / 2)) =
        V ∩ g ⁻¹' Metric.ball 0 (Real.tanh (s / 2)) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hpair.2.2.1 (hrad hw), by
          change g (f w) ∈ Metric.ball (0 : ℂ) (Real.tanh (s / 2))
          rwa [hpair.2.2.2.2.1 (hrad hw)]⟩
      · rintro ⟨hz, hg⟩
        exact ⟨g z, hg, hpair.2.2.2.2.2 hz⟩
    rw [hB, he]
    exact (show ContinuousOn g V from fun z hz =>
      (hpair.2.1.2 z hz).continuousAt.continuousWithinAt).isOpen_inter_preimage hVo Metric.isOpen_ball
  · rw [hB]
    exact Set.image_subset_iff.mpr (fun w hw => hpair.2.2.1 (hrad hw))

open Specs.YeChenExp.CWeightedDef (greenWeightedArea)

private theorem far_ball_mass {V : Set ℂ} {x y : ℂ} (hVo : IsOpen V)
    (hVs : IsSimplyConnected V) (hVp : V ≠ univ) (hx : x ∈ V) (hy : y ∈ V)
    {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (hfar : x ∉ hyperbolicBall V y (ENNReal.ofReal s)) :
    ENNReal.ofReal ((Real.pi / 144) * s ^ 2 * (green V x y).toReal ^ 2) ≤
      greenWeightedArea V x 2 (hyperbolicBall V y (ENNReal.ofReal s)) := by
  let B := hyperbolicBall V y (ENNReal.ofReal s)
  let f := (normalizedRiemannPair V y).1
  let g := (normalizedRiemannPair V y).2
  obtain ⟨hp, h0, hB, hBo, _⟩ := row_ball_chart hVo hVs hVp hy s
  change BiholomorphicPair unitDisk V f g at hp
  change f 0 = y at h0
  change B = f '' _ at hB
  have hmaps {w : ℂ} (hw : w ∈ Metric.ball 0 (s / 4)) : f w ∈ B := by
    have hw' := ball_in_small_hyperbolicBall hs hs₁ hw
    rw [hB]
    refine ⟨w, ?_, rfl⟩
    exact Metric.mem_ball.mpr (by simpa only [dist_zero_right] using
      (disk_distance_lt_real_iff.mp hw'))
  have hD : Metric.ball (0 : ℂ) (s / 4) ⊆ unitDisk :=
    Metric.ball_subset_ball (by linarith)
  have hxo := hp.2.2.2.1 hx
  have hfx := hp.2.2.2.2.2 hx
  let A := Metric.ball (0 : ℂ) (s / 8)
  have hA : A ⊆ Metric.ball 0 (s / 4) := Metric.ball_subset_ball (by linarith)
  have havoid (w : ℂ) (hw : w ∈ Metric.ball 0 (s / 4)) : w ≠ g x := by
    rintro rfl
    exact hfar (hfx ▸ hmaps hw)
  have hDsc : IsSimplyConnected unitDisk := ball_simplyConnected 0 zero_lt_one
  have hDo : IsOpen unitDisk := Metric.isOpen_ball
  have hDp : unitDisk ≠ univ := ball_proper 0 1
  have hG := isRiemannComponent_of_domain hDo hDsc hDp hxo
  have hcomp := hDsc.isPathConnected.isConnected.2.connectedComponentIn hxo
  have hH := planeGreen_harmonic hG
  rw [hcomp] at hH
  let u : ℂ → ℝ := fun w => (green unitDisk (g x) w).toReal
  have hH' : HarmonicOn (Metric.ball 0 (s / 4)) u :=
    ⟨Metric.isOpen_ball, hH.2.1.mono (fun w hw => ⟨hD hw, havoid w hw⟩),
      fun w hw => hH.2.2 w ⟨hD hw, havoid w hw⟩⟩
  have hu (w : ℂ) (hw : w ∈ A) : u 0 / 3 ≤ u w := by
    have ht := (harnack_disk u 0 (s / 4) (by positivity) hH'
      (fun _ _ => ENNReal.toReal_nonneg) w (hA hw)).1
    have hn : ‖w - 0‖ < s / 8 := by simpa [A, Metric.mem_ball, dist_eq_norm] using hw
    have hc : (1 / 3 : ℝ) ≤ (s / 4 - ‖w - 0‖) / (s / 4 + ‖w - 0‖) := by
      apply (le_div_iff₀ (by positivity)).2
      linarith
    calc
      u 0 / 3 = (1 / 3) * u 0 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc ENNReal.toReal_nonneg).trans ht
  have hval : u 0 = (green V x y).toReal := by
    have h0D : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self zero_lt_one
    have hU := isRiemannComponent_of_domain hVo hVs hVp hx
    have hVc := hVs.isPathConnected.isConnected.2.connectedComponentIn hx
    have hbi : IsBiholomorphism (connectedComponentIn unitDisk (g x))
        (connectedComponentIn V (f (g x))) f := by
      rw [hfx, hVc, hcomp]
      exact ⟨g, hp⟩
    have h := planeGreenExtended_biholomorphic (f := f) hG (by rw [hfx]; exact hU) hbi
      (by rwa [hcomp] : (0 : ℂ) ∈ connectedComponentIn unitDisk (g x))
    rw [hfx, h0] at h
    exact congrArg ENNReal.toReal h.symm
  have hm := greenWeightedArea_map (F := f) (y := g x) 2 hDo hDsc hDp
    hVo hVs hVp hxo ⟨g, hp⟩
  have hcont : ContinuousOn f unitDisk := fun w hw =>
    (hp.1.2 w hw).continuousAt.continuousWithinAt
  have hmB := congrArg (fun m : Measure ℂ => m B) hm
  rw [Measure.map_apply_of_aemeasurable (weightedArea_aemeasurable hDo hcont _ _) hBo.measurableSet,
    hfx, greenWeightedArea_apply unitDisk (g x) 2 _ hDo] at hmB
  rw [← hmB]
  let W := fun w : ℂ => ENNReal.ofReal (Real.rpow (u w) 2 * hyperbolicDensity unitDisk w ^ 2)
  have hsub : A ⊆ f ⁻¹' B ∩ (unitDisk \ {g x}) :=
    fun w hw => ⟨hmaps (hA hw), hD (hA hw), havoid w (hA hw)⟩
  have hpoint (w : ℂ) (hw : w ∈ A) :
      ENNReal.ofReal (4 * (u 0 / 3) ^ 2) ≤ W w := by
    have hd := hD (hA hw)
    have hnorm : ‖w‖ < 1 := by
      simpa [unitDisk, Specs.YeChenExp.Base.unitDisk, Specs.YeChenExp.Base.disk,
        Metric.mem_ball, dist_zero_right] using hd
    have hpos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hrho : 2 ≤ hyperbolicDensity unitDisk w := by
      rw [density_disk hd]
      exact (le_div_iff₀ hpos).2 (by nlinarith)
    change _ ≤ ENNReal.ofReal (Real.rpow (u w) 2 * hyperbolicDensity unitDisk w ^ 2)
    rw [show Real.rpow (u w) 2 = (u w) ^ (2 : ℕ) from Real.rpow_two _]
    apply ENNReal.ofReal_le_ofReal
    calc
      4 * (u 0 / 3) ^ 2 = (u 0 / 3) ^ 2 * (2 : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (div_nonneg ENNReal.toReal_nonneg
        (by norm_num)) (hu w hw) 2) (pow_le_pow_left₀ (by norm_num) hrho 2)
        (sq_nonneg _) (sq_nonneg _)
  calc
    _ = ∫⁻ _ in A, ENNReal.ofReal (4 * (u 0 / 3) ^ 2) ∂Specs.YeChenExp.Base.planeArea := by
      rw [setLIntegral_const, show Specs.YeChenExp.Base.planeArea A =
        ENNReal.ofReal (Real.pi * (s / 8) ^ 2) by
          rw [show Specs.YeChenExp.Base.planeArea A = volume A from rfl, Complex.volume_ball,
            ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (sq_nonneg _), NNReal.coe_real_pi]
          exact congrArg ENNReal.ofReal (mul_comm _ _)]
      rw [← ENNReal.ofReal_mul (by positivity), hval]
      congr 1
      ring
    _ ≤ ∫⁻ w in A, W w ∂Specs.YeChenExp.Base.planeArea :=
      lintegral_mono_ae ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).mpr
        (ae_of_all _ hpoint))
    _ ≤ _ := lintegral_mono_set hsub

open private green_finite_of_ne from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green

/-- For the near centers, the multiplicity bound can be evaluated at the pole itself. -/
private theorem truncated_row_sum {ι : Type*} (I : Finset ι) {V : Set ℂ} {x : ℂ}
    (y : ι → ℂ) (ho : IsOpen V) (hc : IsSimplyConnected V) (hp : V ≠ univ)
    (hx : x ∈ V) (hy : ∀ i ∈ I, y i ∈ V) {s L Q : ℝ}
    (hs : 0 < s) (hs₁ : s ≤ 1) (hL : 0 ≤ L) (hQ : 0 ≤ Q)
    (hcount : ∀ w : ℂ,
      (↑(I.filter (fun i => w ∈ hyperbolicBall V (y i) (ENNReal.ofReal s))).card : ℝ) ≤ Q) :
    (∑ i ∈ I, (min (green V x (y i)) (ENNReal.ofReal L)).toReal ^ 2) ≤
      Q * L ^ 2 + (144 / Real.pi) * (greenWeightedMass 2).toReal * s⁻¹ ^ 2 * Q := by
  classical
  let B := fun i => hyperbolicBall V (y i) (ENNReal.ofReal s)
  let Inear := I.filter (fun i => x ∈ B i)
  let Ifar := I.filter (fun i => x ∉ B i)
  let T := fun i => (min (green V x (y i)) (ENNReal.ofReal L)).toReal ^ 2
  let μ := greenWeightedArea V x 2
  have hnear : ∑ i ∈ Inear, T i ≤ Q * L ^ 2 := by
    calc
      _ ≤ ∑ _i ∈ Inear, L ^ 2 := Finset.sum_le_sum fun i _ => by
        apply pow_le_pow_left₀ ENNReal.toReal_nonneg _ 2
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (min_le_right (green V x (y i))
          (ENNReal.ofReal L))).trans_eq (ENNReal.toReal_ofReal hL)
      _ = (Inear.card : ℝ) * L ^ 2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcount x) (sq_nonneg _)
  have hB (i : ι) (hi : i ∈ I) : IsOpen (B i) ∧ B i ⊆ V := by
    obtain ⟨_, _, _, hB⟩ := row_ball_chart ho hc hp (hy i hi) s
    exact hB
  have hF : Ifar ⊆ I := Finset.filter_subset _ _
  have hmass := sum_measure_le Ifar B μ
    (fun i hi => (hB i (hF hi)).1.measurableSet) V
    (fun i hi => (hB i (hF hi)).2) (fun w =>
      (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hF))).trans (hcount w))
  have hlocal (i : ι) (hi : i ∈ Ifar) :
      ENNReal.ofReal ((Real.pi / 144) * s ^ 2 * T i) ≤ μ (B i) := by
    have hi' := Finset.mem_filter.mp hi
    have hfar := hi'.2
    have hne : y i ≠ x := by
      intro he
      obtain ⟨_, h0, hchart, _, _⟩ := row_ball_chart ho hc hp (hy i hi'.1) s
      have hball := hchart ▸ (show (normalizedRiemannPair V (y i)).1 0 ∈
          (normalizedRiemannPair V (y i)).1 '' Metric.ball 0 (Real.tanh (s / 2)) from
        ⟨0, Metric.mem_ball.mpr (by simpa only [dist_zero_right] using
          (disk_distance_lt_real_iff.mp (ball_in_small_hyperbolicBall hs hs₁
            (Metric.mem_ball_self (by positivity))))), rfl⟩)
      exact hfar (he ▸ h0 ▸ hball)
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ ENNReal.toReal_nonneg
        (ENNReal.toReal_mono (green_finite_of_ne (U := V) hne) (min_le_left _ _)) 2)
      (by positivity))).trans (far_ball_mass ho hc hp hx (hy i hi'.1) hs hs₁ hfar)
  have htotal := (Finset.sum_le_sum hlocal).trans hmass
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), ← Finset.mul_sum,
    show μ V = greenWeightedMass 2 from greenWeightedArea_mass 2 ho hc hp hx] at htotal
  have hfinite : greenWeightedMass 2 ≠ ⊤ :=
    ((greenWeightedMass_lt_top 2).mpr (by norm_num)).ne
  have hf := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite) htotal
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hQ, ENNReal.toReal_ofReal (by positivity)] at hf
  have hpos : 0 < Real.pi / 144 * s ^ 2 := by positivity
  have hfar : ∑ i ∈ Ifar, T i ≤ (144 / Real.pi) * (greenWeightedMass 2).toReal * s⁻¹ ^ 2 * Q := by
    calc
      _ ≤ (Q * (greenWeightedMass 2).toReal) / (Real.pi / 144 * s ^ 2) :=
        (le_div_iff₀ hpos).mpr (by simpa only [mul_comm] using hf)
      _ = _ := by field_simp [Real.pi_ne_zero, hs.ne']
  rw [← Finset.sum_filter_add_sum_filter_not I (fun i => x ∈ B i) T]
  exact add_le_add hnear hfar

theorem first_row : first_row_type := by
  classical
  intro a ha
  obtain ⟨K, hK, hcount⟩ := commonDomain_multiplicity a ha
  let κ₀ := min K 1
  have hκ₀ : 0 < κ₀ := lt_min hK zero_lt_one
  refine ⟨κ₀, hκ₀, ?_⟩
  intro M hM
  obtain ⟨Ccount, hCcount, hcount⟩ := hcount M hM
  let Cmass := (144 / Real.pi) * (greenWeightedMass 2).toReal * κ₀⁻¹ ^ 2
  have hCmass : 0 ≤ Cmass := by dsimp [Cmass]; positivity
  let C := Ccount * (1 + Cmass)
  have hC : 0 < C := mul_pos hCcount (by linarith)
  refine ⟨C, hC, ?_⟩
  intro p c Γ s g
  dsimp only
  intro hpM hη hC₀ hθ hθ₁ hs hshort hg hmid hbj hjN hlag hratio
  let b := shiftBlock g
  let j := shiftMiddleFirst c Γ s g
  let θ := shiftTheta p c Γ s
  let L := shiftLog p c Γ s
  let V := shiftPiece c Γ s g j
  let z := shiftPoint c s g
  have hmid' : (shiftMiddle c Γ s g).Nonempty := hmid
  have hjmem : j ∈ shiftMiddle c Γ s g := by
    change Specs.YeChenExp.CShiftData.shiftMiddleFirst c Γ s g ∈ _
    rw [Specs.YeChenExp.CShiftData.shiftMiddleFirst, dite_eq_left hmid']
    exact Finset.min'_mem _ hmid'
  have hL : 0 ≤ L := by
    refine Real.log_nonneg ((le_div_iff₀ hθ).mpr ?_)
    simp only [one_mul]
    exact hθ₁.trans ((Real.one_le_exp_iff.mpr zero_le_one).trans hC₀)
  obtain ⟨hz, ho, hc, hp, hm⟩ := row_multiplicity (p := p) (θ := θ)
    (j := j) (b := b) (by rw [hpM]; exact hcount) ha hη hC₀ hθ hθ₁
    hs hshort hg rfl hbj hjN hlag hratio
  have hCC : Ccount ≤ C := by dsimp [C]; nlinarith
  refine ⟨fun κ hk hk' w => (hm κ hk (hk'.trans (min_le_left _ _)) w).trans
    (mul_le_mul_of_nonneg_right hCC hL), ?_⟩
  let I := Finset.Icc 1 b
  have hI : I ⊆ Finset.range (b + 1) := fun k hk =>
    Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
  let r := κ₀ * θ
  have hr : 0 < r := mul_pos hκ₀ hθ
  have hr₁ : r ≤ 1 := by
    calc
      r ≤ 1 * θ := mul_le_mul_of_nonneg_right (min_le_right _ _) hθ.le
      _ ≤ 1 := by simpa using hθ₁
  have hsum := truncated_row_sum I (fun k => z (j-k)) ho hc hp (by simpa using hz 0 (by omega))
    (fun k hk => hz k (Finset.mem_Icc.mp hk).2) hr hr₁ hL (mul_nonneg hCcount.le hL)
    (fun w => (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hI))).trans
      (hm κ₀ hκ₀ (min_le_left _ _) w))
  change ∑ k ∈ I, (min (momentLagGreen c Γ s g j k) (ENNReal.ofReal L)).toReal ^ 2 ≤ _
  simp only [momentLagGreen, ite_eq_left hjmem]
  refine hsum.trans ?_
  have hinv : r⁻¹ ^ 2 = κ₀⁻¹ ^ 2 * θ⁻¹ ^ 2 := by
    simp [r, mul_pow, mul_comm]
  rw [hinv]
  have ht : 0 ≤ θ⁻¹ ^ 2 * L := mul_nonneg (sq_nonneg _) hL
  calc
    _ = Ccount * L ^ 3 + (Ccount * Cmass) * (θ⁻¹ ^ 2 * L) := by
      dsimp [Cmass]
      ring
    _ ≤ C * L ^ 3 + C * (θ⁻¹ ^ 2 * L) :=
      add_le_add (mul_le_mul_of_nonneg_right hCC (pow_nonneg hL _))
        (mul_le_mul_of_nonneg_right (by dsimp [C]; nlinarith) ht)
    _ = _ := by ring

theorem first_row_middle_family : first_row_middle_family_type := by
  obtain ⟨ε, δ, j₀, hε, hδ, hj₀, hshift⟩ := one_shift_middle_family
  refine ⟨ε, δ, j₀, hε, hδ, hj₀, ?_⟩
  intro E₀ M hE₀ hM
  obtain ⟨a, Cshift, ha, hCshift, hshift⟩ := hshift E₀ hE₀
  obtain ⟨κ₀, hκ₀, hrow⟩ := first_row a ha
  obtain ⟨C, hC, hrow⟩ := hrow M hM
  refine ⟨a, Cshift, κ₀, C, ha, hCshift, hκ₀, hC, ?_⟩
  intro l p cs Γs S hcomp hpE hpM hpj
  obtain ⟨g, hg, henergy⟩ := hshift l p cs Γs S hcomp hpE hpj
  refine ⟨g, ?_, henergy⟩
  filter_upwards [hg] with n hn
  dsimp only at hn ⊢
  obtain ⟨hT, hp, hcover, hmid, hmove, hshort, hcharts⟩ := hn
  refine ⟨hT, hp, hcover, hmid, hmove, hshort, hcharts, ?_⟩
  let c := cs n
  let Γ := Γs n
  let s := S n
  let h := g n
  let b := shiftBlock h
  let K := shiftMax p c Γ s + 2
  let j₁ := shiftMiddleFirst c Γ s h
  let j₂ := shiftMiddleLast c Γ s h
  have hj₁ : j₁ ∈ shiftMiddle c Γ s h := by
    change Specs.YeChenExp.CShiftData.shiftMiddleFirst c Γ s h ∈ _
    rw [Specs.YeChenExp.CShiftData.shiftMiddleFirst, dite_eq_left hmid]
    exact Finset.min'_mem _ hmid
  have hj₁₂ : j₁ ≤ j₂ := by
    change j₁ ≤ Specs.YeChenExp.CShiftData.shiftMiddleLast c Γ s h
    rw [Specs.YeChenExp.CShiftData.shiftMiddleLast, dite_eq_left hmid]
    exact Finset.le_max' _ _ hj₁
  have hKb : b ≤ K * b := by
    calc
      b = 1 * b := (one_mul b).symm
      _ ≤ K * b := Nat.mul_le_mul_right b (by dsimp [K]; omega)
  have hroom := hmove j₁ hj₁
  have hb₁ : b ≤ j₁ := hKb.trans hroom.1
  have h₁N : j₁ + b ≤ h.N := (Nat.add_le_add_left hKb j₁).trans hroom.2
  have hlag := hshort j₁ (j₁ + b) (Nat.sub_le ..) (Nat.le_add_right ..) h₁N
    (by simpa only [Nat.add_sub_cancel_left] using hKb)
  obtain ⟨χ, _, hbounds⟩ := hcharts
  obtain ⟨hE₀', hη, _, _, hC₀, _, hdata, _, _⟩ := hcomp
  obtain ⟨hs, _, hcount, _, hE, hEmax, _⟩ := hdata n
  have hθ : 0 < shiftTheta p c Γ s := div_pos hE (by linarith)
  have hθ₁ : shiftTheta p c Γ s ≤ 1 := (div_le_one (by linarith)).mpr hEmax
  exact hrow p c Γ s h hpM hη hC₀ hθ hθ₁ hs hcount hp hmid hb₁ h₁N hlag
    (fun i hi hij => (hbounds.2.2 i hi
      (hij.trans (hj₁₂.trans (Nat.le_add_right j₂ b)))).2.2)

theorem first_row_middle : first_row_middle_type := by
  obtain ⟨ε, δ, j₀, hε, hδ, hj₀, hfamily⟩ := first_row_middle_family
  refine ⟨ε, δ, j₀, hε, hδ, hj₀, ?_⟩
  intro E₀ M hE₀ hM
  obtain ⟨a, Cshift, κ₀, C, ha, hCshift, hκ₀, hC, hfamily⟩ := hfamily E₀ M hE₀ hM
  refine ⟨a, Cshift, κ₀, C, ha, hCshift, hκ₀, hC, ?_⟩
  intro l p c Γ S hcomp hpE hpM hpj
  exact hfamily l p (fun _ => c) (fun _ => Γ) S hcomp hpE hpM hpj

end YeChenExp
