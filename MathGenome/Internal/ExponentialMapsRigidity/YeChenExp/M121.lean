import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M121
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCompactWitness
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MMaxDepth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHalf
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CBlowup
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.KoebeLimit
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Orbit
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MCompactWitness
noncomputable section

open Filter Set Function Metric MeasureTheory D12Complex
open scoped Topology Function ENNReal YeChenExp

namespace YeChenExp

open Specs.YeChenExp.MCompactSetup (CompactData)
open Specs.YeChenExp.MRecordAnnulus
open Specs.YeChenExp.MMaxDepth (depthObjective)
open Specs.YeChenExp.CReturnDef (returnHeight)
open Specs.YeChenExp.CAnnulusDef (annulusPhi annulusInnerDisk)
open Specs.YeChenExp.CRotation (returnRotation)
open private deriv_ne_zero_of_univalent from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.InverseLimit

private theorem consecutive_records {c : ℂ} {μ : ℂ → ℂ} (d : CompactData c μ) :
    ∃ p T : ℕ → ℕ, (∀ n, n < p n) ∧ ∀ n, ConsecutiveBackwardRecords d (p n) (T n) := by
  classical
  choose p hp hrec using (fun N => backward_records_unbounded d N)
  have hex (n : ℕ) : ∃ j, p n < j ∧ StrictBackwardRecord d j :=
    backward_records_unbounded d (p n)
  refine ⟨p, fun n => Nat.find (hex n), hp, fun n =>
    ⟨hrec n, (Nat.find_spec (hex n)).2, (Nat.find_spec (hex n)).1, ?_⟩⟩
  intro j hj hj' h
  exact Nat.find_min (hex n) hj' ⟨hj, h⟩

private theorem max_depth_disk_bound {D : Set ℂ} {x z : ℂ} {R r : ℝ} {Y : ℂ}
    (hD : IsOpen D) (hproper : D ≠ univ) (hR : 0 < R)
    (hboundary : R = infDist z (frontier D)) (hr : 0 < r)
    (hmax : ∀ w ∈ closure D, depthObjective D x w ≤ depthObjective D x z)
    (hsub : closedBall (z + (R : ℂ) * Y) (R * r) ⊆ D) :
    r ≤ 1 + ‖Y‖ / 2 := by
  let y := z + (R : ℂ) * Y
  have hy : y ∈ D := hsub (mem_closedBall_self (mul_nonneg hR.le hr.le))
  obtain ⟨w, hw, _⟩ := exists_mem_frontier_infDist_compl_eq_dist hy hproper
  have hdist : R * r ≤ infDist y (frontier D) := by
    apply (le_infDist ⟨w, hw⟩).2
    intro v hv
    by_contra! hlt
    have hvD := hsub (show v ∈ closedBall y (R * r) from by
      rw [mem_closedBall, dist_comm]
      exact hlt.le)
    exact (show v ∉ D from by
      rw [frontier, hD.interior_eq] at hv
      exact hv.2) hvD
  have htri := dist_triangle y z x
  have hm := hmax y (subset_closure hy)
  unfold depthObjective at hm
  have hyz : dist y z = R * ‖Y‖ := by
    rw [dist_eq_norm, show y - z = (R : ℂ) * Y by simp [y], norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  rw [← hboundary] at hm
  rw [hyz] at htri
  apply le_of_mul_le_mul_left _ hR
  nlinarith only [hdist, hm, htri]

private theorem affine_half_plane_large_ball {A B : ℂ} (hA : A ≠ 0) :
    ∃ Y : ℂ, ∃ r : ℝ, 1 + ‖Y‖ / 2 < r ∧
      closedBall Y r ⊆ (fun V : ℂ => A * V + B) '' depthHalfPlane := by
  let t : ℝ := (8 + 2 * ‖B‖) / ‖A‖
  let Y : ℂ := A * (t : ℂ) + B
  let r : ℝ := 3 * (t * ‖A‖) / 4
  have hAn : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have ht : 0 < t := div_pos (by positivity) hAn
  have htA : t * ‖A‖ = 8 + 2 * ‖B‖ := div_mul_cancel₀ _ hAn.ne'
  refine ⟨Y, r, ?_, ?_⟩
  · have hb := norm_add_le (A * (t : ℂ)) B
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, mul_comm ‖A‖] at hb
    dsimp [Y, r]
    rw [htA] at hb ⊢
    linarith
  · intro w hw
    let E := (w - Y) / A
    have hE : ‖E‖ ≤ 3 * t / 4 := by
      have h := mem_closedBall.mp hw
      rw [dist_eq_norm] at h
      change ‖(w - Y) / A‖ ≤ _
      rw [norm_div]
      apply (div_le_iff₀ hAn).2
      change ‖w - Y‖ ≤ _
      calc
        ‖w - Y‖ ≤ r := h
        _ = (3 * t / 4) * ‖A‖ := by dsimp [r]; ring
    refine ⟨(t : ℂ) + E, ?_, ?_⟩
    · simp only [depthHalfPlane, Specs.YeChenExp.CDepthDef.depthHalfPlane,
        mem_ofPred_eq, Complex.add_re, Complex.ofReal_re]
      have ha := Complex.abs_re_le_norm E
      linarith [(abs_le.mp (ha.trans hE)).1]
    · change A * ((t : ℂ) + E) + B = w
      have he : A * E = w - Y := by
        dsimp [E]
        rw [mul_comm, div_mul_cancel₀ _ hA]
      rw [mul_add, he]
      dsimp [Y]
      ring


open private affine_holomorphic from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CBlowup
open private component_nonconstant from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.FieldLaws

private theorem bounded_field_representative {c : ℂ} {μ : ℂ → ℂ}
    (d : CompactData c μ) :
    ∃ ν : ℂ → ℂ, AEMeasurable ν planeArea ∧ (∀ z, ‖ν z‖ ≤ 1) ∧
      IsLebesguePoint ν d.x ∧ ‖ν d.x‖ = 1 ∧ InvariantCoefficient (Specs.YeChenExp.Exp.f c) ν := by
  let ν := fun z => if ‖μ z‖ ≤ 1 then μ z else 0
  obtain ⟨hm, E, _, _, _, hE⟩ := d.standing.2.2.2.1
  have he : ν =ᵐ[planeArea] μ := by
    filter_upwards [hE] with z hz
    change ‖μ z‖ = E.indicator (fun _ => (1 : ℝ)) z at hz
    have hb : ‖μ z‖ ≤ 1 := by by_cases hzE : z ∈ E <;> simp [hz, hzE]
    exact ite_eq_left hb
  have hx : ν d.x = μ d.x := ite_eq_left (le_of_eq d.norm_coefficient)
  refine ⟨ν, hm.congr he.symm, ?_, ?_, hx ▸ d.norm_coefficient, ?_⟩
  · intro z
    dsimp [ν]
    split <;> simp_all
  · obtain ⟨⟨r, hr, hi⟩, hL⟩ := d.lebesgue_point
    refine ⟨⟨r, hr, hi.congr (ae_restrict_of_ae he.symm)⟩, ?_⟩
    convert hL using 1
    funext r
    unfold Specs.YeChenExp.Field.meanNormError
    rw [hx]
    congr 1
    exact integral_congr_ae ((ae_restrict_of_ae he).mono fun _ hz =>
      congrArg (fun w : ℂ => ‖w - μ d.x‖) hz)
  · have hf : ConformalOn univ (Specs.YeChenExp.Exp.f c) := by
      have h := iterate_conformal (c := c) d.standing.1 1
      rw [Function.iterate_one] at h
      exact h
    have he' := pullback_congr_ae univ univ (Specs.YeChenExp.Exp.f c) ν μ hf.1
      (component_nonconstant hf.1.1 hf.2) MeasurableSet.univ.nullMeasurableSet
      (mapsTo_univ _ _) (ae_restrict_of_ae he)
    rw [Measure.restrict_univ] at he'
    exact he'.trans (d.standing.2.2.2.2.trans he.symm)

private theorem marked_chart_derivative_bounds {D : Set ℂ} {P I : ℂ → ℂ} {z : ℂ}
    (hp : BiholomorphicPair 𝔻 D P I) (hproper : D ≠ univ) (hz : z ∈ D)
    (hP : P 0 = z) :
    infDist z (frontier D) ≤ ‖deriv P 0‖ ∧
      ‖deriv P 0‖ ≤ 4 * infDist z (frontier D) := by
  let : ContractibleSpace (𝔻 : Set ℂ) := Metric.contractibleSpace_ball zero_lt_one
  have hsc : IsSimplyConnected D :=
    (D12Complex.PlanarEquivalences.biholomorphicPairHomeomorph hp).symm.toHomotopyEquiv.simplyConnectedSpace
  have hc : connectedComponentIn D z = D :=
    hsc.isPathConnected.isConnected.isPreconnected.connectedComponentIn hz
  have hrad := conformalRadius_eq_norm_deriv
    (isRiemannComponent_of_domain hp.2.1.1 hsc hproper hz) (hc.symm ▸ hp) hP
  rw [← hrad]
  exact conformalRadius_boundary_bounds hp.2.1.1 hsc hproper hz

private theorem normalized_disks_contradiction {c : ℂ} {μ : ℂ → ℂ}
    (d : CompactData c μ) (ultra : FreeUltrafilter)
    (D : ℕ → Set ℂ) (φ inv : ℕ → ℂ → ℂ) (H : ℕ → ℝ) (z : ℕ → ℂ)
    (σ : ℤ) (p : ℕ → ℕ) (R : ℕ → ℝ)
    (hD : DepthDiskFamily (freeFilter ultra) D φ inv H)
    (hz : ∀ n, z n ∈ D n) (hproper : ∀ n, D n ≠ univ)
    (hR : ∀ n, 0 < R n ∧ R n = infDist (z n) (frontier (D n)))
    (hzero : Tendsto R (freeFilter ultra) (𝓝 0))
    (hnear : ∀ n, dist (z n) d.x ≤ 2 * R n)
    (hmax : ∀ n w, w ∈ closure (D n) → depthObjective (D n) d.x w ≤ depthObjective (D n) d.x (z n))
    (hdepth : Tendsto (markedDepth D φ H z) (freeFilter ultra) (𝓝 ⊤))
    (hreturns : DepthReturnParameters (freeFilter ultra) (Specs.YeChenExp.Exp.f c) σ p (fun _ => 1))
    (hrot : DepthRotationAt (freeFilter ultra) D φ H (Specs.YeChenExp.Exp.f c) σ p (fun _ => 1) 1) :
    False := by
  let l := freeFilter ultra
  let : l.NeBot := ultra.1.neBot
  have h0 : (0 : ℂ) ∈ 𝔻 := mem_ball_self zero_lt_one
  let P := fun n => depthNormalizedChart (φ n) (inv n) (z n)
  have hP (n : ℕ) : (∃ I, BiholomorphicPair 𝔻 (D n) (P n) I) ∧ P n 0 = z n :=
    let h := depth_normalizedChart_spec (hD.1 n) (hz n)
    ⟨h.1, h.2.1⟩
  let F := fun n w => (P n w - z n) / (R n : ℂ)
  have hRn (n : ℕ) : (R n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hR n).1.ne'
  have hder (n : ℕ) {w : ℂ} (hw : w ∈ 𝔻) :
      HasDerivAt (F n) (deriv (P n) w / (R n : ℂ)) w := by
    obtain ⟨I, hi⟩ := (hP n).1
    exact (((hi.1.2 w hw).hasDerivAt).sub_const (z n)).div_const _
  have hF (n : ℕ) : UnivalentOn 𝔻 (F n) := by
    obtain ⟨I, hi⟩ := (hP n).1
    refine ⟨⟨hi.1.1, fun w hw => (hder n hw).differentiableAt⟩, ?_⟩
    intro a ha b hb hab
    apply hi.2.2.2.2.1.injOn ha hb
    exact sub_left_injective ((div_left_inj' (hRn n)).mp hab)
  let slopes : Set ℂ := Metric.closedBall 0 4 \ Metric.ball 0 1
  have hslopes : IsCompact slopes := (isCompact_closedBall _ _).diff isOpen_ball
  have hslopes0 : (0 : ℂ) ∉ slopes := fun h => h.2 h0
  have hmarked (n : ℕ) : F n 0 ∈ ({0} : Set ℂ) ∧ deriv (F n) 0 ∈ slopes := by
    obtain ⟨I, hi⟩ := (hP n).1
    have hb := marked_chart_derivative_bounds hi (hproper n) (hz n) (hP n).2
    rw [← (hR n).2] at hb
    refine ⟨by simp [F, (hP n).2], ?_⟩
    change _ ∈ Metric.closedBall 0 4 \ Metric.ball 0 1
    rw [Set.mem_sdiff, mem_closedBall, mem_ball, dist_zero_right, (hder n h0).deriv, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hR n).1, not_lt]
    exact ⟨(div_le_iff₀ (hR n).1).2 hb.2, (le_div_iff₀ (hR n).1).2 (by simpa using hb.1)⟩
  obtain ⟨Q, hQ, _, _, hc⟩ := koebe_marked_ultralimit ultra (fun _ => 𝔻) 𝔻 F (fun _ => 0) 0
    {0} slopes ⟨⟨0, h0⟩, isOpen_ball, (convex_ball (0 : ℂ) 1).isPreconnected⟩ h0
    tendsto_const_nhds isCompact_singleton hslopes hslopes0
    (Eventually.of_forall fun n => ⟨hF n, (hmarked n).1, (hmarked n).2⟩)
    (fun K _ hK => Eventually.of_forall fun _ => hK)
  have hQ' (w : ℂ) (hw : w ∈ 𝔻) := deriv_ne_zero_of_univalent hQ hw
  obtain ⟨ν, hνm, hνb, hνL, hνx, hνinv⟩ := bounded_field_representative d
  let L := fun n w => z n + (R n : ℂ) * w
  have hRc : Tendsto (fun n => (R n : ℂ)) l (𝓝 0) := by
    have ht : Tendsto Complex.ofReal (𝓝 (0 : ℝ)) (𝓝 (Complex.ofReal 0)) :=
      Complex.continuous_ofReal.continuousAt
    change Tendsto (Complex.ofReal ∘ R) (freeFilter ultra) (𝓝 0)
    simpa only [Complex.ofReal_zero] using ht.comp hzero
  obtain ⟨e, ω, he, hω, _, hL⟩ := affine_blowup ultra ν {d.x} hνm hνb
    (uniformDifferentiationOn_singleton ν d.x hνL hνx) z (fun n => (R n : ℂ)) hRn hRc
    ⟨2, by norm_num, Eventually.of_forall fun n => by
      simpa [infDist_singleton, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hR n).1]
        using hnear n⟩
  let η := pullback Q (fun _ => ω)
  have hlim := pullback_locallyL1_of_conformal l (fun _ => 𝔻) (fun _ => univ)
    𝔻 univ F Q (fun n => pullback (L n) ν) (fun _ => ω) hc hQ'
    isOpen_univ (mapsTo_univ _ _) hL
  have hcomp (n : ℕ) : EqOn (pullback (F n) (pullback (L n) ν)) (pullback (P n) ν) 𝔻 := by
    intro w hw
    have heq : (L n) ∘ F n = P n := by
      funext v
      change z n + (R n : ℂ) * ((P n v - z n) / (R n : ℂ)) = P n v
      rw [mul_comm, div_mul_cancel₀ _ (hRn n), add_sub_cancel]
    rw [← heq]
    exact (pullback_comp 𝔻 univ (F n) (L n) ν (hF n).1
      (affine_holomorphic _ _) (mapsTo_univ _ _) hw).symm
  have hlimit : DepthFieldLimit l P ν η := by
    refine ⟨?_, ∅, empty_subset _, (Set.subsingleton_empty.isDiscrete), ?_, by simp⟩
    · intro K hK hKD
      obtain ⟨hi, hj, hk⟩ := hlim hK hKD
      have heq (n : ℕ) : pullback (F n) (pullback (L n) ν) =ᵐ[planeArea.restrict K]
          pullback (P n) ν :=
        (ae_restrict_mem hK.measurableSet).mono fun _ hw => hcomp n (hKD hw)
      exact ⟨hi, hj.mono fun n hn => ⟨hn.1, hn.2.congr (heq n)⟩,
        hk.congr fun n => integral_congr_ae ((heq n).mono fun w hw =>
          congrArg (fun v : ℂ => ‖v - η w‖) hw)⟩
    · simp only [sdiff_empty]
      have hd : ContinuousOn (deriv Q) 𝔻 := by
        have hd' : DifferentiableOn ℂ Q 𝔻 := fun w hw => (hQ.1.2 w hw).differentiableWithinAt
        exact fun w hw => (hd'.analyticAt (hQ.1.1.mem_nhds hw)).deriv.continuousAt.continuousWithinAt
      intro w hw
      refine ⟨?_, ?_⟩
      · change ContinuousWithinAt (fun w => ω * (starRingEnd ℂ (deriv Q w) / deriv Q w)) 𝔻 w
        exact continuousWithinAt_const.mul
          ((Complex.continuous_conj.continuousAt.comp_continuousWithinAt (hd w hw)).div
            (hd w hw) (hQ' w hw))
      · change ‖ω * (starRingEnd ℂ (deriv Q w) / deriv Q w)‖ = 1
        rw [norm_mul, hω, one_mul, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (hQ' w hw))]
  obtain ⟨_, _, _, _, hh⟩ := half_plane_limit l D φ inv H z (Specs.YeChenExp.Exp.f c) σ p p
    (fun _ => 1) (fun _ => 1) ν η ⊤ hD hz (by simp) hdepth
    (Or.inr ⟨rfl, hreturns, 1, zero_lt_one, hrot⟩) hνinv hlimit
  obtain ⟨A, B, hAB⟩ := hh Q ω hQ hω (fun w _ => rfl)
  have hA : A ≠ 0 := by
    intro hA
    have h1 : (1 : ℂ) ∈ depthHalfPlane := by norm_num [depthHalfPlane, Specs.YeChenExp.CDepthDef.depthHalfPlane]
    have h2 : (2 : ℂ) ∈ depthHalfPlane := by norm_num [depthHalfPlane, Specs.YeChenExp.CDepthDef.depthHalfPlane]
    have he : Q (depthCayley 1) = Q (depthCayley 2) := by
      change (Q ∘ depthCayley) 1 = (Q ∘ depthCayley) 2
      simp only [hAB h1, hAB h2, hA, zero_mul, zero_add]
    have hcay := depth_cayley_spec
    have h := hcay.2.2.2.2.1.injOn h1 h2
      (hQ.2 (hcay.2.2.1 h1) (hcay.2.2.1 h2) he)
    norm_num at h
  obtain ⟨Y, r, hr, hb⟩ := affine_half_plane_large_ball (B := B) hA
  have hbQ : closedBall Y r ⊆ Q '' 𝔻 := by
    intro y hy
    obtain ⟨v, hv, hval⟩ := hb hy
    exact ⟨depthCayley v, depth_cayley_spec.2.2.1 hv, (hAB hv).trans hval⟩
  obtain ⟨V, _, G, hV, _, _, _, hG, _⟩ := inverseOnCompacta l (fun _ => 𝔻) 𝔻 F Q hc hQ.2
  have hin : ∀ᶠ n in l, closedBall Y r ⊆ F n '' 𝔻 :=
    (hG.2.2 (isCompact_closedBall Y r) hbQ).1.mono fun n hn =>
      hn.trans (image_mono ((hV n).trans inter_subset_left))
  obtain ⟨n, hn⟩ := hin.exists
  have hr0 : 0 < r := lt_of_le_of_lt (by positivity) hr
  have hball : closedBall (z n + (R n : ℂ) * Y) (R n * r) ⊆ D n := by
    intro y hy
    let w := (y - z n) / (R n : ℂ)
    have hwy : z n + (R n : ℂ) * w = y := by
      dsimp [w]
      rw [mul_comm, div_mul_cancel₀ _ (hRn n), add_sub_cancel]
    have hw : w ∈ closedBall Y r := by
      apply mem_closedBall.mpr
      apply le_of_mul_le_mul_left _ (hR n).1
      have hdist : dist y (z n + (R n : ℂ) * Y) = R n * dist w Y := by
        rw [← hwy, dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hR n).1, ← dist_eq_norm]
      exact hdist ▸ mem_closedBall.mp hy
    obtain ⟨u, hu, heu⟩ := hn hw
    obtain ⟨I, hi⟩ := (hP n).1
    have hp := hi.2.2.1 hu
    have hPu : P n u = y := by
      calc
        P n u = z n + (R n : ℂ) * F n u := by
          dsimp [F]
          rw [mul_comm, div_mul_cancel₀ _ (hRn n), add_sub_cancel]
        _ = y := heu ▸ hwy
    exact hPu ▸ hp
  exact hr.not_ge (max_depth_disk_bound (hD.1 n).1.1 (hproper n) (hR n).1
    (hR n).2 hr0 (hmax n) hball)


private theorem compact_witness_impossible
    {c : ℂ} {μ : ℂ → ℂ} (d : CompactData c μ) : False := by
  let ultra : FreeUltrafilter := ⟨Filter.hyperfilter ℕ, Nat.hyperfilter_le_atTop⟩
  let l := freeFilter ultra
  let : l.NeBot := ultra.1.neBot
  obtain ⟨p, T, hp, hrecords⟩ := consecutive_records d
  have hpTop : Tendsto p l atTop := tendsto_atTop.mpr fun k =>
    ultra.2 (eventually_atTop.mpr ⟨k, fun n hn => hn.trans (hp n).le⟩)
  obtain ⟨β, σ, U, V, center, z, inv, φ, _, _, hσ, hdata⟩ :=
    recordMaxDepth d ultra p T hrecords hpTop
  dsimp only at hdata
  let q := fun n => T n - p n
  let H := fun n => returnHeight (p n) (q n) 1 (1 + β)
  let D := fun n => annulusInnerDisk
    (annulusPhi (Specs.YeChenExp.Exp.f c) (recordChart d p n) (U n) (V n) (p n) (q n) 1 (1 + β)) 0
  let R := fun n => infDist (z n) (frontier (D n))
  obtain ⟨_, hchart, hmax, hR, _, hH, hmark, hrotation⟩ := hdata
  let good := fun n => BiholomorphicPair (D n) 𝔻 (φ n) (inv n) ∧ 0 < H n ∧
      z n ∈ D n ∧ D n ≠ univ ∧ 0 < R n ∧ dist (z n) d.x ≤ 2 * R n ∧
      ∀ w ∈ closure (D n), depthObjective (D n) d.x w ≤ depthObjective (D n) d.x (z n)
  have hgood : ∀ᶠ n in l, good n := by
    filter_upwards [hchart, hmax, hH.eventually (eventually_gt_atTop (0 : ℝ))] with n hc hm hpos
    obtain ⟨hx, _, _, _, hpair, _⟩ := hc
    refine ⟨⟨hpair.2.1, hpair.1, hpair.2.2.2.1, hpair.2.2.1,
      hpair.2.2.2.2.2, hpair.2.2.2.2.1⟩, hpos, hm.1, ?_, hm.2⟩
    intro he
    change d.x ∈ frontier (D n) at hx
    simp [he] at hx
  -- CHalf states the chart assumptions at every index. Replace exceptional
  -- indices by a single good index while keeping the same filter limits.
  obtain ⟨n₀, hn₀⟩ := hgood.exists
  classical
  let j := fun n => if good n then n else n₀
  have hj (n : ℕ) : good (j n) := by
    by_cases hn : good n
    · simp [j, hn]
    · simpa [j, hn] using hn₀
  have hjlim : Tendsto j l l := tendsto_id.congr' (hgood.mono fun n hn => (ite_eq_left hn).symm)
  obtain ⟨s, hs, hσs⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (s : ℝ) = σ := by
    rcases hσ with rfl | rfl
    · exact ⟨1, Or.inl rfl, by norm_num⟩
    · exact ⟨-1, Or.inr rfl, by norm_num⟩
  apply normalized_disks_contradiction d ultra (D ∘ j) (φ ∘ j) (inv ∘ j) (H ∘ j) (z ∘ j)
    s (p ∘ j) (R ∘ j)
    ⟨fun n => (hj n).1, fun n => (hj n).2.1, hH.comp hjlim⟩
    (fun n => (hj n).2.2.1) (fun n => (hj n).2.2.2.1)
    (fun n => ⟨(hj n).2.2.2.2.1, rfl⟩) (hR.comp hjlim)
    (fun n => (hj n).2.2.2.2.2.1) (fun n => (hj n).2.2.2.2.2.2)
    (hmark.comp hjlim)
  · exact ⟨fun w => (hasDerivAt_f c w).differentiableAt, hs,
      Eventually.of_forall fun n => ⟨(Nat.zero_le (j n)).trans_lt (hp (j n)), zero_lt_one⟩,
      1, zero_lt_one, tendsto_const_nhds⟩
  · obtain ⟨hstay, herr⟩ := hrotation 1 zero_lt_one
    refine ⟨(hjlim.eventually hstay).mono (fun n hn y hy => (hn y hy).1), ?_⟩
    intro ε hε
    refine (hjlim.eventually (herr ε hε)).mono fun n hn y hy => ?_
    simpa [Function.comp_def, returnRotation, hσs, neg_mul] using (hn y hy).1

/-- Proposition 12.1 conditional on the compact witness theorem. -/
theorem accumulation_at_zero_conditional :
    Specs.YeChenExp.MCompactWitness.exists_compact_field_witness_type →
    Specs.YeChenExp.M121.accumulation_at_zero_type := by
  intro hwitness c μ hs
  have hacc : ∀ᵐ x ∂planeArea, ‖μ x‖ = 1 →
      MapClusterPt (0 : ℂ) atTop (fun j : ℕ => (Specs.YeChenExp.Exp.f c)^[j] x) := by
    by_contra h
    obtain ⟨_, _, _, d, _, _⟩ := hwitness c μ hs h
    exact compact_witness_impossible d
  refine ⟨hacc, fun Γ hΓ hforward hΓ₀ => hacc.mono fun x hx hμ =>
    orbit_avoids_pullbacks hΓ hforward hΓ₀ (hx hμ)⟩

end YeChenExp

theorem _root_.«YeChenExp».«accumulation_at_zero» : _root_.«Specs».«YeChenExp».«M121».«accumulation_at_zero_type» :=
  @_root_.«YeChenExp».«accumulation_at_zero_conditional» (@_root_.«YeChenExp».«exists_compact_field_witness»)
