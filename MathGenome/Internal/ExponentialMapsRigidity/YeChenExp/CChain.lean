import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CChain
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLoss
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
import Mathlib.Analysis.Complex.Liouville
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch15.PlanarEquivalences
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function D12Complex
open scoped BigOperators

namespace YeChenExp

open Specs.YeChenExp.CChain

local notation "ρ" => Specs.YeChenExp.Geometry.hyperbolicDensity
open private zero_mem_unitDisk pair_symm deriv_eq_of_eqOn_open from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private plane_cover_of_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
open private ball_simplyConnected from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green

private theorem hyperbolicDeriv_riemann {U V : Set ℂ} {F : ℂ → ℂ} {x : ℂ}
    (hx : IsRiemannComponent U x) (hy : IsRiemannComponent V (F x)) :
    hyperbolicDeriv U V F x = ‖deriv F x‖ * conformalRadius U x / conformalRadius V (F x) := by
  change ‖deriv F x‖ * ρ V (F x) / ρ U x = _
  rw [(coveringRadius_eq_conformalRadius hx).2, (coveringRadius_eq_conformalRadius hy).2]
  field_simp [(conformalRadius_pos hx).ne', (conformalRadius_pos hy).ne']

theorem iterateWidth_log_ratio : iterateWidth_log_ratio_type := by
  intro k F U x hR hF
  let w := iterateWidth F U x
  have hw0 : 0 < w 0 := by
    simpa [w, iterateWidth, deriv_id] using conformalRadius_pos (hR 0 (Nat.zero_le _))
  have hprefix : ∀ i ≤ k,
      DifferentiableAt ℂ (F^[i]) (x i) ∧ 0 < w i ∧
        Real.log (w 0 / w i) =
          ∑ j ∈ Finset.range i, -Real.log (hyperbolicDeriv (U (j + 1)) (U j) F (x (j + 1))) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨differentiableAt_id, hw0, by simp [div_self hw0.ne']⟩
    | succ i ih =>
      intro hi
      obtain ⟨hd, hw, hs⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨hf, _, hx, hn⟩ := hF i (Nat.lt_of_succ_le hi)
      have hf' := hf.2 _ (hR (i + 1) hi).2.1
      have hd' : DifferentiableAt ℂ (F^[i]) (F (x (i + 1))) := hx.symm ▸ hd
      have hr := conformalRadius_pos (hR i (Nat.le_of_succ_le hi))
      have hr' := conformalRadius_pos (hR (i + 1) hi)
      have he := hyperbolicDeriv_riemann (F := F) (hR (i + 1) hi)
        (show IsRiemannComponent (U i) (F (x (i + 1))) from hx.symm ▸ hR i (Nat.le_of_succ_le hi))
      rw [hx] at he
      let d := hyperbolicDeriv (U (i + 1)) (U i) F (x (i + 1))
      have hdpos : 0 < d := by
        dsimp only [d]
        rw [he]
        exact div_pos (mul_pos (norm_pos_iff.mpr hn) hr') hr
      have hmul : w (i + 1) = w i * d := by
        dsimp only [w, iterateWidth, d]
        rw [Function.iterate_succ, deriv_comp _ hd' hf', hx, norm_mul, he]
        field_simp [hr.ne']
      refine ⟨hd'.comp _ hf', hmul.symm ▸ mul_pos hw hdpos, ?_⟩
      rw [Finset.sum_range_succ, ← hs, hmul]
      change Real.log (w 0 / (w i * d)) = Real.log (w 0 / w i) - Real.log d
      rw [← Real.log_div (div_ne_zero hw0.ne' hw.ne') hdpos.ne', div_div]
  exact (hprefix k le_rfl).2.2

private theorem hyperbolicDeriv_comp {U V W : Set ℂ} {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g (f z))
    (hV : ρ V (f z) ≠ 0) :
    hyperbolicDeriv U W (g ∘ f) z =
      hyperbolicDeriv V W g (f z) * hyperbolicDeriv U V f z := by
  unfold hyperbolicDeriv Specs.YeChenExp.CLossDef.hyperbolicDeriv
  rw [deriv_comp z hg hf, norm_mul, Function.comp_apply]
  field_simp [hV]

private theorem hyperbolicDeriv_eqOn {U V A : Set ℂ} {f g : ℂ → ℂ} {z : ℂ}
    (hA : IsOpen A) (hz : z ∈ A) (he : EqOn f g A) :
    hyperbolicDeriv U V f z = hyperbolicDeriv U V g z := by
  change ‖deriv f z‖ * ρ V (f z) / ρ U z =
    ‖deriv g z‖ * ρ V (g z) / ρ U z
  rw [deriv_eq_of_eqOn_open hA hz he, he hz]

private theorem biholomorphic_hyperbolicDeriv {U V : Set ℂ} {a ai : ℂ → ℂ} {z : ℂ}
    (hU : IsHyperbolicComponent U z) (hV : IsOpen V)
    (ha : BiholomorphicPair (connectedComponentIn U z) (connectedComponentIn V (a z)) a ai) :
    hyperbolicDeriv U V a z = 1 := by
  have hρ := hyperbolicDensity_pullback_cover hV hU (plane_cover_of_pair ha)
  change ‖deriv a z‖ * ρ V (a z) / ρ U z = 1
  rw [mul_comm, hρ, div_self (hyperbolicDensity_pos hU).ne']

private theorem green_eq_of_disk_coordinates {V : Set ℂ} {y : ℂ} {b bi : ℂ → ℂ}
    (hV : IsOpen V) (hy : y ∈ V)
    (hb : BiholomorphicPair (connectedComponentIn V y) unitDisk b bi) (hne : b y ≠ 0) :
    planeGreen V (bi 0) y = -Real.log ‖b y‖ := by
  have hp := hb.2.2.2.1 zero_mem_unitDisk
  have hc := connectedComponentIn_eq hp
  have hproper : connectedComponentIn V y ≠ univ := by
    intro hall
    have hb_all : ∀ t : ℂ, t ∈ connectedComponentIn V y := fun t => hall.symm ▸ mem_univ t
    have hd : Differentiable ℂ b := fun t => hb.1.2 t (hb_all t)
    have hbounded : Bornology.IsBounded (range b) :=
      Metric.isBounded_ball.subset (fun _ ⟨t, ht⟩ => ht ▸ hb.2.2.1 (hb_all t))
    apply hne
    exact (hd.apply_eq_apply_of_bounded hbounded y (bi 0)).trans
      (hb.2.2.2.2.2 zero_mem_unitDisk)
  have hsc : IsSimplyConnected (connectedComponentIn V y) :=
    (PlanarEquivalences.biholomorphicPairHomeomorph hb).toHomotopyEquiv.simplyConnectedSpace_iff.mpr
      (ball_simplyConnected (0 : ℂ) zero_lt_one)
  have hR : IsRiemannComponent V (bi 0) :=
    ⟨hV, connectedComponentIn_subset V y hp, hc ▸ hsc, hc ▸ hproper⟩
  have hne' : y ≠ bi 0 := by
    intro he
    apply hne
    rw [he]
    exact hb.2.2.2.2.2 zero_mem_unitDisk
  exact planeGreen_eq_riemann hR (hc ▸ pair_symm hb) rfl
    (hc ▸ mem_connectedComponentIn hy) hne'

private theorem model_coordinates_deriv {U V S : Set ℂ} {F p : ℂ → ℂ} {z : ℂ} {u : ℝ}
    (hz : z ∈ U) (hy : F z ∈ V) (hU : IsHyperbolicComponent U z)
    (hV : IsHyperbolicComponent V (F z))
    (hF : DifferentiableAt ℂ F z) (hS : IsPreconnected S) (hp : HolomorphicOn S p)
    (hc : ModelCoordinates U V S F p z u) :
    ∃ w ∈ S, p w ≠ 0 ∧ u = -Real.log ‖p w‖ ∧
      hyperbolicDeriv U V F z = hyperbolicDeriv S unitDisk p w := by
  obtain ⟨a, ai, b, bi, ha, hb, he, hne, hu⟩ := hc
  have hz' := mem_connectedComponentIn hz
  have hy' := mem_connectedComponentIn hy
  have hw := ha.2.2.1 hz'
  have hv := hb.2.2.1 hy'
  have hdisk : connectedComponentIn unitDisk (b (F z)) = unitDisk :=
    (convex_ball (0 : ℂ) 1).isPreconnected.connectedComponentIn hv
  have ha' : BiholomorphicPair (connectedComponentIn U z) (connectedComponentIn S (a z)) a ai :=
    (hS.connectedComponentIn hw).symm ▸ ha
  have hb' : BiholomorphicPair (connectedComponentIn V (F z))
      (connectedComponentIn unitDisk (b (F z))) b bi := hdisk.symm ▸ hb
  have hda := biholomorphic_hyperbolicDeriv hU hp.1 ha'
  have hdb := biholomorphic_hyperbolicDeriv hV hb.2.1.1 hb'
  have haρ : ρ S (a z) ≠ 0 := by
    intro h
    change ‖deriv a z‖ * ρ S (a z) / ρ U z = 1 at hda
    simp [h] at hda
  have hez : b (F z) = p (a z) := he hz'
  have hu' := green_eq_of_disk_coordinates hV.1 hy hb hne
  refine ⟨a z, hw, hez ▸ hne, hu.trans (hez ▸ hu'), ?_⟩
  have hcomp := hyperbolicDeriv_eqOn (U := U) (V := unitDisk) ha.1.1 hz' he
  rw [hyperbolicDeriv_comp hF (hb.1.2 _ hy') (hyperbolicDensity_pos hV).ne',
    hyperbolicDeriv_comp (ha.1.2 _ hz') (hp.2 _ hw) haρ, hda, hdb, one_mul, mul_one] at hcomp
  exact hcomp

private theorem model_step_loss {U V : Set ℂ} {F : ℂ → ℂ} {z : ℂ} {m : StepModel} {u : ℝ}
    (hz : z ∈ U) (hy : F z ∈ V) (hU : IsHyperbolicComponent U z)
    (hV : IsHyperbolicComponent V (F z)) (hF : DifferentiableAt ℂ F z)
    (hm : IsModelStep U V F z m u) :
    -Real.log (hyperbolicDeriv U V F z) = stepLoss m u := by
  cases m with
  | power k =>
    obtain ⟨hk, hcoord⟩ := hm
    obtain ⟨w, hw, hne, hu, hd⟩ := model_coordinates_deriv hz hy hU hV hF
      (convex_ball (0 : ℂ) 1).isPreconnected (powerModel_on_unitDisk k hk).1 hcoord
    rw [hd, hu]
    exact (powerModel_loss k hk w hw hne).2.2
  | exponential =>
    have hS : IsPreconnected rightHalfPlane :=
      (convex_halfSpace_gt Complex.reLm.isLinear (0 : ℝ)).isPreconnected
    obtain ⟨w, hw, _, hu, hd⟩ :=
      model_coordinates_deriv hz hy hU hV hF hS exponentialModel_on_rightHalfPlane.1 hm
    rw [hd, hu]
    exact (exponentialModel_loss w hw).2.2.2.2
  | biholomorphic =>
    obtain ⟨⟨g, hg⟩, _⟩ := hm
    rw [biholomorphic_hyperbolicDeriv hU hV.1 hg, Real.log_one, neg_zero]
    rfl

private theorem model_step_bounds {U V : Set ℂ} {F : ℂ → ℂ} {z : ℂ}
    {m : StepModel} {u M c C : ℝ} (hc : 0 < c)
    (hquad : ∀ t ∈ Icc 0 (max M 0), c * t ^ 2 ≤ H t ∧ H t ≤ C * t ^ 2)
    (hm : IsModelStep U V F z m u)
    (hu : m ≠ .biholomorphic → 0 < u ∧ u ≤ M) :
    (c / 2) * u ^ 2 ≤ stepLoss m u ∧ stepLoss m u ≤ C * u ^ 2 := by
  cases m with
  | power k =>
    obtain ⟨hu₀, huM⟩ := hu (by intro he; cases he)
    have hq := hquad u ⟨hu₀.le, huM.trans (le_max_left _ _)⟩
    obtain ⟨hk, _⟩ := hm
    obtain ⟨h₂, hk', hupper⟩ := finiteLoss_bounds k hk u hu₀
    exact ⟨(show (c / 2) * u ^ 2 ≤ infiniteLoss u / 2 by
      calc
        (c / 2) * u ^ 2 = (c * u ^ 2) / 2 := by ring
        _ ≤ H u / 2 := div_le_div_of_nonneg_right hq.1 (by norm_num)).trans (h₂.trans hk'),
      hupper.trans hq.2⟩
  | exponential =>
    obtain ⟨hu₀, huM⟩ := hu (by intro he; cases he)
    have hq := hquad u ⟨hu₀.le, huM.trans (le_max_left _ _)⟩
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith : c / 2 ≤ c) (sq_nonneg u)).trans hq.1, hq.2⟩
  | biholomorphic =>
    obtain ⟨_, rfl⟩ := hm
    simp [stepLoss]

theorem modelChain_loss : modelChain_loss_type := by
  intro M
  obtain ⟨c, C, hc, hC, hquad⟩ := H_quadratic_on (max M 0) (le_max_right _ _)
  have hc' : 0 < c / 2 := by positivity
  refine ⟨c / 2, C, hc', hC, ?_⟩
  intro n U F z model height
  dsimp only
  intro hU hF
  let mark := fun j => chainComposition F j z
  let d := fun j => hyperbolicDeriv (U j) (U (j + 1)) (F j) (mark j)
  have hstep : ∀ j < n, DifferentiableAt ℂ (F j) (mark j) ∧ 0 < d j ∧
      -Real.log (d j) = stepLoss (model j) (height j) ∧
      c / 2 * height j ^ 2 ≤ stepLoss (model j) (height j) ∧
      stepLoss (model j) (height j) ≤ C * height j ^ 2 := by
    intro j hj
    obtain ⟨hz, hUs⟩ := hU j hj.le
    obtain ⟨hy, hUt⟩ := hU (j + 1) (Nat.succ_le_of_lt hj)
    obtain ⟨hf, _, hm, hu⟩ := hF j hj
    have hfd := hf.2 _ (mem_connectedComponentIn hz)
    have hloss := model_step_loss hz hy hUs hUt hfd hm
    have hb := model_step_bounds hc hquad hm hu
    have hpos : 0 < d j := by
      by_cases hzero : model j = .biholomorphic
      · rw [hzero] at hm
        obtain ⟨⟨g, hg⟩, _⟩ := hm
        change 0 < hyperbolicDeriv (U j) (U (j + 1)) (F j) (mark j)
        rw [biholomorphic_hyperbolicDeriv hUs hUt.1 hg]
        exact zero_lt_one
      · have hnonneg : 0 ≤ d j :=
          div_nonneg (mul_nonneg (norm_nonneg _) (hyperbolicDensity_pos hUt).le)
            (hyperbolicDensity_pos hUs).le
        apply lt_of_le_of_ne hnonneg
        intro he
        change -Real.log (d j) = _ at hloss
        rw [← he, Real.log_zero, neg_zero] at hloss
        have hstrict : 0 < c / 2 * height j ^ 2 :=
          mul_pos hc' (pow_pos (hu hzero).1 _)
        exact (hstrict.trans_le (hb.1.trans_eq hloss.symm)).false
    exact ⟨hfd, hpos, hloss, hb⟩
  let D := fun j => hyperbolicDeriv (U 0) (U j) (chainComposition F j) z
  have hprefix : ∀ j ≤ n, DifferentiableAt ℂ (chainComposition F j) z ∧ 0 < D j ∧
      -Real.log (D j) = ∑ i ∈ Finset.range j, stepLoss (model i) (height i) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hρ : 0 < ρ (U 0) z := hyperbolicDensity_pos (hU 0 (Nat.zero_le _)).2
      have hD : D 0 = 1 := by
        change ‖deriv id z‖ * ρ (U 0) z / ρ (U 0) z = 1
        rw [deriv_id, norm_one, one_mul, div_self hρ.ne']
      exact ⟨differentiableAt_id, hD.symm ▸ zero_lt_one, by simp [hD]⟩
    | succ j ih =>
      intro hj
      obtain ⟨hd, hp, hs⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨hf, hdpos, hl, _⟩ := hstep j (Nat.lt_of_succ_le hj)
      have hmul : D (j + 1) = d j * D j :=
        hyperbolicDeriv_comp hd hf
          (hyperbolicDensity_pos (hU j (Nat.le_of_succ_le hj)).2).ne'
      refine ⟨hf.comp z hd, hmul.symm ▸ mul_pos hdpos hp, ?_⟩
      rw [hmul, Real.log_mul hdpos.ne' hp.ne', Finset.sum_range_succ, ← hs, ← hl]
      ring
  have hl := (hprefix n le_rfl).2.2
  change -Real.log (D n) = _ ∧ _ ≤ -Real.log (D n) ∧ -Real.log (D n) ≤ _
  refine ⟨hl, ?_⟩
  rw [hl, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun j hj => (hstep j (Finset.mem_range.mp hj)).2.2.2.1),
    Finset.sum_le_sum (fun j hj => (hstep j (Finset.mem_range.mp hj)).2.2.2.2)⟩

end YeChenExp
