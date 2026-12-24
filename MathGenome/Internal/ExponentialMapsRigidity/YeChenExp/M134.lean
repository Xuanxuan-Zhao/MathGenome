import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.M134
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.M133
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPuzzle
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
import Batteries.Tactic.OpenPrivate

noncomputable section

open Function Set Metric Filter D12Complex
open scoped ENNReal Topology

namespace YeChenExp

open Specs.YeChenExp.M134
open private exists_marked_chart from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CInverse
open private lagPiece_mapsTo_iterate from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CStep
open private relativeWidth_nonneg from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CLocalWidth
open private green_eq_log from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green

theorem relativeBranch_mapsTo_lagPiece_iff : relativeBranch_mapsTo_lagPiece_iff_type := by
  intro c x Γ q m i δ h hadm hip hi hδ hmark hu he
  constructor
  · intro hm z hz
    rw [← he hz]
    change (f c)^[i] (h z) ∈ lagPiece c Γ x q m 0
    simpa only [Nat.sub_zero] using
      (lagPiece_mapsTo_iterate hadm (Nat.zero_le i) hi (hm hz))
  · intro hm
    have himg : IsPreconnected (h '' disk 0 δ) :=
      (convex_ball (0 : ℂ) δ).isPreconnected.image _
        (fun z hz => (hu.1.2 z hz).continuousAt.continuousWithinAt)
    have hmark' : lagPoint c x q i ∈ h '' disk 0 δ :=
      ⟨0, mem_ball_self hδ, hmark⟩
    apply mapsTo_iff_image_subset.mpr
    apply himg.subset_connectedComponentIn hmark'
    rintro _ ⟨z, hz, rfl⟩
    have ht := connectedComponentIn_subset _ _ (hm hz)
    change (f c)^[m] (relativeTerminal (lagPoint c x q 0) z) ∉ Γ at ht
    change (f c)^[m + i] (h z) ∉ Γ
    rw [iterate_add_apply]
    rw [show (f c)^[i] (h z) = relativeTerminal (lagPoint c x q 0) z from he hz]
    exact ht

open Specs.YeChenExp.MCutoffEnergy (cutoffStripWidth)

private def relativeChart (B : ℝ) (v : ℂ) : ℂ := -1 + Complex.log (1 + v) / (B : ℂ)

private theorem relativeChart_zero (B : ℝ) : relativeChart B 0 = -1 := by
  simp [relativeChart]

private theorem relativeChart_disk {B S : ℝ} (hS : 0 < S) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ v ∈ disk 0 δ, 1 + v ∈ Complex.slitPlane) ∧
      MapsTo (relativeChart B) (disk 0 δ) (horizontalChartDomain (ENNReal.ofReal S)) := by
  have hball := (hyperbolicBall_halfPlane 0 (-1 : ℂ) S hS.le).1 (by simp)
  have hopen : IsOpen (horizontalChartDomain (ENNReal.ofReal S)) := by
    change IsOpen (Specs.YeChenExp.Geometry.hyperbolicBall {z : ℂ | z.re < 0} (-1) (ENNReal.ofReal S))
    rw [hball]
    exact isOpen_ball
  have hmem : (-1 : ℂ) ∈ horizontalChartDomain (ENNReal.ofReal S) :=
    horizontalChartDomain_neg_mem _ 1 le_rfl (by simp [ENNReal.ofReal_pos.mpr hS])
  have hslit : (1 : ℂ) ∈ Complex.slitPlane := by
    exact Or.inl (by simp)
  have hone : ContinuousAt (fun v : ℂ => 1 + v) 0 := by fun_prop
  have hcont : ContinuousAt (relativeChart B) 0 := by
    have hl := hone.clog (by simp [hslit])
    exact continuousAt_const.add (hl.div_const _)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (hone (Complex.isOpen_slitPlane.mem_nhds (by simp [hslit])))
    (hcont (hopen.mem_nhds (relativeChart_zero B ▸ hmem))))
  exact ⟨δ, hδ, fun v hv => (hsub hv).1, fun v hv => (hsub hv).2⟩

private theorem chart_branches {c : Parameter} {b S δ : ℝ} (hb : 0 < b)
    (hslit : ∀ v ∈ disk 0 δ, 1 + v ∈ Complex.slitPlane)
    (hchart : MapsTo (relativeChart b) (disk 0 δ) (horizontalChartDomain (ENNReal.ofReal S)))
    (hc : ¬ Hyperbolic c) {x : ℂ} {q : ℕ} (hq : 0 < q)
    (hr : 0 < ‖lagPoint c x q 0‖) (hrs : ‖lagPoint c x q 0‖ < Real.exp (-(2*b)))
    (hgap : ∀ i, 1 ≤ i → i ≤ q → Real.exp (2*b) * ‖lagPoint c x q 0‖ ≤ ‖lagPoint c x q i‖)
    (hS : S = Real.exp (-(4 * Real.pi / cutoffStripWidth b / b))) :
    ∃ h : ℕ → ℂ → ℂ,
      (∀ i, 1 ≤ i → i ≤ q →
        h i 0 = lagPoint c x q i ∧ UnivalentOn (disk 0 δ) (h i) ∧
        EqOn ((f c)^[i] ∘ h i) (relativeTerminal (lagPoint c x q 0)) (disk 0 δ)) ∧
      (∀ i, 1 ≤ i → i ≤ q → ∀ j, 1 ≤ j → j ≤ q → i ≠ j →
        Disjoint (h i '' disk 0 δ) (h j '' disk 0 δ)) := by
  let T := orbitLogModulus c q x
  let κ := T - b
  have hT : 2*b < T := by
    have hh := Real.log_lt_log hr hrs
    rw [Real.log_exp] at hh
    change 2*b < -Real.log ‖lagPoint c x q 0‖
    linarith
  have hmax : priorLogMax c q x ≤ T - 2*b := by
    apply Finset.max'_le
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hu
    rcases hu with rfl | ⟨j, hj, rfl⟩
    · linarith
    · have hg := hgap (q-j) (by omega) (by omega)
      have hp := mul_pos (Real.exp_pos (2*b)) hr
      have H := Real.log_le_log hp hg
      rw [Real.log_mul (Real.exp_pos _).ne' hr.ne', Real.log_exp] at H
      change orbitLogModulus c j x ≤ T - 2*b
      have hj' : q - (q-j) = j := by omega
      change 2*b + Real.log ‖lagPoint c x q 0‖ ≤ Real.log ‖(f c)^[q - (q-j)] x‖ at H
      rw [hj'] at H
      change 2*b + Real.log ‖(f c)^[q] x‖ ≤ _ at H
      unfold T orbitLogModulus
      linarith
  have hx : x ≠ 0 := by
    have hh := hgap q (by omega) le_rfl
    have hp := (mul_pos (Real.exp_pos (2*b)) hr).trans_le hh
    change 0 < ‖(f c)^[q-q] x‖ at hp
    simpa only [Nat.sub_self, iterate_zero, id_eq, norm_pos_iff] using hp
  obtain ⟨A, _, hk, _, hB, _, _, _, huni, hdisj, hbound⟩ :=
    first_entry_horizontal_chart c x q κ hc hx hq
      (show priorLogMax c q x < κ by dsimp [κ]; linarith)
      (show κ < T by dsimp [κ]; linarith)
  have hB' : A.B = b := by change A.B = T - κ at hB; rw [hB]; dsimp [κ]; ring
  have hS' : ENNReal.ofReal S ≤ A.S := by
    rw [hS]
    have hd : b ≤ κ - priorLogMax c q x := by dsimp [κ]; linarith
    exact (hbound.2 b hb hd).2.1
  have hm : MapsTo (relativeChart b) (disk 0 δ) (horizontalChartDomain A.S) :=
    fun v hv => (hchart hv).trans_le hS'
  let h : ℕ → ℂ → ℂ := fun i => ((f c)^[q-i] ∘ A.P) ∘ relativeChart b
  have he (v : ℂ) (hv : v ∈ disk 0 δ) :
      (f c)^[q] (A.P (relativeChart b v)) = relativeTerminal (lagPoint c x q 0) v := by
    have ht := A.lift_eq _ (hm hv)
    have hbcomplex : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have ht' : (f c)^[q-1] (A.P (relativeChart b v)) =
        (f c)^[q-1] x + Complex.log (1+v) := by
      change (f c)^[A.k] (A.P (relativeChart b v)) =
        (A.h : ℂ) + (A.B : ℂ) * relativeChart b v +
        Complex.I * (((f c)^[A.k] x).im : ℂ) at ht
      rw [hB', hk] at ht
      rw [ht]
      have hw : A.h - ((f c)^[q-1] x).re = b := by
        change A.h - ((f c)^[A.k] x).re = b at hB'
        rwa [hk] at hB'
      have hc' : (A.h : ℂ) - (b : ℂ) = (((f c)^[q-1] x).re : ℂ) := by
        rw [← Complex.ofReal_sub]; congr 1; linarith
      rw [relativeChart, mul_add, mul_neg_one, ← mul_div_assoc,
        mul_div_cancel_left₀ _ hbcomplex]
      calc
        _ = ((A.h : ℂ) - (b : ℂ)) + Complex.I * (((f c)^[q-1] x).im : ℂ) +
            Complex.log (1+v) := by ring
        _ = _ := by rw [hc', mul_comm Complex.I, Complex.re_add_im]
    have hq' : q - 1 + 1 = q := by omega
    change (f c)^[q] (A.P (relativeChart b v)) = (f c)^[q] x * (1+v)
    have hfq (z : ℂ) : (f c)^[q] z = f c ((f c)^[q-1] z) := by
      nth_rw 1 [← hq']
      exact iterate_succ_apply' _ _ _
    rw [hfq, hfq, ht', f, f, Complex.exp_add,
      Complex.exp_log (Complex.slitPlane_ne_zero (hslit _ hv)), mul_assoc]
  refine ⟨h, ?_, ?_⟩
  · intro i hip hi
    refine ⟨?_, ?_, ?_⟩
    · change (f c)^[q-i] (A.P (relativeChart b 0)) = (f c)^[q-i] x
      rw [relativeChart_zero, A.mark]
    · have hu := (huni (q-i) (by omega)).1
      refine ⟨⟨isOpen_ball, fun v hv => (hu.1.2 _ (hm hv)).comp v ?_⟩, ?_⟩
      · have hadd : DifferentiableAt ℂ (fun w : ℂ => 1 + w) v := by fun_prop
        have hd : DifferentiableAt ℂ (fun w : ℂ => Complex.log (1 + w)) v :=
          (Complex.differentiableAt_log (hslit v hv)).comp v hadd
        unfold relativeChart
        fun_prop
      · intro v hv w hw hvw
        have hv' := he v hv
        have hw' := he w hw
        have hq' : i + (q-i) = q := by omega
        have hiter (z : ℂ) : (f c)^[q] z = (f c)^[i] ((f c)^[q-i] z) := by
          rw [← iterate_add_apply, hq']
        rw [hiter] at hv' hw' 
        have hs : relativeTerminal (lagPoint c x q 0) v =
            relativeTerminal (lagPoint c x q 0) w := hv'.symm.trans
              ((congrArg ((f c)^[i]) hvw).trans hw')
        exact add_left_cancel (mul_left_cancel₀ (norm_pos_iff.mp hr) hs)
    · intro v hv
      have hq' : i + (q-i) = q := by omega
      change (f c)^[i] ((f c)^[q-i] (A.P (relativeChart b v))) = _
      rw [← iterate_add_apply, hq']
      exact he v hv
  · intro i hip hi j hjp hj hij
    have hd := hdisj (q-i) (by omega) (q-j) (by omega) (by omega)
    apply hd.mono
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, hm hv, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, hm hv, rfl⟩


private theorem central_small_disk {c : ℂ} {Γ : Set ℂ} {m : ℕ}
    (hΓ : PuzzleBoundary c Γ) (h0 : 0 ∉ puzzleBoundaryAt c Γ m) :
    ∃ R : ℝ, 0 < R ∧ disk 0 R ⊆ centralPiece c Γ m ∧
      ∀ y ∈ disk 0 R, y ≠ 0 → 1 ≤ (green (centralPiece c Γ m) 0 y).toReal := by
  have hz : (0 : ℂ) ∈ centralPiece c Γ m := mem_connectedComponentIn h0
  obtain ⟨hU, hsc, hpr⟩ := puzzlePiece_domain hΓ (show PuzzlePieceDefined c Γ m 0 from h0)
  change IsDomain (centralPiece c Γ m) at hU
  have hr := isRiemannComponent_of_domain hU.2.1 hsc hpr hz
  have hcomp : connectedComponentIn (centralPiece c Γ m) 0 = centralPiece c Γ m :=
    hU.2.2.connectedComponentIn hz
  obtain ⟨_, hp, hp0, _⟩ := normalized_riemann_pair hr
  rw [hcomp] at hp
  let η := (normalizedRiemannPair (centralPiece c Γ m) 0).2
  have hη0 : η 0 = 0 := by
    have h := hp.2.2.2.2.1 (show (0 : ℂ) ∈ unitDisk from mem_ball_self zero_lt_one)
    rw [hp0] at h
    exact h
  have hcη : ContinuousAt η 0 := (hp.2.1.2 0 hz).continuousAt
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.2.1.mem_nhds hz)
      (hcη (isOpen_ball.mem_nhds (show η 0 ∈ ball 0 (Real.exp (-1)) by
        rw [hη0]; exact mem_ball_self (Real.exp_pos _)))))
  refine ⟨R, hR, fun y hy => (hsub hy).1, ?_⟩
  intro y hy hy0
  have hyU := (hsub hy).1
  have hyη := mem_ball_zero_iff.mp (hsub hy).2
  have hyη0 : 0 < ‖η y‖ := by
    apply norm_pos_iff.mpr
    intro he
    have h := hp.2.2.2.2.2 hyU
    change (normalizedRiemannPair (centralPiece c Γ m) 0).1 (η y) = y at h
    rw [he, hp0] at h
    exact hy0 h.symm
  change 1 ≤ Specs.YeChenExp.Green.planeGreen (centralPiece c Γ m) 0 y
  rw [green_eq_log hr (hcomp.symm ▸ hyU) hy0]
  have hh := Real.log_le_log hyη0 hyη.le
  rw [Real.log_exp] at hh
  exact le_neg.mpr hh

private theorem relative_width_lower {c x : ℂ} {Γ : Set ℂ} {q m i : ℕ}
    {δ C : ℝ} {h : ℂ → ℂ} (hC : 0 < C)
    (hΓ : PuzzleBoundary c Γ) (hadm : PuzzleAdmissible c Γ x q m)
    (hip : 1 ≤ i) (hi : i ≤ q) (hδ : 0 < δ)
    (hy : lagPoint c x q 0 ≠ 0)
    (hh0 : h 0 = lagPoint c x q i) (hh : UnivalentOn (disk 0 δ) h)
    (he : EqOn ((f c)^[i] ∘ h) (relativeTerminal (lagPoint c x q 0)) (disk 0 δ))
    (hm : MapsTo h (disk 0 δ) (lagPiece c Γ x q m i))
    (herror : ∀ {χ ψ}, IsLagRiemannPair c Γ x q m i χ ψ →
      |‖deriv (relativeLagMap c x q i χ) 0‖ - 2 * relativeWidth c Γ x q m i| ≤
        C * Real.exp (-(lagHeight c Γ x q m 0).toReal) * relativeWidth c Γ x q m i) :
    δ / (2 + C) ≤ relativeWidth c Γ x q m i := by
  obtain ⟨χ, ψ, hpair⟩ := exists_marked_chart hΓ hadm hi
  let g := ψ ∘ h
  let L := relativeLagMap c x q i χ
  let y := lagPoint c x q 0
  have hz : (0 : ℂ) ∈ disk 0 δ := mem_ball_self hδ
  have hp := hpair.1
  have hg0 : g 0 = 0 := by
    change ψ (h 0) = 0
    rw [hh0, ← hpair.2]
    exact hp.2.2.2.2.1 (mem_ball_self zero_lt_one)
  have hg (v : ℂ) (hv : v ∈ disk 0 δ) : DifferentiableAt ℂ g v :=
    (hp.2.1.2 _ (hm hv)).comp v (hh.1.2 v hv)
  have hgSchwarz : ‖deriv g 0‖ ≤ 1 / δ := by
    apply Complex.norm_deriv_le_div_of_mapsTo_ball (R₂ := 1)
      (fun v hv => (hg v hv).differentiableWithinAt) _ hδ
    rw [hg0]
    exact fun v hv => ball_subset_closedBall (hp.2.2.2.1 (hm hv))
  have hL0 : L 0 = 0 := by
    change (f c)^[i-1] (χ 0) - lagPoint c x q 1 = 0
    rw [hpair.2]
    apply sub_eq_zero.mpr
    change (f c)^[i-1] ((f c)^[q-i] x) = (f c)^[q-1] x
    rw [← iterate_add_apply, show i-1 + (q-i) = q-1 by omega]
  have hL : DifferentiableAt ℂ L 0 := by
    have hF : Differentiable ℂ (f c) := by unfold f; fun_prop
    exact (((hF.iterate (i-1)) _).comp 0 (hp.1.2 _ (mem_ball_self zero_lt_one))).sub_const _
  have hlift : (fun v => y * Complex.exp (L (g v))) =ᶠ[𝓝 (0 : ℂ)] relativeTerminal y := by
    filter_upwards [isOpen_ball.mem_nhds hz] with v hv
    have hexp := relativeLagMap_exp hip hi hpair (g v)
    change (f c)^[i] (χ (g v)) = y * Complex.exp (L (g v)) at hexp
    rw [show χ (g v) = h v from hp.2.2.2.2.2 (hm hv)] at hexp
    exact hexp.symm.trans (he hv)
  have hd : HasDerivAt (fun v => y * Complex.exp (L (g v)))
      (y * (deriv L 0 * deriv g 0)) 0 := by
    have hcomp := (show HasDerivAt L (deriv L 0) (g 0) by rw [hg0]; exact hL.hasDerivAt).comp
      0 (hg 0 hz).hasDerivAt
    have hexp := ((Complex.hasDerivAt_exp _).comp 0 hcomp).const_mul y
    simpa only [Function.comp_apply, hg0, hL0, Complex.exp_zero, one_mul] using hexp
  have htau : HasDerivAt (relativeTerminal y) y 0 := by
    change HasDerivAt (fun v => y * (1 + v)) y 0
    simpa using (((hasDerivAt_id (0 : ℂ)).const_add 1).const_mul y)
  have hnorm : 1 = ‖deriv L 0‖ * ‖deriv g 0‖ := by
    have heq := congrArg norm (hd.deriv.symm.trans (hlift.deriv_eq.trans htau.deriv))
    rw [norm_mul, norm_mul] at heq
    exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hy) ((mul_one ‖y‖).trans heq.symm)
  have hD : δ ≤ ‖deriv L 0‖ := by
    suffices 1 ≤ ‖deriv L 0‖ / δ by simpa only [one_mul] using (le_div_iff₀ hδ).mp this
    calc
      1 = ‖deriv L 0‖ * ‖deriv g 0‖ := hnorm
      _ ≤ ‖deriv L 0‖ * (1 / δ) := mul_le_mul_of_nonneg_left hgSchwarz (norm_nonneg _)
      _ = ‖deriv L 0‖ / δ := by ring
  have hW := relativeWidth_nonneg c Γ x q m i
  have hex : Real.exp (-(lagHeight c Γ x q m 0).toReal) ≤ 1 := by
    rw [Real.exp_le_one_iff]; exact neg_nonpos.mpr ENNReal.toReal_nonneg
  apply (div_le_iff₀ (by linarith : 0 < 2 + C)).2
  have hbound := (le_abs_self _).trans (herror hpair)
  change ‖deriv L 0‖ - _ ≤ _ at hbound
  have hmul := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le hex) hW
  linarith

theorem disjoint_relative_inverse_branches : disjoint_relative_inverse_branches_type := by
  intro b hb
  let B := b / 2
  have hB : 0 < B := by positivity
  let S := Real.exp (-(4 * Real.pi / cutoffStripWidth B / B))
  obtain ⟨δ, hδ, hslit, hchart⟩ := relativeChart_disk (B := B) (Real.exp_pos (-(4 * Real.pi / cutoffStripWidth B / B)))
  have herr := relativeLagMap_deriv_error
  obtain ⟨C, hC, herror⟩ := herr
  refine ⟨δ, δ / (2 + C), Real.exp (-b), hδ, by positivity, Real.exp_pos _, ?_⟩
  intro c hc
  classical
  let R (Γ : Set ℂ) (m : ℕ) :=
    if H : PuzzleBoundary c Γ ∧ 0 ∉ puzzleBoundaryAt c Γ m
    then Classical.choose (central_small_disk H.1 H.2) else 1
  have hR (Γ : Set ℂ) (m : ℕ) : 0 < R Γ m := by
    unfold R
    split
    · rename_i H
      exact (Classical.choose_spec (central_small_disk H.1 H.2)).1
    · norm_num
  refine ⟨fun Γ m => R Γ m / (1 + δ), fun Γ m => div_pos (hR Γ m) (by positivity), ?_⟩
  intro x q
  dsimp only
  intro hr hrs hgap
  by_cases hq : 0 < q
  swap
  · exact ⟨fun _ _ => 0, fun _ hip hi => by omega,
      fun _ hip hi => by omega, fun _ _ _ _ _ _ _ hip hi => by omega⟩
  have hbEq : 2 * B = b := by dsimp [B]; ring
  obtain ⟨h, hh, hd⟩ := chart_branches hB hslit hchart hc hq hr
    (by rwa [hbEq]) (by rwa [hbEq]) (S := S) rfl
  refine ⟨h, hh, hd, ?_⟩
  intro Γ m hΓ h0 hadm hp i hip hi
  have hspec := Classical.choose_spec (central_small_disk hΓ h0)
  have hR' : R Γ m = Classical.choose (central_small_disk hΓ h0) := dite_eq_left ⟨hΓ, h0⟩
  rw [← hR'] at hspec
  have hy : lagPoint c x q 0 ∈ disk 0 (R Γ m) := by
    apply mem_ball_zero_iff.mpr
    exact hp.trans_le (div_le_self (hR Γ m).le (by linarith))
  have hcent : lagPiece c Γ x q m 0 = centralPiece c Γ m := by
    change puzzlePiece c Γ (m+0) (lagPoint c x q 0) = _
    rw [Nat.add_zero]
    exact (connectedComponentIn_eq (hspec.2.1 hy)).symm
  have hτ : MapsTo (relativeTerminal (lagPoint c x q 0)) (disk 0 δ) (lagPiece c Γ x q m 0) := by
    rw [hcent]
    intro v hv
    apply hspec.2.1
    apply mem_ball_zero_iff.mpr
    change ‖lagPoint c x q 0 * (1 + v)‖ < _
    rw [norm_mul]
    have hnorm : ‖1 + v‖ ≤ 1 + δ :=
      (norm_add_le (1 : ℂ) v).trans (by rw [norm_one]; linarith [mem_ball_zero_iff.mp hv])
    exact (mul_le_mul_of_nonneg_left hnorm hr.le).trans_lt
      ((lt_div_iff₀ (by positivity)).mp hp)
  obtain ⟨hh0, hhu, hhe⟩ := hh i hip hi
  have hm := (relativeBranch_mapsTo_lagPiece_iff hadm hip hi hδ hh0 hhu hhe).2 hτ
  have ht : 1 ≤ (lagHeight c Γ x q m 0).toReal := by
    change 1 ≤ (green (lagPiece c Γ x q m 0) 0 (lagPoint c x q 0)).toReal
    rw [hcent]
    exact hspec.2.2 _ hy (norm_pos_iff.mp hr)
  exact ⟨hm, relative_width_lower hC hΓ hadm hip hi hδ (norm_pos_iff.mp hr)
    hh0 hhu hhe hm (fun hχ => herror hΓ hadm hip hi hχ hcent ht)⟩

end YeChenExp
