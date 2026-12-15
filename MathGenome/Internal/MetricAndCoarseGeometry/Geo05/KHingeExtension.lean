import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KHingeStep
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KHingeExtension

set_option autoImplicit false

namespace Geo05.HingeExtension

universe u

variable {X : Type u} [MetricSpace X]

private def swap {x a b : X} (H : Hinge x a b) : Hinge x b a :=
  ⟨H.right, H.left⟩

private theorem totalLength_swap {x a b : X} (H : Hinge x a b) :
    (swap H).totalLength = H.totalLength :=
  add_comm _ _

private theorem prediction_swap (hX : LocallyCBB 0 X) {x a b : X} (H : Hinge x a b) :
    (swap H).prediction = H.prediction := by
  by_cases ha : 0 < dist x a
  · by_cases hb : 0 < dist x b
    · let A : GermRepresentative x := ⟨a, ha, H.left⟩
      let B : GermRepresentative x := ⟨b, hb, H.right⟩
      have hang := (LowerAngles.jointLimitOfLocallyCBB hX x A.toGerm B.toGerm).1
      rw [(swap H).prediction_of_angle hb ha (KAngleTriangle.hasGermAngle_comm.mp hang),
        H.prediction_of_angle ha hb hang, KChord.chord_eq_sqrt, KChord.chord_eq_sqrt]
      congr 1
      ring
    · have hz : dist x b = 0 := le_antisymm (le_of_not_gt hb) dist_nonneg
      rw [(swap H).prediction_eq_dist_of_zero_leg (Or.inl hz),
        H.prediction_eq_dist_of_zero_leg (Or.inr hz), dist_comm]
  · have hz : dist x a = 0 := le_antisymm (le_of_not_gt ha) dist_nonneg
    rw [(swap H).prediction_eq_dist_of_zero_leg (Or.inr hz),
      H.prediction_eq_dist_of_zero_leg (Or.inl hz), dist_comm]

private theorem length_decrease {ell s t h u P : ℝ}
    (hell : 0 < ell) (hs : 0 ≤ s) (ht : 0 < t) (hP : 0 ≤ P)
    (hlow : ell / 18 < h) (hht : h < t) (hlen : s + t < ell)
    (hu : u ≤ s + h) (hgap : P ≤ s + t)
    (hbound : u ^ 2 + (t - h) ^ 2 + (t - h) * (h ^ 2 + u ^ 2 - s ^ 2) / h ≤ P ^ 2) :
    (s + t - P) / 36 ≤ s + h - u := by
  have hh : 0 < h := (div_pos hell (by norm_num)).trans hlow
  let r := s + t
  let δ := s + h - u
  have hr : 0 < r := add_pos_of_nonneg_of_pos hs ht
  have hδ : 0 ≤ δ := sub_nonneg.mpr hu
  -- Clearing the denominator exposes the squared slack in the triangle inequality.
  have hmodel : h * (r ^ 2 - P ^ 2) ≤ t * ((s + h) ^ 2 - u ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hbound hh.le
    have heq :
        h * (u ^ 2 + (t - h) ^ 2 + (t - h) * (h ^ 2 + u ^ 2 - s ^ 2) / h) =
          h * r ^ 2 - t * ((s + h) ^ 2 - u ^ 2) := by
      dsimp [r]
      field_simp [hh.ne']
      ring
    rw [heq] at hmul
    linarith only [hmul]
  have hfactor : (s + h) ^ 2 - u ^ 2 ≤ 2 * r * δ := by
    calc
      (s + h) ^ 2 - u ^ 2 = (s + h + u) * δ := by dsimp [δ]; ring
      _ ≤ 2 * r * δ := mul_le_mul_of_nonneg_right (by dsimp [r]; linarith) hδ
  have hprod : (h * r) * (r - P) ≤ (h * r) * (36 * δ) := by
    calc
      (h * r) * (r - P) = h * (r * (r - P)) := by ring
      _ ≤ h * (r ^ 2 - P ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hh.le
        have := mul_nonneg hP (sub_nonneg.mpr (show P ≤ r from hgap))
        nlinarith only [this]
      _ ≤ t * ((s + h) ^ 2 - u ^ 2) := hmodel
      _ ≤ t * (2 * r * δ) := mul_le_mul_of_nonneg_left hfactor ht.le
      _ ≤ (18 * h) * (2 * r * δ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (h * r) * (36 * δ) := by ring
  have hcancel := (mul_le_mul_iff_right₀ (mul_pos hh hr)).mp hprod
  change r - P ≤ 36 * δ at hcancel
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 36)).2 (by linarith only [hcancel])

private theorem decrease_of_ordered_legs (hgeo : Geodesic X) (hX : LocallyCBB 0 X)
    (p : X) (ell : ℝ) (hell : 0 < ell)
    (hshort : ∀ {x a b : X} (H : Hinge x a b),
      (a ∈ Metric.ball p ell ∨ b ∈ Metric.ball p ell) →
      H.totalLength < 2 * ell / 3 → H.SatisfiesComparison)
    {x a b : X} (H : Hinge x a b) (he : a = p ∨ b = p)
    (hst : dist x a ≤ dist x b) (hlen : H.totalLength < ell)
    (hfail : H.FailsComparison) :
    ∃ (y : X) (J : Hinge y a b), J.prediction ≤ H.prediction ∧
      J.totalLength ≤ H.totalLength - (dist a b - H.prediction) / 36 := by
  have hpos (hz : dist x a = 0 ∨ dist x b = 0) : False := by
    change H.prediction < dist a b at hfail
    rw [H.prediction_eq_dist_of_zero_leg hz] at hfail
    exact (lt_irrefl _) hfail
  have hs := lt_of_le_of_ne dist_nonneg (fun heq => hpos (Or.inl heq.symm))
  have ht := lt_of_le_of_ne dist_nonneg (fun heq => hpos (Or.inr heq.symm))
  have hnear : a ∈ Metric.ball p ell ∨ b ∈ Metric.ball p ell := by
    rcases he with rfl | rfl
    · exact Or.inl (Metric.mem_ball_self hell)
    · exact Or.inr (Metric.mem_ball_self hell)
  have hlong : 2 * ell / 3 ≤ H.totalLength :=
    le_of_not_gt fun hlt => (H.failsComparison_iff_not.mp hfail) (hshort H hnear hlt)
  let s := dist x a
  let t := dist x b
  let h := (2 * ell / 3 - s) / 3
  obtain ⟨hh, hlow, _, _, hyb, _, _, hu, _, _, _, forward, _, _, _, _, _, hjoin, hnext⟩ :=
    HingeStep.step hgeo hX p ell hell hshort H he hs ht hst hlong hlen hfail
  let y := H.right.val ⟨h, hh.1.le, hh.2.le⟩
  let u := dist y a
  obtain ⟨join⟩ := hjoin
  let J : Hinge y a b := ⟨join, forward⟩
  obtain ⟨_, _, hbound, hpred, _, _⟩ := hnext join
  have htri : dist a b ≤ s + t := by
    simpa only [s, t, dist_comm a x] using dist_triangle a x b
  have hgap : H.prediction < dist a b := hfail
  have hdrop := length_decrease hell hs.le ht H.prediction_nonneg hlow hh.2 hlen
    (show u ≤ s + h from by change u + h ≤ s + 2 * h at hu; linarith only [hu])
    (hgap.le.trans htri) hbound
  have hδ : (dist a b - H.prediction) / 36 ≤ s + h - u :=
    (div_le_div_of_nonneg_right (sub_le_sub_right htri _) (by norm_num)).trans hdrop
  refine ⟨y, J, hpred, ?_⟩
  change u + dist y b ≤ s + t - _
  rw [show dist y b = t - h from hyb]
  linarith only [hδ]

theorem extension : HingeExtensionSpec.extension.{u} := by
  intro X _ hgeo hX p ell hell hshort x a b H he hlen
  change Hinge x a b at H
  by_contra hbad
  have hfail : H.FailsComparison := H.failsComparison_iff_not.mpr hbad
  let P₀ := H.prediction
  let ε := (dist a b - P₀) / 36
  have hε : 0 < ε :=
    div_pos (sub_pos.mpr (show P₀ < dist a b from hfail)) (by norm_num)
  -- Keep the same endpoints and an upper bound on the prediction at every step.
  let totals : Set ℝ := {r | ∃ (y : X) (J : Hinge y a b),
    J.totalLength = r ∧ r < ell ∧ J.prediction ≤ P₀}
  have hne : totals.Nonempty := ⟨H.totalLength, x, H, rfl, hlen, le_rfl⟩
  have hbdd : BddBelow totals := by
    refine ⟨0, ?_⟩
    rintro r ⟨y, J, rfl, _, _⟩
    exact add_nonneg dist_nonneg dist_nonneg
  obtain ⟨r, ⟨y, J, hr, hrlen, hrpred⟩, hri⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf totals) hε)
  have hJlen : J.totalLength < ell := hr ▸ hrlen
  have hJfail : J.FailsComparison := hrpred.trans_lt hfail
  have hstep : ∃ (z : X) (K : Hinge z a b), K.prediction ≤ J.prediction ∧
      K.totalLength ≤ J.totalLength - (dist a b - J.prediction) / 36 := by
    rcases le_total (dist y a) (dist y b) with hst | hts
    · exact decrease_of_ordered_legs hgeo hX p ell hell hshort J he hst hJlen hJfail
    · have hswap : (swap J).FailsComparison := by
        change (swap J).prediction < dist b a
        rw [prediction_swap hX, dist_comm b a]
        exact hJfail
      obtain ⟨z, K, hp, hl⟩ := decrease_of_ordered_legs hgeo hX p ell hell hshort
        (swap J) he.symm hts ((totalLength_swap J).trans_lt hJlen) hswap
      refine ⟨z, swap K, ?_, ?_⟩
      · simpa only [prediction_swap hX] using hp
      · simpa only [totalLength_swap, prediction_swap hX, dist_comm b a] using hl
  obtain ⟨z, K, hKpred, hKlen⟩ := hstep
  have hεle : ε ≤ (dist a b - J.prediction) / 36 :=
    div_le_div_of_nonneg_right (sub_le_sub_left hrpred _) (by norm_num)
  have hKdrop : K.totalLength ≤ r - ε := by linarith only [hr, hKlen, hεle]
  have hKmem : K.totalLength ∈ totals :=
    ⟨z, K, rfl, by linarith only [hKdrop, hε, hrlen], hKpred.trans hrpred⟩
  have hiK := csInf_le hbdd hKmem
  linarith only [hiK, hri, hKdrop]

end Geo05.HingeExtension
