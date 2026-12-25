import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_IndexDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_01_Sides
import Mathlib.Analysis.Polynomial.Order
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Basic.Sign.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace JointGeometry.GEO02_C06_01_Sides

open Filter Polynomial SignType
open scoped Topology
open JointGeometry.GEO02_IndexDefs

theorem eventualSign_of_eventually_sign :
    Specs.JointGeometry.GEO02_C06_01_Sides.EventualSignOfPointwiseSign := by
  intro p l hl s hs
  classical
  unfold Specs.JointGeometry.GEO02_IndexDefs.eventualSign
  cases s
  · have hzero := hs.mono fun x hx => sign_eq_zero_iff.mp hx
    have hn₁ : ¬ ∀ᶠ x in l, 0 < p.eval x := fun h =>
      (h.and hzero).exists.elim fun x hx => (ne_of_gt hx.1) hx.2
    have hn₂ : ¬ ∀ᶠ x in l, p.eval x < 0 := fun h =>
      (h.and hzero).exists.elim fun x hx => (ne_of_lt hx.1) hx.2
    simp [hn₁, hn₂]
  · have hneg := hs.mono fun x hx => sign_eq_neg_one_iff.mp hx
    have hn : ¬ ∀ᶠ x in l, 0 < p.eval x := fun h =>
      (h.and hneg).exists.elim fun x hx => (not_lt_of_gt hx.1) hx.2
    rw [ite_eq_right hn, ite_eq_left hneg]
    rfl
  · exact ite_eq_left (hs.mono fun x hx => sign_eq_one_iff.mp hx)

private theorem sign_eventually_of_tendsto {l : Filter ℝ} {f : ℝ → ℝ} {c : ℝ}
    (h : Tendsto f l (𝓝 c)) (hc : c ≠ 0) :
    ∀ᶠ x in l, sign (f x) = sign c := by
  rcases lt_or_gt_of_ne hc with hn | hp
  · exact (h.eventually (eventually_lt_nhds hn)).mono fun x hx => by
      rw [sign_neg hn, sign_neg hx]
  · exact (h.eventually (eventually_gt_nhds hp)).mono fun x hx => by
      rw [sign_pos hp, sign_pos hx]

private theorem eval_factor_at_order {p : ℝ[X]} (hp : p ≠ 0) (r : ℝ) :
    ∃ q : ℝ[X], (∀ x : ℝ, p.eval x = (x - r) ^ p.rootMultiplicity r * q.eval x) ∧
      q.eval r = (p.taylor r).coeff (p.rootMultiplicity r) ∧ q.eval r ≠ 0 := by
  refine ⟨p /ₘ (X - C r) ^ p.rootMultiplicity r, fun x => ?_, ?_,
    eval_divByMonic_pow_rootMultiplicity_ne_zero r hp⟩
  · simpa only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] using
      congrArg (eval x) (p.pow_mul_divByMonic_rootMultiplicity_eq r).symm
  · rw [eval_divByMonic_eq_trailingCoeff_comp, taylor_apply, trailingCoeff,
      rootMultiplicity_eq_natTrailingDegree]

theorem finite_signs : Specs.JointGeometry.GEO02_C06_01_Sides.FiniteSigns := by
  intro p r hp
  obtain ⟨q, hq, hc, hq0⟩ := eval_factor_at_order hp r
  dsimp
  refine ⟨?_, hc ▸ hq0, ?_, ?_⟩
  · intro k hk
    apply coeff_eq_zero_of_lt_natTrailingDegree
    simpa only [taylor_apply, ← rootMultiplicity_eq_natTrailingDegree] using hk
  · have hs := sign_eventually_of_tendsto
      (q.continuous.continuousAt.continuousWithinAt (s := Set.Ioi r)) hq0
    filter_upwards [hs, self_mem_nhdsWithin (a := r) (s := Set.Ioi r)] with x hx hxr
    have hpos : 0 < x - r := sub_pos.mpr hxr
    rw [hq, sign_mul, sign_pos (pow_pos hpos _), one_mul, hx, hc]
  · have hs := sign_eventually_of_tendsto
      (q.continuous.continuousAt.continuousWithinAt (s := Set.Iio r)) hq0
    filter_upwards [hs, self_mem_nhdsWithin (a := r) (s := Set.Iio r)] with x hx hxr
    have hneg : x - r < 0 := sub_neg.mpr hxr
    rw [hq, sign_mul, sign_pow, sign_neg hneg, hx, hc, sign_mul, sign_pow,
      sign_neg (by norm_num : (-1 : ℝ) < 0), mul_comm]

private theorem sign_eval_atTop {p : ℝ[X]} (hp : p ≠ 0) :
    ∀ᶠ x : ℝ in atTop, sign (p.eval x) = sign p.leadingCoeff := by
  classical
  have hr : ∀ᶠ x : ℝ in atTop, ∀ r ∈ p.roots.toFinset, r < x :=
    (p.roots.toFinset.eventually_all).mpr fun r _ => eventually_gt_atTop r
  filter_upwards [hr] with x hx
  have hroots (r : ℝ) (hr : p.IsRoot r) : r < x :=
    hx r (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hr))
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp) with hn | hp
  · rw [sign_neg hn, sign_neg (eval_lt_zero_of_roots_lt_of_leadingCoeff_nonpos hroots hn.le)]
  · rw [sign_pos hp, sign_pos (zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg hroots hp.le)]

theorem infinite_signs : Specs.JointGeometry.GEO02_C06_01_Sides.InfiniteSigns := by
  intro p hp
  refine ⟨sign_eval_atTop hp, ?_⟩
  have hq : p.comp (-X) ≠ 0 := by simpa using hp
  have h := tendsto_neg_atBot_atTop.eventually (sign_eval_atTop hq)
  have hlc : (p.comp (-X)).leadingCoeff = p.leadingCoeff * (-1 : ℝ) ^ p.natDegree := by
    simp [mul_comm]
  simpa only [Function.comp_def, eval_comp, eval_neg, eval_X, neg_neg, hlc] using h

private theorem endpointFilter_real_le_nhds (right : Bool) (r : ℝ) :
    endpointFilter right (r : EReal) ≤ 𝓝 r := by
  cases right <;> exact nhdsWithin_le_nhds

private theorem endpointFilter_real_eventually_ne (right : Bool) (r : ℝ) :
    ∀ᶠ x in endpointFilter right (r : EReal), x ≠ r := by
  cases right
  · exact Eventually.mono (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[<] r, x < r)
      fun _ hx => ne_of_lt hx
  · exact Eventually.mono (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] r, r < x)
      fun _ hx => ne_of_gt hx

private theorem endpointFilter_real_neBot (right : Bool) (r : ℝ) :
    (endpointFilter right (r : EReal)).NeBot := by
  cases right
  · exact nhdsLT_neBot r
  · exact nhdsGT_neBot r

private theorem finite_sign_at_endpoint {p : ℝ[X]} (hp : p ≠ 0) (r : ℝ) (right : Bool) :
    ∀ᶠ x in endpointFilter right (r : EReal),
      sign (p.eval x) = eventualSign p (endpointFilter right (r : EReal)) ∧ p.eval x ≠ 0 := by
  have := endpointFilter_real_neBot right r
  have ⟨_, hc, hpR, hpL⟩ := finite_signs p r hp
  have hex : ∃ c : ℝ, c ≠ 0 ∧
      (∀ᶠ x in endpointFilter right (r : EReal), sign (p.eval x) = sign c) := by
    cases right
    · exact ⟨_, mul_ne_zero hc (pow_ne_zero _ (by norm_num)), hpL⟩
    · exact ⟨_, hc, hpR⟩
  obtain ⟨c, hc, hs⟩ := hex
  have he := eventualSign_of_eventually_sign p _ _ hs
  exact hs.mono fun x hx => ⟨hx.trans he.symm, fun hz => hc (sign_eq_zero_iff.mp (by simpa only [hz, sign_zero] using hx.symm))⟩

/-- Dividing the two factorizations cancels the smaller power of the displacement. -/
private theorem quotient_germ_of_orders {A B : ℝ[X]} (hA : A ≠ 0) (hB : B ≠ 0)
    (r : ℝ) {l : Filter ℝ} (hl : l ≤ 𝓝 r) (hne : ∀ᶠ x in l, x ≠ r) :
    ∃ (U V : ℝ[X]), U.eval r ≠ 0 ∧ V.eval r ≠ 0 ∧
      ((fun x => A.eval x / B.eval x) =ᶠ[l]
        (fun x => ((x - r) ^ (A.rootMultiplicity r - B.rootMultiplicity r) *
          (U.eval x / V.eval x)) / (x - r) ^ (B.rootMultiplicity r - A.rootMultiplicity r))) := by
  obtain ⟨U, hU, _, hU0⟩ := eval_factor_at_order hA r
  obtain ⟨V, hV, _, hV0⟩ := eval_factor_at_order hB r
  have hVlim : Tendsto (fun x => V.eval x) l (𝓝 (V.eval r)) :=
    V.continuous.continuousAt.mono_left hl
  have hVne : ∀ᶠ x in l, V.eval x ≠ 0 :=
    (sign_eventually_of_tendsto hVlim hV0).mono fun x hx hz =>
      hV0 (sign_eq_zero_iff.mp (by simpa only [hz, sign_zero] using hx.symm))
  refine ⟨U, V, hU0, hV0, ?_⟩
  filter_upwards [hne, hVne] with x hx hxV
  have hd : x - r ≠ 0 := sub_ne_zero.mpr hx
  simp only [hU x, hV x]
  rcases le_total (A.rootMultiplicity r) (B.rootMultiplicity r) with hab | hba
  · rw [Nat.sub_eq_zero_of_le hab, pow_zero, one_mul,
      ← pow_mul_pow_sub (x - r) hab]
    field_simp
  · rw [Nat.sub_eq_zero_of_le hba, pow_zero, div_one,
      ← pow_mul_pow_sub (x - r) hba]
    field_simp

theorem quotient_finite_limit : Specs.JointGeometry.GEO02_C06_01_Sides.QuotientFiniteLimit := by
  intro A B r hB h
  by_cases hA : A = 0
  · subst A
    exact ⟨0, by simp, by simp⟩
  have h := h.resolve_left hA
  let l := 𝓝[≠] r
  have hl : l ≤ 𝓝 r := nhdsWithin_le_nhds
  have hne : ∀ᶠ x in l, x ≠ r := self_mem_nhdsWithin
  obtain ⟨U, V, _, hV0, hg⟩ := quotient_germ_of_orders hA hB r hl hne
  simp only [Nat.sub_eq_zero_of_le h, pow_zero, div_one] at hg
  have hsub : Tendsto (fun x : ℝ => x - r) l (𝓝 (r - r)) :=
    (tendsto_id.mono_left hl).sub tendsto_const_nhds
  have hratio : Tendsto (fun x => U.eval x / V.eval x) l (𝓝 (U.eval r / V.eval r)) :=
    (U.continuous.continuousAt.mono_left hl).div
      (V.continuous.continuousAt.mono_left hl) hV0
  have hlim := ((hsub.pow _).mul hratio).congr' hg.symm
  refine ⟨_, hlim.mono_left (nhdsWithin_mono _ ?_), hlim.mono_left (nhdsWithin_mono _ ?_)⟩
  · exact fun x hx => ne_of_gt hx
  · exact fun x hx => ne_of_lt hx

private theorem sign_div_real (a b : ℝ) : sign (a / b) = sign a * sign b := by
  rw [div_eq_mul_inv, sign_mul]
  congr 1
  rcases lt_trichotomy b 0 with h | rfl | h
  · rw [sign_neg h, sign_neg (inv_lt_zero.mpr h)]
  · simp
  · rw [sign_pos h, sign_pos (inv_pos.mpr h)]

private theorem infinitySign_of_abs_tendsto {A B : ℝ[X]} {l : Filter ℝ} [l.NeBot]
    {s : SignType} (hs0 : s ≠ 0)
    (hs : ∀ᶠ x in l, sign (A.eval x / B.eval x) = s)
    (h : Tendsto (fun x => |A.eval x / B.eval x|) l atTop) :
    infinitySign A B l = (s : ℤ) := by
  classical
  delta JointGeometry.GEO02_IndexDefs.infinitySign Specs.JointGeometry.GEO02_IndexDefs.infinitySign
  cases s with
  | zero => exact (hs0 rfl).elim
  | neg =>
    have he : (fun x => |A.eval x / B.eval x|) =ᶠ[l] fun x => -(A.eval x / B.eval x) :=
      hs.mono fun _ hx => abs_of_neg (sign_eq_neg_one_iff.mp hx)
    have hb : Tendsto (fun x => A.eval x / B.eval x) l atBot :=
      tendsto_neg_atTop_iff.mp (h.congr' he)
    simp [hb, hb.not_tendsto disjoint_atBot_atTop]
  | pos =>
    have he : (fun x => |A.eval x / B.eval x|) =ᶠ[l] fun x => A.eval x / B.eval x :=
      hs.mono fun _ hx => abs_of_pos (sign_eq_one_iff.mp hx)
    simp [(h.congr' he)]

theorem quotient_infinitySign : Specs.JointGeometry.GEO02_C06_01_Sides.QuotientInfinitySign := by
  classical
  intro A B r right hB
  let l := endpointFilter right (r : EReal)
  have := endpointFilter_real_neBot right r
  change infinitySign A B l = _
  by_cases hp : A ≠ 0 ∧ A.rootMultiplicity r < B.rootMultiplicity r
  · rw [ite_eq_left hp]
    have hl : l ≤ 𝓝 r := endpointFilter_real_le_nhds right r
    have hne : ∀ᶠ x in l, x ≠ r := endpointFilter_real_eventually_ne right r
    obtain ⟨U, V, hU0, hV0, hg⟩ := quotient_germ_of_orders hp.1 hB r hl hne
    simp only [Nat.sub_eq_zero_of_le hp.2.le, pow_zero, one_mul] at hg
    let k := B.rootMultiplicity r - A.rootMultiplicity r
    have hpow : Tendsto (fun x : ℝ => |x - r| ^ k) l (𝓝[>] (0 : ℝ)) := by
      apply tendsto_nhdsWithin_iff.mpr
      have hs : Tendsto (fun x : ℝ => x - r) l (𝓝 (r - r)) :=
        (tendsto_id.mono_left hl).sub tendsto_const_nhds
      refine ⟨?_, hne.mono fun x hx => pow_pos (abs_pos.mpr (sub_ne_zero.mpr hx)) _⟩
      have hk : k ≠ 0 := Nat.sub_ne_zero_of_lt hp.2
      simpa only [sub_self, abs_zero, zero_pow hk] using hs.abs.pow k
    have huv : Tendsto (fun x => U.eval x / V.eval x) l (𝓝 (U.eval r / V.eval r)) :=
      (U.continuous.continuousAt.mono_left hl).div
        (V.continuous.continuousAt.mono_left hl) hV0
    have hinv : Tendsto (fun x : ℝ => (|x - r| ^ k)⁻¹) l atTop :=
      tendsto_inv_nhdsGT_zero.comp hpow
    have h := huv.abs.pos_mul_atTop (abs_pos.mpr (div_ne_zero hU0 hV0)) hinv
    have he : (fun x => |U.eval x / V.eval x| * (|x - r| ^ k)⁻¹) =ᶠ[l]
        (fun x => |A.eval x / B.eval x|) := by
      filter_upwards [hg] with x hx
      rw [← div_eq_mul_inv, hx]
      simp only [abs_div, abs_pow, k]
    have hsign : ∀ᶠ x in l, sign (A.eval x / B.eval x) = eventualSign A l * eventualSign B l ∧
        A.eval x / B.eval x ≠ 0 := by
      filter_upwards [finite_sign_at_endpoint hp.1 r right, finite_sign_at_endpoint hB r right]
        with x hA hxB
      exact ⟨by rw [sign_div_real, hA.1, hxB.1], div_ne_zero hA.2 hxB.2⟩
    apply infinitySign_of_abs_tendsto _ (hsign.mono fun _ hx => hx.1) (h.congr' he)
    obtain ⟨x, hx, hx0⟩ := hsign.exists
    exact fun hz => hx0 (sign_eq_zero_iff.mp (hx.trans hz))
  · rw [ite_eq_right hp]
    have hn : A = 0 ∨ B.rootMultiplicity r ≤ A.rootMultiplicity r := by
      by_cases hA : A = 0
      · exact Or.inl hA
      · exact Or.inr (le_of_not_gt fun h => hp ⟨hA, h⟩)
    obtain ⟨c, hright, hleft⟩ := quotient_finite_limit A B r hB hn
    have hf : Tendsto (fun x => A.eval x / B.eval x) l (𝓝 c) := by
      cases right
      · exact hleft
      · exact hright
    simp [Specs.JointGeometry.GEO02_IndexDefs.infinitySign, JointGeometry.GEO02_IndexDefs.infinitySign,
      not_tendsto_atTop_of_tendsto_nhds hf, not_tendsto_atBot_of_tendsto_nhds hf]

theorem quotient_pole_iff : Specs.JointGeometry.GEO02_C06_01_Sides.QuotientPoleIff := by
  classical
  intro A B r right hB
  let l := endpointFilter right (r : EReal)
  change infinitySign A B l ≠ 0 ↔ _
  have hform : infinitySign A B l =
      if A ≠ 0 ∧ A.rootMultiplicity r < B.rootMultiplicity r then
        ((eventualSign A l * eventualSign B l : SignType) : ℤ) else 0 :=
    quotient_infinitySign A B r right hB
  rw [hform]
  by_cases hp : A ≠ 0 ∧ A.rootMultiplicity r < B.rootMultiplicity r
  · rw [ite_eq_left hp, iff_true_intro hp, iff_true]
    have := endpointFilter_real_neBot right r
    obtain ⟨x, hxA, hxB⟩ :=
      ((finite_sign_at_endpoint hp.1 r right).and (finite_sign_at_endpoint hB r right)).exists
    rw [← hxA.1, ← hxB.1, ← sign_mul]
    have h : sign (A.eval x * B.eval x) ≠ 0 :=
      fun hz => mul_ne_zero hxA.2 hxB.2 (sign_eq_zero_iff.mp hz)
    cases hs : sign (A.eval x * B.eval x) <;> simp_all
  · simp [hp]

private theorem tendsto_add_finite_atTop {l : Filter ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (hf : Tendsto f l atTop) (hg : Tendsto g l (𝓝 c)) :
    Tendsto (fun x => f x + g x) l atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hf.eventually_ge_atTop (b - c + 1),
    hg.eventually (eventually_gt_nhds (show c - 1 < c by linarith))]
    with x hfx hgx
  linarith

private theorem tendsto_add_finite_atTop_iff {l : Filter ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (hg : Tendsto g l (𝓝 c)) :
    Tendsto (fun x => f x + g x) l atTop ↔ Tendsto f l atTop := by
  refine ⟨fun h => ?_, fun h => tendsto_add_finite_atTop h hg⟩
  simpa only [add_neg_cancel_right] using tendsto_add_finite_atTop h hg.neg

private theorem infinitySign_add_polynomial {A B Q : ℝ[X]} (r : ℝ) (right : Bool)
    (hB : B ≠ 0) :
    infinitySign (A + Q * B) B (endpointFilter right (r : EReal)) =
      infinitySign A B (endpointFilter right (r : EReal)) := by
  classical
  let l := endpointFilter right (r : EReal)
  have hQ : Tendsto (fun x => Q.eval x) l (𝓝 (Q.eval r)) :=
    Q.continuous.continuousAt.mono_left (endpointFilter_real_le_nhds right r)
  have he : (fun x => (A + Q * B).eval x / B.eval x) =ᶠ[l]
      (fun x => A.eval x / B.eval x + Q.eval x) := by
    filter_upwards [finite_sign_at_endpoint hB r right] with x hx
    rw [eval_add, eval_mul, add_div, mul_div_cancel_right₀ _ hx.2]
  have ht := tendsto_add_finite_atTop_iff (f := fun x => A.eval x / B.eval x) hQ
  have hb : Tendsto (fun x => A.eval x / B.eval x + Q.eval x) l atBot ↔
      Tendsto (fun x => A.eval x / B.eval x) l atBot := by
    simpa only [← tendsto_neg_atTop_iff, neg_add_rev, add_comm] using
      (tendsto_add_finite_atTop_iff (f := fun x => -(A.eval x / B.eval x)) hQ.neg)
  change infinitySign (A + Q * B) B l = infinitySign A B l
  simp only [JointGeometry.GEO02_IndexDefs.infinitySign, Specs.JointGeometry.GEO02_IndexDefs.infinitySign,
    tendsto_congr' he, ht, hb]

theorem localIndex_add_polynomial :
    Specs.JointGeometry.GEO02_C06_01_Sides.LocalIndexAddPolynomial := by
  intro A B Q r hB
  have hr := infinitySign_add_polynomial (A := A) (Q := Q) r true hB
  have hl := infinitySign_add_polynomial (A := A) (Q := Q) r false hB
  change infinitySign (A + Q * B) B (𝓝[>] r) = infinitySign A B (𝓝[>] r) at hr
  change infinitySign (A + Q * B) B (𝓝[<] r) = infinitySign A B (𝓝[<] r) at hl
  simp only [Specs.JointGeometry.GEO02_IndexDefs.localIndex, hr, hl]

theorem localIndex_cancel : Specs.JointGeometry.GEO02_C06_01_Sides.LocalIndexCancel := by
  intro A B D r _ hD
  classical
  have hc (right : Bool) :
      infinitySign (D * A) (D * B) (endpointFilter right (r : EReal)) =
        infinitySign A B (endpointFilter right (r : EReal)) := by
    have he : (fun x => (D * A).eval x / (D * B).eval x) =ᶠ[endpointFilter right (r : EReal)]
        (fun x => A.eval x / B.eval x) := by
      filter_upwards [finite_sign_at_endpoint hD r right] with x hx
      rw [eval_mul, eval_mul, mul_div_mul_left _ _ hx.2]
    simp only [JointGeometry.GEO02_IndexDefs.infinitySign, Specs.JointGeometry.GEO02_IndexDefs.infinitySign,
      tendsto_congr' he]
  have hr : infinitySign (D * A) (D * B) (𝓝[>] r) = infinitySign A B (𝓝[>] r) := hc true
  have hl : infinitySign (D * A) (D * B) (𝓝[<] r) = infinitySign A B (𝓝[<] r) := hc false
  simp only [Specs.JointGeometry.GEO02_IndexDefs.localIndex, hr, hl]

theorem localIndex_remainder : Specs.JointGeometry.GEO02_C06_01_Sides.LocalIndexRemainder := by
  intro A B r hB
  have h : A % B + (A / B) * B = A := EuclideanDomain.mod_add_div' A B
  simpa only [h] using (localIndex_add_polynomial (A % B) B (A / B) r hB).symm

end JointGeometry.GEO02_C06_01_Sides
