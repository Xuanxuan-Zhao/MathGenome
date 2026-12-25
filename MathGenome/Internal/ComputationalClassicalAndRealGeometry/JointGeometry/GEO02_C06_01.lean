import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_01_Jump
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_01_Effective
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_01

namespace JointGeometry.GEO02_C06_01

open Polynomial Filter
open scoped Topology
open Specs.JointGeometry.GEO02_IndexDefs
open Specs.JointGeometry.GEO02_C06_01

private theorem endpoint_neBot (right : Bool) (a : EReal) :
    (endpointFilter right a).NeBot := by
  induction a using EReal.rec with
  | bot => exact atBot_neBot
  | top => exact atTop_neBot
  | coe r => cases right <;> simp only [endpointFilter, EReal.rec_coe, Bool.false_eq_true,
      ite_false, ite_true] <;> infer_instance

private theorem eventually_in_interval {a b : EReal} (hab : a < b) :
    (∀ᶠ (x : ℝ) in endpointFilter true a, a < (x : EReal) ∧ (x : EReal) < b) ∧
      (∀ᶠ (x : ℝ) in endpointFilter false b, a < (x : EReal) ∧ (x : EReal) < b) := by
  induction a using EReal.rec with
  | top => exact (not_lt_of_ge le_top hab).elim
  | bot =>
    induction b using EReal.rec with
    | bot => exact (lt_irrefl _ hab).elim
    | top => simp
    | coe b =>
      simp only [endpointFilter, EReal.rec_bot, EReal.rec_coe, Bool.false_eq_true, ite_false,
        EReal.bot_lt_coe, true_and, EReal.coe_lt_coe_iff]
      exact ⟨eventually_lt_atBot b, eventually_mem_nhdsWithin⟩
  | coe a =>
    induction b using EReal.rec with
    | bot => exact (not_lt_of_ge bot_le hab).elim
    | top =>
      simp only [endpointFilter, EReal.rec_top, EReal.rec_coe, ite_true,
        EReal.coe_lt_top, and_true, EReal.coe_lt_coe_iff]
      exact ⟨eventually_mem_nhdsWithin, eventually_gt_atTop a⟩
    | coe b =>
      simp only [endpointFilter, EReal.rec_coe, ite_true, Bool.false_eq_true, ite_false,
        EReal.coe_lt_coe_iff]
      have h := EReal.coe_lt_coe_iff.mp hab
      exact ⟨eventually_mem_nhdsWithin.and ((eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds),
        ((eventually_gt_nhds h).filter_mono nhdsWithin_le_nhds).and eventually_mem_nhdsWithin⟩

private theorem sign_eq_on_interval (p : ℝ[X]) {a b : EReal}
    (h : ∀ x : ℝ, a < (x : EReal) → (x : EReal) < b → p.eval x ≠ 0)
    {x y : ℝ} (hx : a < (x : EReal) ∧ (x : EReal) < b)
    (hy : a < (y : EReal) ∧ (y : EReal) < b) :
    SignType.sign (p.eval x) = SignType.sign (p.eval y) := by
  let I : Set ℝ := {z | a < (z : EReal) ∧ (z : EReal) < b}
  have hI : IsPreconnected I := Set.OrdConnected.isPreconnected ⟨by
    intro u hu v hv z hz
    exact ⟨hu.1.trans_le (EReal.coe_le_coe_iff.mpr hz.1),
      (EReal.coe_le_coe_iff.mpr hz.2).trans_lt hv.2⟩⟩
  have no_cross {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I)
      (hu' : p.eval u ≤ 0) (hv' : 0 ≤ p.eval v) : False := by
    obtain ⟨z, hz, hzero⟩ :=
      hI.intermediate_value hu hv p.continuous.continuousOn ⟨hu', hv'⟩
    exact h z hz.1 hz.2 hzero
  obtain hneg | hpos := lt_or_gt_of_ne (h x hx.1 hx.2)
  · rw [sign_eq_neg_one_iff.mpr hneg, eq_comm, sign_eq_neg_one_iff]
    exact lt_of_not_ge fun hy' => no_cross hx hy hneg.le hy'
  · rw [sign_eq_one_iff.mpr hpos, eq_comm, sign_eq_one_iff]
    exact lt_of_not_ge fun hy' => no_cross hy hx hy' hpos.le

private theorem variation_eq_of_no_roots (l : List ℝ[X]) {a b : EReal} (hab : a < b)
    (h : ∀ p ∈ l, ∀ x : ℝ, a < (x : EReal) → (x : EReal) < b → p.eval x ≠ 0) :
    oneSidedVariation l true a = oneSidedVariation l false b := by
  obtain ⟨x, hx⟩ := EReal.exists_between_coe_real hab
  obtain ⟨ha, hb⟩ := eventually_in_interval hab
  have hneA := endpoint_neBot true a
  have hneB := endpoint_neBot false b
  unfold oneSidedVariation
  congr 2
  apply List.map_congr_left
  intro p hp
  have hleft : ∀ᶠ y in endpointFilter true a, SignType.sign (p.eval y) = SignType.sign (p.eval x) :=
    ha.mono fun _ hy => sign_eq_on_interval p (h p hp) hy hx
  have hright : ∀ᶠ y in endpointFilter false b, SignType.sign (p.eval y) = SignType.sign (p.eval x) :=
    hb.mono fun _ hy => sign_eq_on_interval p (h p hp) hy hx
  rw [GEO02_C06_01_Sides.eventualSign_of_eventually_sign _ _ _ hleft,
    GEO02_C06_01_Sides.eventualSign_of_eventually_sign _ _ _ hright]

/-- Partition at an interior cut and telescope the one-sided jumps. -/
private theorem variation_eq_sum_jumps (l : List ℝ[X]) (s : Finset ℝ) (a b : EReal)
    (hab : a < b)
    (hs : ∀ x ∈ s, a < (x : EReal) ∧ (x : EReal) < b)
    (hroots : ∀ p ∈ l, ∀ x : ℝ, a < (x : EReal) → (x : EReal) < b → p.eval x = 0 → x ∈ s) :
    (∑ x ∈ s, (oneSidedVariation l false (x : EReal) - oneSidedVariation l true (x : EReal))) =
      oneSidedVariation l true a - oneSidedVariation l false b := by
  classical
  induction s using Finset.strongInductionOn generalizing a b with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨c, hc⟩ := h
      obtain ⟨hac, hcb⟩ := hs c hc
      let left := s.filter fun x => x < c
      let right := s.filter fun x => c < x
      have left_lt : left ⊂ s :=
        (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨c, hc, by simp⟩
      have right_lt : right ⊂ s :=
        (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ⟨c, hc, by simp⟩
      have hleft := ih left left_lt a (c : EReal) hac
        (fun x hx => by
          obtain ⟨hxs, hxc⟩ := Finset.mem_filter.mp hx
          exact ⟨(hs x hxs).1, EReal.coe_lt_coe hxc⟩)
        (fun p hp x hax hxc hp0 =>
          Finset.mem_filter.mpr ⟨hroots p hp x hax (hxc.trans hcb) hp0, EReal.coe_lt_coe_iff.mp hxc⟩)
      have hright := ih right right_lt (c : EReal) b hcb
        (fun x hx => by
          obtain ⟨hxs, hcx⟩ := Finset.mem_filter.mp hx
          exact ⟨EReal.coe_lt_coe hcx, (hs x hxs).2⟩)
        (fun p hp x hcx hxb hp0 =>
          Finset.mem_filter.mpr ⟨hroots p hp x (hac.trans hcx) hxb hp0, EReal.coe_lt_coe_iff.mp hcx⟩)
      have hpartition : left ∪ right = s.erase c := by
        ext x
        simp only [left, right, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
        rw [← and_or_left, ← ne_iff_lt_or_gt, and_comm]
      have hdis : Disjoint left right := Finset.disjoint_left.mpr fun _ hx hy =>
        (not_lt_of_ge (Finset.mem_filter.mp hx).2.le) (Finset.mem_filter.mp hy).2
      rw [← Finset.sum_erase_add _ _ hc, ← hpartition, Finset.sum_union hdis, hleft, hright]
      abel
    · rw [Finset.not_nonempty_iff_eq_empty.mp h] at hroots ⊢
      have heq := variation_eq_of_no_roots l hab fun p hp x hax hxb hzero =>
        Finset.notMem_empty _ (hroots p hp x hax hxb hzero)
      rw [Finset.sum_empty, heq, sub_self]

private theorem localIndex_eq_zero_of_eval_ne_zero (A B : ℝ[X]) (r : ℝ)
    (hB : B ≠ 0) (hr : B.eval r ≠ 0) : localIndex A B r = 0 := by
  have hmult : B.rootMultiplicity r = 0 := Polynomial.rootMultiplicity_eq_zero hr
  have hright : infinitySign A B (endpointFilter true (r : EReal)) = 0 := by
    rw [GEO02_C06_01_Sides.quotient_infinitySign A B r true hB]
    simp [hmult]
  change (if infinitySign A B (endpointFilter true (r : EReal)) ≠ 0 ∧ _ then _ else _) = _
  simp [hright]

theorem cauchyIndexFormula : CauchyIndexFormula := by
  classical
  intro A B a b hB hab
  let l := signedRemainders A B
  let s := l.toFinset.biUnion fun p => interiorRoots p a b
  have mem_interior {p : ℝ[X]} {x : ℝ} :
      x ∈ interiorRoots p a b ↔ x ∈ p.roots ∧ a < (x : EReal) ∧ (x : EReal) < b := by
    simp [interiorRoots]
  have hs : ∀ x ∈ s, a < (x : EReal) ∧ (x : EReal) < b := by
    intro x hx
    obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hx
    exact (mem_interior.mp hxp).2
  have hroots : ∀ p ∈ l, ∀ x : ℝ,
      a < (x : EReal) → (x : EReal) < b → p.eval x = 0 → x ∈ s := by
    intro p hp x hax hxb hzero
    have hp0 : p ≠ 0 := ne_zero_of_mem_sturmSeq hp
    exact Finset.mem_biUnion.mpr ⟨p, List.mem_toFinset.mpr hp,
      mem_interior.mpr ⟨(mem_roots hp0).mpr hzero, hax, hxb⟩⟩
  have hsum := variation_eq_sum_jumps l s a b hab hs hroots
  simp_rw [show ∀ x : ℝ, oneSidedVariation l false (x : EReal) -
    oneSidedVariation l true (x : EReal) = localIndex A B x from
      fun x => GEO02_C06_01_Jump.local_jump A B x hB] at hsum
  have hsub : interiorRoots B a b ⊆ s := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨B, List.mem_toFinset.mpr (mem_sturmSeq_self hB), hx⟩
  rw [cauchyIndex, ← hsum]
  apply Finset.sum_subset hsub
  intro x hx hnot
  apply localIndex_eq_zero_of_eval_ne_zero A B x hB
  exact fun hz => hnot (mem_interior.mpr ⟨(mem_roots hB).mpr hz, hs x hx⟩)

theorem finiteSigns : FiniteSigns :=
  GEO02_C06_01_Sides.finite_signs

theorem infiniteSigns : InfiniteSigns :=
  GEO02_C06_01_Sides.infinite_signs

theorem effectiveIndexFormula : EffectiveIndexFormula := by
  intro K E O order A B a b hA hB hB0 hab
  have hreal : Specs.GEO02.EffectiveIndex.realPolynomial E B ≠ 0 :=
    (Polynomial.map_ne_zero_iff K.subtype_injective).2 hB0
  obtain ⟨hvalid, hchain⟩ := GEO02.EffectiveIndex.chainExact K E order A B hA hB hB0
  rw [GEO02.EffectiveIndex.variationExact K E O order true a _ hvalid,
    GEO02.EffectiveIndex.variationExact K E O order false b _ hvalid, hchain]
  exact cauchyIndexFormula _ _ _ _ hreal hab

end JointGeometry.GEO02_C06_01
