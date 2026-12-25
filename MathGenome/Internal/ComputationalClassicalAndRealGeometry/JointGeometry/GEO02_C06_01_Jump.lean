import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_01_Sides
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_01_Jump
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO02_C06_01_Jump

open Filter Polynomial SignType
open scoped Topology
open Specs.JointGeometry.GEO02_IndexDefs JointGeometry.GEO02_C06_01_Sides

open private endpointFilter_real_neBot finite_sign_at_endpoint
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_01_Sides

noncomputable section

private def sideSign (p : ℝ[X]) (r : ℝ) (right : Bool) : SignType :=
  eventualSign p (endpointFilter right (r : EReal))

private theorem sideSign_ne_zero {p : ℝ[X]} (hp : p ≠ 0) (r : ℝ) (right : Bool) :
    sideSign p r right ≠ 0 := by
  have := endpointFilter_real_neBot right r
  obtain ⟨x, hx, hxn⟩ := (finite_sign_at_endpoint hp r right).exists
  simpa only [sideSign, ← hx] using (sign_eq_zero_iff.not.mpr hxn)

private theorem sideSign_neg {p : ℝ[X]} (hp : p ≠ 0) (r : ℝ) (right : Bool) :
    sideSign (-p) r right = -sideSign p r right := by
  have := endpointFilter_real_neBot right r
  apply eventualSign_of_eventually_sign
  filter_upwards [finite_sign_at_endpoint hp r right] with x hx
  rw [eval_neg, Left.sign_neg, hx.1]
  rfl

private theorem sideSign_left {p : ℝ[X]} (hp : p ≠ 0) (r : ℝ) :
    sideSign p r false = sideSign p r true * (-1 : SignType) ^ p.rootMultiplicity r := by
  have ⟨_, _, hr, hl⟩ := finite_signs p r hp
  have := nhdsLT_neBot r
  have := nhdsGT_neBot r
  change eventualSign p (𝓝[<] r) = eventualSign p (𝓝[>] r) * _
  rw [eventualSign_of_eventually_sign p (𝓝[<] r) _ hl,
    eventualSign_of_eventually_sign p (𝓝[>] r) _ hr, sign_mul, sign_pow,
    sign_neg (by norm_num : (-1 : ℝ) < 0)]

private def edge (a b : SignType) : ℕ := if a = b then 0 else 1

private theorem edge_jump_eq_half (a b c d : SignType)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (edge a b : ℤ) - edge c d = (((c * d : SignType) : ℤ) - ((a * b : SignType) : ℤ)) / 2 := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | contradiction | decide

private theorem edge_neg_left (a b : SignType) (ha : a ≠ 0) (hb : b ≠ 0) :
    (edge (-a) b : ℤ) + edge a b = 1 := by
  cases a <;> cases b <;> first | contradiction | decide

private def edgeJump (p q : ℝ[X]) (r : ℝ) : ℤ :=
  (edge (sideSign p r false) (sideSign q r false) : ℤ) -
    edge (sideSign p r true) (sideSign q r true)

private theorem edgeJump_comm (p q : ℝ[X]) (r : ℝ) :
    edgeJump p q r = edgeJump q p r := by
  simp only [edgeJump, edge, eq_comm]

private theorem edgeJump_neg_left {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) (r : ℝ) :
    edgeJump (-p) q r = -edgeJump p q r := by
  have hl := edge_neg_left _ _ (sideSign_ne_zero hp r false) (sideSign_ne_zero hq r false)
  have hr := edge_neg_left _ _ (sideSign_ne_zero hp r true) (sideSign_ne_zero hq r true)
  unfold edgeJump
  rw [sideSign_neg hp, sideSign_neg hp]
  omega

private theorem edgeJump_eq_half {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) (r : ℝ) :
    edgeJump p q r = (((sideSign p r true * sideSign q r true : SignType) : ℤ) -
      ((sideSign p r false * sideSign q r false : SignType) : ℤ)) / 2 :=
  edge_jump_eq_half _ _ _ _ (sideSign_ne_zero hp r false) (sideSign_ne_zero hq r false)
    (sideSign_ne_zero hp r true) (sideSign_ne_zero hq r true)

private theorem edgeJump_eq_zero_of_order_eq {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (r : ℝ) (h : p.rootMultiplicity r = q.rootMultiplicity r) : edgeJump p q r = 0 := by
  rw [edgeJump_eq_half hp hq r, sideSign_left hp, sideSign_left hq, h]
  have hs : (-1 : SignType) * -1 = 1 := by decide
  have hprod : ∀ a b t : SignType, (a * t) * (b * t) = (a * b) * (t * t) := by
    intro a b t
    ac_rfl
  rw [hprod, ← mul_pow, hs, one_pow, mul_one, sub_self, Int.zero_ediv]

private theorem localIndex_eq_edgeJump_or_zero {p q : ℝ[X]} (hq : q ≠ 0) (r : ℝ) :
    localIndex p q r =
      if p ≠ 0 ∧ p.rootMultiplicity r < q.rootMultiplicity r then edgeJump p q r else 0 := by
  classical
  by_cases h : p ≠ 0 ∧ p.rootMultiplicity r < q.rootMultiplicity r
  · have hr := (quotient_pole_iff p q r true hq).mpr h
    have hl := (quotient_pole_iff p q r false hq).mpr h
    change infinitySign p q (𝓝[>] r) ≠ 0 at hr
    change infinitySign p q (𝓝[<] r) ≠ 0 at hl
    unfold Specs.JointGeometry.GEO02_IndexDefs.localIndex
    rw [ite_eq_left h, ite_eq_left ⟨hr, hl⟩, edgeJump_eq_half h.1 hq r]
    change (infinitySign p q (endpointFilter true (r : EReal)) -
      infinitySign p q (endpointFilter false (r : EReal))) / 2 = _
    rw [quotient_infinitySign p q r true hq, quotient_infinitySign p q r false hq]
    simp only [ite_eq_left h, sideSign]
  · have hr : infinitySign p q (𝓝[>] r) = 0 := by
      change infinitySign p q (endpointFilter true (r : EReal)) = 0
      simpa only [ite_eq_right h] using quotient_infinitySign p q r true hq
    simp [Specs.JointGeometry.GEO02_IndexDefs.localIndex, hr, h]

/-- At most one of a quotient and its reciprocal has a pole. When their
orders agree, the signs have the same relative parity on both sides. -/
private theorem edgeJump_eq_indices {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0) (r : ℝ) :
    edgeJump p q r = localIndex p q r + localIndex q p r := by
  rw [localIndex_eq_edgeJump_or_zero hq, localIndex_eq_edgeJump_or_zero hp]
  rcases lt_trichotomy (p.rootMultiplicity r) (q.rootMultiplicity r) with h | h | h
  · simp [hp, h, not_lt_of_gt h]
  · simp [h, edgeJump_eq_zero_of_order_eq hp hq r h]
  · simp [hq, h, not_lt_of_gt h, edgeJump_comm p q r]

private theorem localIndex_neg (p : ℝ[X]) {q : ℝ[X]} (hq : q ≠ 0) (r : ℝ) :
    localIndex (-p) q r = -localIndex p q r := by
  classical
  by_cases hp : p = 0
  · simp [hp, localIndex_eq_edgeJump_or_zero hq]
  have hn : -p ≠ 0 := neg_ne_zero.mpr hp
  have hm : (-p).rootMultiplicity r = p.rootMultiplicity r := by
    apply le_antisymm
    · rw [le_rootMultiplicity_iff hp, ← dvd_neg]
      exact pow_rootMultiplicity_dvd (-p) r
    · rw [le_rootMultiplicity_iff hn, dvd_neg]
      exact pow_rootMultiplicity_dvd p r
  rw [localIndex_eq_edgeJump_or_zero hq, localIndex_eq_edgeJump_or_zero hq]
  simp only [hm, ne_eq, neg_eq_zero]
  split_ifs
  · exact edgeJump_neg_left hp hq r
  · simp

private theorem variation_cons_cons {p q : ℝ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (tail : List ℝ[X]) (right : Bool) (r : ℝ) :
    oneSidedVariation (p :: q :: tail) right (r : EReal) =
      oneSidedVariation (q :: tail) right (r : EReal) +
        edge (sideSign p r right) (sideSign q r right) := by
  have hs (s : SignType) : sign s = s := by cases s <;> decide
  have hv := List.signVariations_cons_cons_of_ne_zero
    (tail.map fun u => sideSign u r right) (sideSign_ne_zero hp r right)
    (sideSign_ne_zero hq r right)
  simp only [hs] at hv
  have hvℤ := congrArg (fun n : ℕ => (n : ℤ)) hv
  unfold oneSidedVariation
  simp only [List.map_cons]
  change ((sideSign p r right :: sideSign q r right ::
    tail.map (fun u => sideSign u r right)).signVariations : ℤ) =
    ((sideSign q r right :: tail.map (fun u => sideSign u r right)).signVariations : ℤ) + _
  by_cases he : sideSign p r right = sideSign q r right
  · simpa only [edge, ite_eq_left he, Int.natCast_add] using hvℤ
  · simpa only [edge, ite_eq_right he, Int.natCast_add] using hvℤ

/-- Removing the first entry adds just its comparison with the second entry.
The reciprocal index in that comparison cancels with the tail index by the
negative-remainder recurrence. -/
private theorem sturmSeq_jump (p q : ℝ[X]) (r : ℝ) (hp : p ≠ 0) :
    oneSidedVariation (sturmSeq p q) false (r : EReal) -
      oneSidedVariation (sturmSeq p q) true (r : EReal) = localIndex q p r := by
  classical
  induction p, q using sturmSeq.induct with
  | case1 _ => contradiction
  | case2 p q hp' ih =>
    by_cases hq : q = 0
    · subst q
      simp [sturmSeq_zero_right, hp, Specs.JointGeometry.GEO02_IndexDefs.oneSidedVariation,
        localIndex_eq_edgeJump_or_zero hp]
    have hchain : sturmSeq p q = p :: q :: sturmSeq (-p % q) (-q % (-p % q)) := by
      rw [sturmSeq_cons hp, sturmSeq_cons hq]
    rw [hchain, variation_cons_cons hp hq, variation_cons_cons hp hq, ← sturmSeq_cons hq]
    have htail := ih hq
    have hedge := edgeJump_eq_indices hp hq r
    have hrem : localIndex (-p % q) q r = -localIndex p q r :=
      (localIndex_remainder (-p) q r hq).trans (localIndex_neg p hq r)
    rw [hrem] at htail
    unfold edgeJump at hedge
    omega

theorem local_jump : Specs.JointGeometry.GEO02_C06_01_Jump.LocalJump := by
  intro A B r hB
  unfold Specs.JointGeometry.GEO02_IndexDefs.signedRemainders
  rw [sturmSeq_jump B (A % B) r hB, localIndex_remainder A B r hB]

end
end JointGeometry.GEO02_C06_01_Jump
