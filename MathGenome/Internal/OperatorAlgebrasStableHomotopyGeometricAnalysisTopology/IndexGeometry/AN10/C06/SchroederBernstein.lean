import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C06.SchroederBernstein
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.ProjectionDefinition
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.C06
open IndexGeometry.AN10.Star Projections Filter Topology
open private under under' supports from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C06.ProjectionDefinition
open private pointwise from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.MonotoneNets
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)} {p b t : Operator H}

private theorem defectSum (hm : C05.Spec.isVonNeumann H M)
    (hb : subprojection H M b p) (ht : t ∈ M) (hi : star t * t = p)
    (bt : b * t = t) :
    ∃ r, isProjection H M r ∧ p * r = r ∧ r = t * r * star t + (p - b) := by
  have hp := hb.2.1
  have pt : p * t = t := by rw [← bt, ← mul_assoc, under hb]
  have dt : (p - b) * t = 0 := by rw [sub_mul, pt, bt, sub_self]
  let P : ℕ → Operator H := Nat.rec (p - b) (fun _ a => t * a * star t)
  have init : P 0 = p - b := rfl
  have step (n : ℕ) : P (n+1) = t * P n * star t := rfl
  have proj (n : ℕ) : isProjection H M (P n) ∧ p * P n = P n := by
    induction n with
    | zero =>
      rw [init]
      refine ⟨⟨M.sub_mem hp.1 hb.1.1, ?_, ?_⟩, ?_⟩
      · rw [star_sub, hp.2.1, hb.1.2.1]
      · rw [sub_mul, mul_sub, mul_sub, hp.2.2, under hb, under' hb, hb.1.2.2,
          sub_self, sub_zero]
      · rw [mul_sub, hp.2.2, under hb]
    | succ n ih =>
      rw [step]
      refine ⟨⟨M.mul_mem (M.mul_mem ht ih.1.1) (M.star_mem' ht), ?_, ?_⟩, ?_⟩
      · rw [star_mul, star_star, star_mul, ih.1.2.1, mul_assoc]
      · simp only [mul_assoc]
        rw [← mul_assoc (star t) t, hi, ← mul_assoc p, ih.2, ← mul_assoc (P n),
          ih.1.2.2]
      · rw [← mul_assoc, ← mul_assoc, pt]
  have orth (i j : ℕ) (h : i < j) : P i * P j = 0 := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => exact (lt_irrefl _ h).elim
      | succ j => rw [init, step, ← mul_assoc, ← mul_assoc, dt, zero_mul, zero_mul]
    | succ i ih =>
      cases j with
      | zero => exact (Nat.not_lt_zero _ h).elim
      | succ j =>
        rw [step i, step j]
        simp only [mul_assoc]
        rw [← mul_assoc (star t) t, hi, ← mul_assoc p, (proj j).2,
          ← mul_assoc (P i), ih j (Nat.lt_of_succ_lt_succ h), zero_mul, mul_zero]
  have pair : Pairwise (fun i j => P i * P j = 0) := by
    intro i j ne
    rcases ne.lt_or_gt with h|h
    · exact orth i j h
    · simpa only [star_mul, (proj i).1.2.1, (proj j).1.2.1, star_zero] using
        congrArg star (orth j i h)
  obtain ⟨r, hr, pr, lim⟩ := MonotoneNets.orthogonalSum H M hm ℕ P
    (fun n => (proj n).1.1) (fun n => ⟨(proj n).1.2.2, (proj n).1.2.1⟩) pair
  have sum (x : H) : HasSum (fun n => P n x) (r x) := by
    change Tendsto (fun s : Finset ℕ => ∑ n ∈ s, P n x) atTop (𝓝 (r x))
    simpa only [sum_apply] using pointwise.mp lim x
  have fix : r = t * r * star t + (p - b) := by
    ext x
    have tail : HasSum (fun n => P (n+1) x) (t (r (star t x))) := by
      simp only [step]
      exact t.hasSum (sum (star t x))
    have e := (hasSum_nat_add_iff (f := fun n => P n x) 1).mp tail
    rw [Finset.sum_range_one, init] at e
    exact (sum x).unique e
  refine ⟨r, ⟨hr, pr.isSelfAdjoint.star_eq, pr.isIdempotentElem.eq⟩, ?_, fix⟩
  conv => lhs; rhs; rw [fix]
  rw [mul_add, ← mul_assoc, ← mul_assoc, pt, mul_sub, hp.2.2, under hb, ← fix]

private theorem absorb (hm : C05.Spec.isVonNeumann H M)
    (hb : subprojection H M b p) (ht : t ∈ M) (hi : star t * t = p)
    (bt : b * t = t) : equivalent H M p b := by
  obtain ⟨r, hr, pr, fix⟩ := defectSum hm hb ht hi bt
  have hp := hb.2.1
  have rp : r * p = r := by
    simpa only [star_mul, hp.2.1, hr.2.1] using congrArg star pr
  let a := t * r
  let d := p - r
  have sd : star d = d := by unfold d; rw [star_sub, hp.2.1, hr.2.1]
  have dd : d * d = d := by
    unfold d
    rw [sub_mul, mul_sub, mul_sub, hp.2.2, pr, rp, hr.2.2, sub_self, sub_zero]
  have ar : a * r = a := by unfold a; rw [mul_assoc, hr.2.2]
  have aa : star a * a = r := by
    unfold a
    rw [star_mul, hr.2.1, mul_assoc, ← mul_assoc (star t), hi, pr, hr.2.2]
  have fin : a * star a + d = b := by
    have e : a * star a = t * r * star t := by
      change a * star (t * r) = _
      rw [star_mul, hr.2.1, ← mul_assoc, ar]
    rw [e]
    unfold d
    rw [← sub_eq_iff_eq_add.mpr fix]
    abel
  have ad : a * d = 0 := by
    unfold d
    rw [mul_sub, ar]
    unfold a
    rw [mul_assoc, rp, sub_self]
  have da : d * a = 0 := by
    have ba : b * a = a := by unfold a; rw [← mul_assoc, bt]
    rw [← fin, add_mul, mul_assoc, aa, ar] at ba
    exact add_left_cancel (ba.trans (add_zero a).symm)
  have ds : d * star a = 0 := by
    simpa only [star_mul, sd, star_zero] using congrArg star ad
  have sa : star a * d = 0 := by
    simpa only [star_mul, sd, star_zero] using congrArg star da
  refine ⟨hp, hb.1, a + d, M.add_mem (M.mul_mem ht hr.1) (M.sub_mem hp.1 hr.1), ?_, ?_⟩
  · rw [star_add, sd, add_mul, mul_add, mul_add, aa, sa, da, dd, add_zero, zero_add]
    unfold d; rw [add_comm, sub_add_cancel]
  · rw [star_add, sd, add_mul, mul_add, mul_add, ad, ds, dd, add_zero, zero_add, fin]

theorem schroederBernstein : Spec.schroederBernstein.{u} := by
  rintro H _ _ _ M hm p q ⟨c, hc, hp, _, v, hv, iv, fv⟩ ⟨b, hb, he⟩
  obtain ⟨hq, _, w, hw, iw, fw⟩ := he
  have cv : c * v = v := by rw [← fv, mul_assoc, iv, supports hp iv]
  have qv : q * v = v := by rw [← cv, ← mul_assoc, under hc]
  have bw : b * w = w := by rw [← fw, mul_assoc, iw, supports hq iw]
  have hpb : equivalent H M p b := absorb hm hb (M.mul_mem hw hv)
    (by rw [star_mul, mul_assoc, ← mul_assoc (star w), iw, qv, iv])
    (by rw [← mul_assoc, bw])
  have laws := projectionLaws H M
  exact laws.2.2.1 p b q hpb (laws.2.1 q b ⟨hq, hb.1, w, hw, iw, fw⟩)

end IndexGeometry.AN10.C06
