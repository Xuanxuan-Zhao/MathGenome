import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C02_RATIONAL_ALTERNATION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C02_RATIONAL_DEFINITION
namespace JointExpansions.AN13
open Polynomial

variable {a b : ℝ}

theorem longestIntervalAlternant (hab : a < b) (e : C(Set.Icc a b, ℝ)) (he : 0 < ‖e‖) :
    ∃ L, IsGreatest {k | HasIntervalAlternant e k} L := by
  let S := {k | HasIntervalAlternant e k}
  have hne : S.Nonempty := by
    obtain ⟨z, hz, _⟩ := P102.Approximation.uniformNorm_attained a b hab e
    refine ⟨1, he, by decide, fun _ => z, e z / ‖e‖, ?_, ?_, ?_⟩
    · intro i j hij
      omega
    · rcases (abs_eq he.le).mp hz with h | h
      · left
        rw [h, div_self he.ne']
      · right
        rw [h, neg_div, div_self he.ne']
    · intro i
      rw [show i.val = 0 by omega, pow_zero, mul_one, div_mul_cancel₀ _ he.ne']
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous e.continuous) ‖e‖ he
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  have hb : BddAbove S := by
    refine ⟨N, ?_⟩
    rintro k ⟨_, _, x, ε, hx, hε, hv⟩
    by_contra! hk
    have lower (i : ℕ) (hi : i < k) : a + i * δ ≤ (x ⟨i, hi⟩).val := by
      induction i with
      | zero => simpa using (x ⟨0, hi⟩).property.1
      | succ i ih =>
        let u : Fin k := ⟨i, by omega⟩
        let v : Fin k := ⟨i+1, hi⟩
        have huv : (x u).val < (x v).val := hx (show u < v by exact Nat.lt_succ_self i)
        have hop : e (x v) = -e (x u) := by
          rw [hv, hv, show v.val = u.val + 1 from rfl, pow_succ]
          ring
        have ha : |e (x u)| = ‖e‖ := by
          rw [hv, abs_mul, abs_mul, abs_pow, abs_of_pos he]
          rcases hε with rfl | rfl <;> simp
        have gap : δ ≤ dist (x v) (x u) := by
          by_contra! h
          have h' := hu h
          rw [Real.dist_eq, hop, show -e (x u) - e (x u) = -(2 * e (x u)) by ring,
            abs_neg, abs_mul, ha, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h'
          linarith
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr huv)] at gap
        have prev : a + i * δ ≤ (x u).val := ih u.isLt
        change a + (↑(i+1) : ℝ) * δ ≤ (x v).val
        push_cast
        linarith
    have top := (lower N hk).trans (x ⟨N, hk⟩).property.2
    linarith [(div_lt_iff₀ hd).mp hN]
  exact ⟨sSup S, Nat.sSup_mem hne hb, fun _ h => le_csSup hb h⟩

theorem walshThreshold (hab : a < b) {r : C(Set.Icc a b, ℝ)} {p q : ℝ[X]} {m n : ℕ}
    (hr : ReducedRatio m n r p q) (hp : p ≠ 0) :
    m + n - rationalDefect m n r + 2 =
      p.natDegree + q.natDegree + 2 + max (m - p.natDegree) (n - q.natDegree) := by
  rw [rationalDefectEq hab hr, ratioDefect, if_neg hp]
  have := hr.1
  have := hr.2.1
  omega

private theorem degrees {r : C(Set.Icc a b, ℝ)} {p q : ℝ[X]} (hab : a < b)
    (hr : ReducedRatio p.natDegree q.natDegree r p q) {m n : ℕ}
    (h : r ∈ rationalClass a b m n) : ReducedRatio m n r p q := by
  obtain ⟨u, v, hu⟩ := h
  obtain ⟨_, _, _, ep, eq, _⟩ := ratioUniqueness hab hr.2.2.1 hu.2.2.1 hr.2.2.2.1 hu.2.2.2.1
  exact ⟨(natDegree_eq_of_degree_eq ep).trans_le hu.1,
    (natDegree_eq_of_degree_eq eq).trans_le hu.2.1, hr.2.2⟩

theorem HasIntervalAlternant.truncate {e : C(Set.Icc a b, ℝ)} {k L : ℕ}
    (h : HasIntervalAlternant e L) (hk : 0 < k) (hl : k ≤ L) :
    HasIntervalAlternant e k := by
  obtain ⟨he, _, x, ε, hx, hs, hv⟩ := h
  exact ⟨he, hk, x ∘ Fin.castLE hl, ε, hx.comp (Fin.strictMono_castLE hl), hs,
    fun j => hv (Fin.castLE hl j)⟩

theorem walshSquare (hab : a < b) (f r : C(Set.Icc a b, ℝ)) {p q : ℝ[X]}
    (hr : ReducedRatio p.natDegree q.natDegree r p q) (hp : p ≠ 0) (he : 0 < ‖f - r‖)
    (hbest : ∃ m n, IsBest f (rationalClass a b m n) r) :
    ∃ s : ℕ, IsGreatest {k | HasIntervalAlternant (f - r) k}
      (p.natDegree + q.natDegree + 2 + s) ∧
      ∀ m n, IsBest f (rationalClass a b m n) r ↔
        (p.natDegree ≤ m ∧ m ≤ p.natDegree + s) ∧
        (q.natDegree ≤ n ∧ n ≤ q.natDegree + s) := by
  obtain ⟨L, hL⟩ := longestIntervalAlternant hab _ he
  have bound (m n : ℕ) (h : IsBest f (rationalClass a b m n) r) :
      p.natDegree + q.natDegree + 2 + max (m - p.natDegree) (n - q.natDegree) ≤ L := by
    rw [← walshThreshold hab (degrees hab hr h.1) hp]
    exact hL.2 ((rationalAlternation hab f r h.1 he).mp h)
  obtain ⟨i, j, hij⟩ := hbest
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le
    (show p.natDegree + q.natDegree + 2 ≤ L by have := bound i j hij; omega)
  refine ⟨s, hL, fun m n => ?_⟩
  constructor
  · intro h
    have hd := degrees hab hr h.1
    have hmn := bound m n h
    exact ⟨⟨hd.1, by omega⟩, hd.2.1, by omega⟩
  · rintro ⟨⟨hm, hm'⟩, hn, hn'⟩
    have red : ReducedRatio m n r p q := ⟨hm, hn, hr.2.2⟩
    apply (rationalAlternation hab f r ⟨p, q, red⟩ he).mpr
    rw [walshThreshold hab red hp]
    exact HasIntervalAlternant.truncate hL.1 (by omega) (by omega)

theorem walshExact (hab : a < b) (f : C(Set.Icc a b, ℝ)) {p q : ℝ[X]}
    (hr : ReducedRatio p.natDegree q.natDegree f p q) (_hp : p ≠ 0) (m n : ℕ) :
    Metric.infDist f (rationalClass a b m n) = 0 ↔
      p.natDegree ≤ m ∧ q.natDegree ≤ n := by
  constructor
  · intro h
    obtain ⟨r, hbest, _⟩ := rationalUniqueBest hab m n f
    have e : f = r := sub_eq_zero.mp (norm_eq_zero.mp (hbest.2.trans h))
    subst r
    have hd := degrees hab hr hbest.1
    exact ⟨hd.1, hd.2.1⟩
  · rintro ⟨hm, hn⟩
    exact Metric.infDist_zero_of_mem (show f ∈ rationalClass a b m n from
      ⟨p, q, hm, hn, hr.2.2⟩)

theorem walshZero (hab : a < b) (f : C(Set.Icc a b, ℝ)) (he : 0 < ‖f‖) (m n : ℕ) :
    IsBest f (rationalClass a b m n) 0 ↔ HasIntervalAlternant f (m + 2) := by
  obtain ⟨hr, hd⟩ := zeroRatio hab m n
  simpa only [sub_zero, hd, Nat.add_sub_cancel] using
    (rationalAlternation hab (m := m) (n := n) f 0 ⟨0, 1, hr⟩ (by simpa using he))

end JointExpansions.AN13
