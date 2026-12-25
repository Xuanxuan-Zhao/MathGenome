import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_06_Stop
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JointGeometry.RationalReconstruction

def stopRows : StopRowsType := stopRowsSpec

private theorem runEuclid_succ (A : ℤ) (n : ℕ) (p : AdjacentRows) :
    runEuclid A (n + 1) p =
      let w := runEuclid A n p
      if A < w.2.1 then euclidStep w else w := by
  induction n generalizing p with
  | zero =>
    simp only [runEuclid]
    rfl
  | succ n ih =>
    by_cases h : A < p.2.1
    · simpa only [runEuclid, ite_eq_left h] using ih (euclidStep p)
    · simp only [runEuclid, ite_eq_right h]

private theorem rowsAt_succ (M A u : ℤ) (n : ℕ) :
    rowsAt M A u (n + 1) =
      let w := rowsAt M A u n
      if A < w.2.1 then euclidStep w else w :=
  runEuclid_succ A n _

private theorem spans_initial (M u : ℤ) : SpansLattice M u ((M, 0), (u, 1)) := by
  intro x y
  rw [Int.modEq_comm, Int.modEq_iff_dvd]
  simp only [mul_zero, mul_one, zero_add]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, y, ⟨by linear_combination hk, rfl⟩⟩
  · rintro ⟨d, c, hx, rfl⟩
    exact ⟨d, by linear_combination hx⟩

private theorem spans_step {M u : ℤ} {p : AdjacentRows} (h : SpansLattice M u p) :
    SpansLattice M u (euclidStep p) := by
  intro x y
  rw [h x y]
  simp only [euclidStep]
  have hr := Int.emod_add_ediv_mul p.1.1 p.2.1
  constructor
  · rintro ⟨d, c, hx, hy⟩
    refine ⟨c + d * (p.1.1 / p.2.1), d, ?_, ?_⟩
    · rw [hx]
      linear_combination -d * hr
    · rw [hy]
      ring
  · rintro ⟨d, c, hx, hy⟩
    refine ⟨c, d - c * (p.1.1 / p.2.1), ?_, ?_⟩
    · rw [hx]
      linear_combination c * hr
    · rw [hy]
      ring

private theorem determinant_step (p : AdjacentRows) :
    determinant (euclidStep p) = -determinant p := by
  simp only [determinant, euclidStep]
  linear_combination -p.2.2 * Int.emod_add_ediv_mul p.1.1 p.2.1

private theorem sign_step {s t q : ℤ} (ht : t ≠ 0) (hq : 0 < q)
    (hs : s = 0 ∨ s * t < 0) : t * (s - q * t) < 0 := by
  have hst : s * t ≤ 0 := by
    rcases hs with rfl | h
    · simp
    · exact h.le
  have hsq : 0 < t * t := mul_self_pos.mpr ht
  nlinarith only [hst, mul_pos hq hsq]

theorem adjacentRows : AdjacentRowsSpec := by
  intro M A u hA hM hu huM n
  dsimp only
  induction n with
  | zero =>
    change 0 ≤ u ∧ u < M ∧ A < M ∧ SpansLattice M u ((M, 0), (u, 1)) ∧ _
    exact ⟨hu, huM, hM, spans_initial M u, by simp [determinant, rowsAt, runEuclid],
      by simp [rowsAt, runEuclid],
      by simp [rowsAt, runEuclid], Or.inl rfl⟩
  | succ n ih =>
    rw [rowsAt_succ]
    obtain ⟨hr, hlt, hprev, hspan, hdet, ht, hzero, hsign⟩ := ih
    by_cases h : A < (rowsAt M A u n).2.1
    · simp only [ite_eq_left h]
      have hrpos : 0 < (rowsAt M A u n).2.1 := lt_trans hA h
      have hq : 0 < (rowsAt M A u n).1.1 / (rowsAt M A u n).2.1 := by
        have hq' := (Int.le_ediv_iff_mul_le hrpos).2 (show
          1 * (rowsAt M A u n).2.1 ≤ (rowsAt M A u n).1.1 by simpa using hlt.le)
        omega
      have hsign' := sign_step ht hq hsign
      have huA : ¬ u ≤ A := by
        intro huA
        have halt : ∀ k, rowsAt M A u k = ((M, 0), (u, 1)) := by
          intro k
          cases k with
          | zero => rfl
          | succ k => simp [rowsAt, runEuclid, not_lt_of_ge huA]
        rw [halt] at h
        exact (not_lt_of_ge huA) h
      refine ⟨Int.emod_nonneg _ (ne_of_gt hrpos), Int.emod_lt_of_pos _ hrpos,
        h, spans_step hspan, ?_, ?_, ?_, Or.inr hsign'⟩
      · rw [determinant_step]
        rcases hdet with he | he <;> simp [he]
      · intro he
        change _ - _ * _ = 0 at he
        rw [he, mul_zero] at hsign'
        exact (lt_irrefl 0 hsign')
      · simp [euclidStep, ht, huA]
    · simp only [ite_eq_right h]
      refine ⟨hr, hlt, hprev, hspan, hdet, ht, ?_, hsign⟩
      rw [hzero]
      simp only [Nat.succ_ne_zero, false_or, or_iff_right_iff_imp]
      intro hn
      subst n
      exact le_of_not_gt h

private theorem active_remainder_bound {M A u : ℤ} (hA : 0 < A) (n : ℕ) :
    A < (rowsAt M A u n).2.1 → (rowsAt M A u n).2.1 + (n : ℤ) ≤ u := by
  induction n with
  | zero => simp [rowsAt, runEuclid]
  | succ n ih =>
    intro h
    rw [rowsAt_succ] at h ⊢
    by_cases hstep : A < (rowsAt M A u n).2.1
    · rw [ite_eq_left hstep]
      have hi := ih hstep
      have hd : (euclidStep (rowsAt M A u n)).2.1 < (rowsAt M A u n).2.1 :=
        Int.emod_lt_of_pos _ (lt_trans hA hstep)
      omega
    · rw [ite_eq_right hstep] at h
      exact (hstep h).elim

private theorem stable_after_stop {M A u : ℤ} (n k : ℕ)
    (h : (rowsAt M A u n).2.1 ≤ A) : rowsAt M A u (n + k) = rowsAt M A u n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.add_succ, rowsAt_succ, ih, ite_eq_right (not_lt_of_ge h)]

private theorem denominator_bound {R r S t a b d c A : ℤ} (hr : 0 ≤ r) (hR : A < R)
    (hA : 0 < A) (ht : t ≠ 0) (hS : S = 0 ∨ S * t < 0)
    (ha : |a| ≤ A) (hb : 0 < b) (hx : a = d * R + c * r)
    (hy : b = d * S + c * t) : |t| ≤ b := by
  have hRpos : 0 ≤ R := by omega
  have hupper : a < R := lt_of_le_of_lt (abs_le.mp ha).2 hR
  have hlower : -R < a := by have := (abs_le.mp ha).1; omega
  -- The numerator strip forces opposing coefficient signs when the
  -- coefficient of the previous row is nonzero.
  have hd_pos_excludes : 0 < d → c < 0 := by
    intro hd
    by_contra! hc
    have hd' : R ≤ d * R := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ d by omega) hRpos
    have hc' := mul_nonneg hc hr
    omega
  have hd_neg_excludes : d < 0 → 0 < c := by
    intro hd
    by_contra! hc
    have hd' : d * R ≤ -R := by
      simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right (show d ≤ -1 by omega) hRpos
    have hc' := mul_nonpos_of_nonpos_of_nonneg hc hr
    omega
  rcases lt_or_gt_of_ne ht with htn | htp
  · have hSp : 0 ≤ S := by
      rcases hS with rfl | h
      · simp
      · exact nonneg_of_mul_nonpos_left h.le htn
    have hcn : c < 0 := by
      by_contra! hc
      have hd : d ≤ 0 := le_of_not_gt (fun hd => (not_lt_of_ge hc) (hd_pos_excludes hd))
      have hdS := mul_nonpos_of_nonpos_of_nonneg hd hSp
      have hct := mul_nonpos_of_nonneg_of_nonpos hc htn.le
      omega
    have hd : 0 ≤ d := le_of_not_gt (fun hd => (not_lt_of_ge hcn.le) (hd_neg_excludes hd))
    have hdS := mul_nonneg hd hSp
    have hct : -t ≤ c * t := by
      simpa only [neg_one_mul] using mul_le_mul_of_nonpos_right (show c ≤ -1 by omega) htn.le
    rw [abs_of_neg htn]
    omega
  · have hSn : S ≤ 0 := by
      rcases hS with rfl | h
      · simp
      · exact nonpos_of_mul_nonpos_left h.le htp
    have hcp : 0 < c := by
      by_contra! hc
      have hd : 0 ≤ d := le_of_not_gt (fun hd => (not_lt_of_ge hc) (hd_neg_excludes hd))
      have hdS := mul_nonpos_of_nonneg_of_nonpos hd hSn
      have hct := mul_nonpos_of_nonpos_of_nonneg hc htp.le
      omega
    have hd : d ≤ 0 := le_of_not_gt (fun hd => (not_lt_of_ge hcp.le) (hd_pos_excludes hd))
    have hdS := mul_nonneg_of_nonpos_of_nonpos hd hSn
    have hct : t ≤ c * t := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ c by omega) htp.le
    rw [abs_of_pos htp]
    omega

theorem firstStop : FirstStopSpec := by
  intro M A u hA hM hu huM
  have hfuel : (rowsAt M A u u.toNat).2.1 ≤ A := by
    by_contra! h
    have hbound := active_remainder_bound hA u.toNat h
    rw [Int.toNat_of_nonneg hu] at hbound
    omega
  let P (n : ℕ) := (rowsAt M A u n).2.1 ≤ A
  have hex : ∃ n, P n := ⟨u.toNat, hfuel⟩
  let n := Nat.find hex
  have hn : n ≤ u.toNat := Nat.find_min' hex hfuel
  have hnstop : P n := Nat.find_spec hex
  have hfirst (i : ℕ) (hi : i < n) : A < (rowsAt M A u i).2.1 :=
    lt_of_not_ge (Nat.find_min hex hi)
  obtain ⟨hr, _, hprev, hspan, _, ht, _, hsign⟩ := adjacentRows M A u hA hM hu huM n
  refine ⟨n, hn, hfirst, ?_, hr, hnstop, hprev, ht, ?_⟩
  · change rowsAt M A u u.toNat = rowsAt M A u n
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
    rw [hk, stable_after_stop n k hnstop]
  · intro a b hab ha hb
    obtain ⟨d, c, hx, hy⟩ := (hspan a b).1 hab
    exact denominator_bound hr hprev hA ht hsign ha hb hx hy

end JointGeometry.RationalReconstruction
