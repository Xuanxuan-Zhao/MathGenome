import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Derivative
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FirstDifference

open scoped BigOperators
open Finset
open Specs.OrdinaryV89.FirstDifference
open Specs.OrdinaryV89.Derivative

namespace OrdinaryV89.Derivative

noncomputable section

open private norm_phase from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FirstDifference

private theorem norm_sum_le_length (z : ℤ → ℂ) {p q : ℤ} {M : ℝ}
    (hM : 1 ≤ M) (hlen : (q : ℝ) - p ≤ M) (hz : ∀ n, ‖z n‖ ≤ 1) :
    ‖∑ n ∈ Icc p q, z n‖ ≤ 2 * M := by
  by_cases hpq : p ≤ q
  · have hc : ((Icc p q).card : ℝ) = q + 1 - p := by
      exact_mod_cast Int.card_Icc_of_le p q (show p ≤ q + 1 by omega)
    calc
      _ ≤ ∑ n ∈ Icc p q, ‖z n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Icc p q, (1 : ℝ) := sum_le_sum fun n _ => hz n
      _ ≤ _ := by simp only [sum_const, nsmul_eq_mul, mul_one, hc]; linarith
  · simp [Icc_eq_empty hpq, show 0 ≤ 2 * M by linarith]

private theorem hasDerivWithinAt_increment {I : Set ℝ} {f d : ℝ → ℝ} {t : ℝ}
    (hd : ∀ x ∈ I, HasDerivWithinAt f (d x) I x) :
    let D := I ∩ (fun x : ℝ => x + t) ⁻¹' I
    ∀ x ∈ D, HasDerivWithinAt (fun y => f (y + t) - f y) (d (x + t) - d x) D x := by
  intro D x hx
  have hs : HasDerivAt (fun y : ℝ => y + t) 1 x := (hasDerivAt_id x).add_const t
  have hc := (hd (x + t) hx.2).scomp x hs.hasDerivWithinAt
    (show Set.MapsTo (fun y : ℝ => y + t) D I from fun y hy => hy.2)
  have hsub := hc.sub ((hd x hx.1).mono (fun y hy => hy.1))
  rw [one_smul, show (f ∘ fun y : ℝ => y + t) - f = (fun y => f (y + t) - f y) by rfl] at hsub
  exact hsub

/-- The derivative size and monotonicity on the overlap follow from the mean value
theorem and the sign of the derivative of the increment. -/
private theorem increment_properties {I : Set ℝ} (hI : Convex ℝ I)
    {f d : ℝ → ℝ} (hd : ∀ x ∈ I, HasDerivWithinAt f (d x) I x)
    (hm : MonotoneOn d I ∨ AntitoneOn d I) {t l C : ℝ} (ht : 0 < t)
    (hb : ∀ x ∈ I, l ≤ |d x| ∧ |d x| ≤ C * l) :
    let D := I ∩ (fun x : ℝ => x + t) ⁻¹' I
    let F := fun x : ℝ => f (x + t) - f x
    (MonotoneOn F D ∨ AntitoneOn F D) ∧
      ∀ x ∈ D, t * l ≤ |F x| ∧ |F x| ≤ C * (t * l) := by
  intro D F
  have hD : Convex ℝ D := hI.inter (by simpa [add_comm] using hI.translate_preimage_right t)
  have hF (x : ℝ) (hx : x ∈ D) :
      HasDerivWithinAt F (d (x + t) - d x) D x :=
    hasDerivWithinAt_increment hd x hx
  have hc : ContinuousOn F D := fun x hx => (hF x hx).continuousWithinAt
  refine ⟨?_, ?_⟩
  · rcases hm with hm | hm
    · left
      apply monotoneOn_of_hasDerivWithinAt_nonneg hD hc
        (fun x hx => (hF x (interior_subset hx)).mono interior_subset)
      intro x hx
      have hx' : x ∈ D := interior_subset hx
      exact sub_nonneg.mpr (hm hx'.1 hx'.2 (by linarith))
    · right
      apply antitoneOn_of_hasDerivWithinAt_nonpos hD hc
        (fun x hx => (hF x (interior_subset hx)).mono interior_subset)
      intro x hx
      have hx' : x ∈ D := interior_subset hx
      exact sub_nonpos.mpr (hm hx'.1 hx'.2 (by linarith))
  · intro x hx
    have hseg : Set.Icc x (x + t) ⊆ I := hI.ordConnected.out hx.1 hx.2
    have hcont : ContinuousOn f (Set.Icc x (x + t)) :=
      fun y hy => (hd y (hseg hy)).continuousWithinAt.mono hseg
    have hder (y : ℝ) (hy : y ∈ Set.Ioo x (x + t)) : HasDerivAt f (d y) y :=
      ((hd y (hseg (Set.Ioo_subset_Icc_self hy))).mono
        (Set.Ioo_subset_Icc_self.trans hseg)).hasDerivAt (Ioo_mem_nhds hy.1 hy.2)
    obtain ⟨y, hy, he⟩ := exists_hasDerivAt_eq_slope f d (show x < x + t by linarith) hcont hder
    rw [show x + t - x = t by ring] at he
    have he' : F x = d y * t := ((eq_div_iff ht.ne').mp he).symm
    rw [he', abs_mul, abs_of_pos ht]
    obtain ⟨hl, hu⟩ := hb y (hseg (Set.Ioo_subset_Icc_self hy))
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hl ht.le,
      mul_le_mul_of_nonneg_right hu ht.le]

private theorem correlation_eq (f : ℝ → ℝ) (p q h : ℤ) (hh : 0 ≤ h) :
    let z := fun n : ℤ => if n ∈ Icc p q then phase (f n) else 0
    (∑ n ∈ Icc p q, z (n + h) * star (z n)) =
      ∑ n ∈ Icc p (q - h), phase (f ((n : ℝ) + h) - f n) := by
  intro z
  have hs : Icc p (q - h) ⊆ Icc p q := by
    intro n hn
    simp only [mem_Icc] at hn ⊢
    omega
  rw [← sum_subset hs (f := fun n => z (n + h) * star (z n))]
  · apply sum_congr rfl
    intro n hn
    have hn' := mem_Icc.mp hn
    have ht : n + h ∈ Icc p q := mem_Icc.mpr ⟨by omega, by omega⟩
    simp only [z, ite_eq_left (hs hn), ite_eq_left ht, Int.cast_add]
    simp [phase, ← Complex.exp_conj, Complex.ofReal_sub, sub_mul, Complex.exp_sub,
      Complex.exp_neg, div_eq_mul_inv]
  · intro n hn hnot
    have hn' := mem_Icc.mp hn
    have hno : n + h ∉ Icc p q := by
      simp only [mem_Icc] at hnot ⊢
      omega
    simp only [z, ite_eq_right hno, zero_mul]

/-- A cutoff for differencing. The lower and upper derivative bounds for the
large shifts lie in the induction range with parameter `b`. -/
private theorem shift_cutoff {k : ℕ} (hk : 1 ≤ k) {b M l : ℝ} (hb : 0 < b)
    (hb' : 8 * b < 1) (hM : 1 ≤ M) (hbig : 2 ≤ M ^ b)
    (hl : M ^ (-((k : ℝ) + 1) + 8 * b) ≤ l) (hu : l ≤ M ^ (-(8 * b))) :
    ∃ H : ℕ, 0 < H ∧ (H : ℝ) ≤ M ∧ 1 / (H : ℝ) ≤ 2 * M ^ (-b) ∧
      ∀ h ∈ Ioo (0 : ℤ) (H : ℤ), (H : ℝ) * M ^ (-(2 * b)) ≤ (h : ℝ) →
        M ^ (-(k : ℝ) + b) ≤ (h : ℝ) * l ∧ (h : ℝ) * l ≤ M ^ (-b) := by
  have hm : 0 < M := by linarith
  have hl0 : 0 < l := (Real.rpow_pos_of_pos hm _).trans_le hl
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk
  let X := min (M ^ (1 - 4 * b)) (M ^ (-(4 * b)) / l)
  have hX : M ^ (4 * b) ≤ X := by
    apply le_min
    · exact Real.rpow_le_rpow_of_exponent_le hM (by linarith)
    · apply (le_div_iff₀ hl0).mpr
      calc
        _ ≤ M ^ (4 * b) * M ^ (-(8 * b)) := mul_le_mul_of_nonneg_left hu (by positivity)
        _ = _ := by rw [← Real.rpow_add hm]; congr 1; ring
  have hXbig : 2 ≤ X :=
    hbig.trans ((Real.rpow_le_rpow_of_exponent_le hM (show b ≤ 4 * b by linarith)).trans hX)
  let H := ⌊X⌋₊
  have hHX : (H : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hXH : X / 2 ≤ (H : ℝ) := by
    have := Nat.lt_floor_add_one X
    change X < (H : ℝ) + 1 at this
    linarith
  have hHp : (0 : ℝ) < H := by linarith
  refine ⟨H, by exact_mod_cast hHp, ?_, ?_, ?_⟩
  · calc
      _ ≤ X := hHX
      _ ≤ M ^ (1 - 4 * b) := min_le_left _ _
      _ ≤ M ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM (by linarith)
      _ = M := Real.rpow_one M
  · rw [Real.rpow_neg hm.le]
    have hx : M ^ b ≤ 2 * (H : ℝ) := by
      have := (Real.rpow_le_rpow_of_exponent_le hM (show b ≤ 4 * b by linarith)).trans hX
      linarith
    exact (div_le_div_iff₀ hHp (Real.rpow_pos_of_pos hm _)).mpr (by simpa [div_eq_mul_inv] using hx)
  · intro h hh hlarge
    have hhH : (h : ℝ) ≤ H := by exact_mod_cast (mem_Ioo.mp hh).2.le
    have hXl : M ^ (-(k : ℝ) + 4 * b) ≤ X * l := by
      unfold X
      rw [min_mul_of_nonneg _ _ hl0.le]
      apply le_min
      · calc
          _ = M ^ (1 - 4 * b) * M ^ (-((k : ℝ) + 1) + 8 * b) := by
            rw [← Real.rpow_add hm]; congr 1; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)
      · rw [div_mul_cancel₀ _ hl0.ne']
        exact Real.rpow_le_rpow_of_exponent_le hM (by linarith)
    constructor
    · have he : M ^ (-(k : ℝ) + 4 * b) * M ^ (-(2 * b)) =
          M ^ (-(k : ℝ) + b) * M ^ b := by
        rw [← Real.rpow_add hm, ← Real.rpow_add hm]; congr 1; ring
      have hlow := mul_le_mul_of_nonneg_right hXl
        (Real.rpow_nonneg hm.le (-(2 * b)))
      have hmid := mul_le_mul_of_nonneg_right hXH
        (show 0 ≤ l * M ^ (-(2 * b)) by positivity)
      have hstart := mul_le_mul_of_nonneg_right hbig
        (Real.rpow_nonneg hm.le (-(k : ℝ) + b))
      have hend := mul_le_mul_of_nonneg_right hlarge hl0.le
      linarith only [he, hlow, hmid, hstart, hend]
    · calc
        _ ≤ X * l := mul_le_mul_of_nonneg_right (hhH.trans hHX) hl0.le
        _ ≤ (M ^ (-(4 * b)) / l) * l :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hl0.le
        _ = M ^ (-(4 * b)) := div_mul_cancel₀ _ hl0.ne'
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hM (by linarith)


private theorem average_shift_bound {H : ℕ} (hH : 0 < H) {X Y : ℝ}
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (r : ℤ → ℝ)
    (hr : ∀ h ∈ Ioo (0 : ℤ) (H : ℤ), r h ≤ 2)
    (hr' : ∀ h ∈ Ioo (0 : ℤ) (H : ℤ), (H : ℝ) * X ≤ (h : ℝ) → r h ≤ Y) :
    (1 / (H : ℝ)) * ∑ h ∈ Ioo (0 : ℤ) (H : ℤ), r h ≤ 2 * X + Y := by
  classical
  let S := Ioo (0 : ℤ) (H : ℤ)
  let P := fun h : ℤ => (h : ℝ) < (H : ℝ) * X
  have hHp : (0 : ℝ) < H := by exact_mod_cast hH
  let N := ⌈(H : ℝ) * X⌉
  have hN : 0 ≤ N := Int.ceil_nonneg (by positivity)
  have hsmall : ((S.filter P).card : ℝ) ≤ (H : ℝ) * X := by
    by_cases hN' : 0 < N
    · have hsub : S.filter P ⊆ Ioo (0 : ℤ) N := by
        intro h hh
        obtain ⟨hhS, hhP⟩ := mem_filter.mp hh
        exact mem_Ioo.mpr ⟨(mem_Ioo.mp hhS).1, Int.lt_ceil.mpr hhP⟩
      have hn : ((Ioo (0 : ℤ) N).card : ℝ) = N - 1 := by
        have hc := Int.card_Ioo_of_lt 0 N hN'
        simp only [sub_zero] at hc
        exact_mod_cast hc
      calc
        _ ≤ ((Ioo (0 : ℤ) N).card : ℝ) := by exact_mod_cast card_le_card hsub
        _ = N - 1 := hn
        _ ≤ _ := by
          have h := Int.ceil_lt_add_one ((H : ℝ) * X)
          change (N : ℝ) < (H : ℝ) * X + 1 at h
          linarith
    · have hnil : S.filter P = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro h hh
        obtain ⟨hhS, hhP⟩ := mem_filter.mp hh
        exact hN' (((mem_Ioo.mp hhS).1).trans (Int.lt_ceil.mpr hhP))
      simpa [hnil] using mul_nonneg hHp.le hX
  have hcard : ((S.filter fun h => ¬ P h).card : ℝ) ≤ H := by
    have hs : (S.card : ℤ) = (H : ℤ) - 1 := by
      simpa [S] using Int.card_Ioo_of_lt 0 (H : ℤ) (by exact_mod_cast hH)
    have hs' : (S.card : ℝ) = (H : ℝ) - 1 := by exact_mod_cast hs
    calc
      _ ≤ (S.card : ℝ) := by exact_mod_cast card_filter_le S (fun h => ¬ P h)
      _ ≤ _ := by linarith
  have hsum : ∑ h ∈ S, r h ≤ (H : ℝ) * (2 * X + Y) := by
    rw [← sum_filter_add_sum_filter_not S P]
    calc
      _ ≤ (∑ _h ∈ S.filter P, (2 : ℝ)) + ∑ _h ∈ S.filter (fun h => ¬ P h), Y := by
        exact add_le_add (sum_le_sum fun h hh => hr h (mem_filter.mp hh).1)
          (sum_le_sum fun h hh => hr' h (mem_filter.mp hh).1 (le_of_not_gt (mem_filter.mp hh).2))
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_right hsmall (show (0 : ℝ) ≤ 2 by norm_num),
          mul_le_mul_of_nonneg_right hcard hY,
          show (H : ℝ) * (2 * X + Y) = H * X * 2 + H * Y by ring]
  change (1 / (H : ℝ)) * (∑ h ∈ S, r h) ≤ _
  rw [one_div, ← div_eq_inv_mul]
  exact (div_le_iff₀ hHp).mpr (by simpa [mul_comm] using hsum)


private def IntervalEstimate (k : ℕ) (a C M U : ℝ) : Prop :=
  ∀ (I : Set ℝ) (p q : ℤ) (g : ℕ → ℝ → ℝ) (l : ℝ),
    Convex ℝ I → (∀ x ∈ I, ∀ y ∈ I, y - x ≤ M) →
    (p : ℝ) ∈ I → (q : ℝ) ∈ I →
    (∀ j < k, ∀ x ∈ I, HasDerivWithinAt (g j) (g (j + 1) x) I x) →
    (MonotoneOn (g k) I ∨ AntitoneOn (g k) I) →
    M ^ (-(k : ℝ) + a) ≤ l → l ≤ M ^ (-a) →
    (∀ x ∈ I, l ≤ |g k x| ∧ |g k x| ≤ C * l) →
    ‖∑ n ∈ Icc p q, phase (g 0 n)‖ ≤ U

private theorem interval_step {k : ℕ} (hk : 1 ≤ k)
    {b C M K e : ℝ} (hb : 0 < b) (hb' : 8 * b < 1)
    (hM : 1 ≤ M) (hbig : 2 ≤ M ^ b) (hK : 0 < K)
    (ih : IntervalEstimate k b C M (K * M ^ (1 - e))) :
    IntervalEstimate (k + 1) (8 * b) C M ((24 + 6 * K) * M ^ (1 - min b e / 2)) := by
  classical
  intro I p q g l hI hlen hp hq hd hm hl hu hv
  have hMp : 0 < M := by linarith
  rw [Nat.cast_add, Nat.cast_one] at hl
  obtain ⟨H, hH, hHM, hHinv, hgood⟩ := shift_cutoff hk hb hb' hM hbig hl hu
  let z (n : ℤ) := if n ∈ Icc p q then phase (g 0 n) else 0
  have hz (n : ℤ) : ‖z n‖ ≤ 1 := by
    by_cases hn : n ∈ Icc p q
    · simpa only [z, ite_eq_left hn, norm_phase] using (le_refl (1 : ℝ))
    · simpa only [z, ite_eq_right hn, norm_zero] using (zero_le_one : (0 : ℝ) ≤ 1)
  have hzs (n : ℤ) (hn : n ∉ Icc p q) : z n = 0 := ite_eq_right hn
  let r (h : ℤ) := ‖∑ n ∈ Icc p q, z (n + h) * star (z n)‖ / M
  have hlen' : (q : ℝ) - p ≤ M := hlen p hp q hq
  have havg : (1 / (H : ℝ)) * ∑ h ∈ Ioo (0 : ℤ) (H : ℤ), r h ≤
      2 * M ^ (-(2 * b)) + K * M ^ (-e) := by
    apply average_shift_bound hH (by positivity) (by positivity)
    · intro h hh
      apply (div_le_iff₀ hMp).mpr
      apply norm_sum_le_length _ hM hlen'
      intro n
      rw [norm_mul, norm_star]
      exact (mul_le_mul_of_nonneg_right (hz _) (norm_nonneg _)).trans (by simpa using hz n)
    · intro h hh ht
      have hh0 := (mem_Ioo.mp hh).1
      have hhr : (0 : ℝ) < h := by exact_mod_cast hh0
      obtain ⟨hlo, hhi⟩ := hgood h hh ht
      have heq : K * M ^ (-e) * M = K * M ^ (1 - e) := by
        calc
          _ = K * (M ^ (-e) * M ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = _ := by rw [← Real.rpow_add hMp, add_comm, sub_eq_add_neg]
      rw [show r h = ‖∑ n ∈ Icc p (q - h),
          phase (g 0 ((n : ℝ) + h) - g 0 n)‖ / M by
        unfold r
        rw [correlation_eq (g 0) p q h hh0.le]]
      apply (div_le_iff₀ hMp).mpr
      rw [heq]
      by_cases hpq : p ≤ q - h
      · let D := I ∩ (fun x : ℝ => x + (h : ℝ)) ⁻¹' I
        let G (j : ℕ) (x : ℝ) := g j (x + h) - g j x
        have hD : Convex ℝ D := hI.inter
          (by simpa [add_comm] using hI.translate_preimage_right (h : ℝ))
        have hlenD (x : ℝ) (hx : x ∈ D) (y : ℝ) (hy : y ∈ D) := hlen x hx.1 y hy.1
        have hpqr : (p : ℝ) ≤ (q : ℝ) - h := by exact_mod_cast hpq
        have hq' : (q : ℝ) - h ∈ I :=
          hI.ordConnected.out hp hq ⟨hpqr, by linarith⟩
        have hpD : (p : ℝ) ∈ D :=
          ⟨hp, hI.ordConnected.out hp hq ⟨by linarith, by linarith⟩⟩
        have hqD : ((q - h : ℤ) : ℝ) ∈ D := by
          push_cast
          exact ⟨hq', by change (q : ℝ) - h + h ∈ I; simpa only [sub_add_cancel] using hq⟩
        have hdG (j : ℕ) (hj : j < k) (x : ℝ) (hx : x ∈ D) :
            HasDerivWithinAt (G j) (G (j + 1) x) D x := by
          exact hasDerivWithinAt_increment (hd j (by omega)) x hx
        obtain ⟨hmG, hbG⟩ := increment_properties hI (hd k (by omega)) hm hhr hv
        exact ih D p (q - h) G ((h : ℝ) * l) hD hlenD hpD hqD hdG hmG hlo hhi hbG
      · simp [Icc_eq_empty hpq, show 0 ≤ K * M ^ (1 - e) by positivity]
  have hsq := OrdinaryV89.FirstDifference.translateCauchy z p q M H hH hHM hlen' hz hzs
  rw [show (∑ n ∈ Icc p q, z n) = ∑ n ∈ Icc p q, phase (g 0 n) from
    sum_congr rfl fun n hn => ite_eq_left hn] at hsq
  let d := min b e
  have hpow := Real.rpow_le_rpow_of_exponent_le hM (show -b ≤ -d by
    exact neg_le_neg (min_le_left _ _))
  have hpow' := Real.rpow_le_rpow_of_exponent_le hM (show -e ≤ -d by
    exact neg_le_neg (min_le_right _ _))
  have hpow'' := Real.rpow_le_rpow_of_exponent_le hM (show -(2 * b) ≤ -d by
    linarith [min_le_left b e])
  let S := ‖∑ n ∈ Icc p q, phase (g 0 n)‖
  have hsquare : S ^ 2 / M ^ 2 ≤ (24 + 6 * K) * M ^ (-d) := by
    change S ^ 2 / M ^ 2 ≤ 6 * (1 / (H : ℝ) + (1 / (H : ℝ)) *
      ∑ h ∈ Ioo (0 : ℤ) (H : ℤ), r h) at hsq
    linarith only [hsq, havg, hHinv, hpow, hpow'', mul_le_mul_of_nonneg_left hpow' hK.le]
  have hpowers : (M ^ (1 - d / 2)) ^ 2 = M ^ (-d) * M ^ (2 : ℕ) := by
    rw [sq, ← Real.rpow_add hMp, ← Real.rpow_natCast, ← Real.rpow_add hMp]
    congr 1
    norm_num
    ring
  change S ≤ (24 + 6 * K) * M ^ (1 - d / 2)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, hpowers]
  have hmul := (div_le_iff₀ (show 0 < M ^ (2 : ℕ) by positivity)).mp hsquare
  exact hmul.trans (by
    rw [← mul_assoc]
    gcongr
    nlinarith [show 24 ≤ 24 + 6 * K by linarith])


private theorem power_threshold {M A a : ℝ} (hA : 0 ≤ A) (ha : 0 < a)
    (h : A ^ a⁻¹ ≤ M) : A ≤ M ^ a := by
  simpa only [Real.rpow_inv_rpow hA ha.ne'] using
    Real.rpow_le_rpow (Real.rpow_nonneg hA _) h ha.le

open private interval_sum_bound from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FirstDifference

private theorem eventual_interval_estimate (k : ℕ) (hk : 1 ≤ k) :
    ∀ a : ℝ, 0 < a → a < 1 / 4 →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        ∀ C : ℝ, 1 ≤ C → ∃ K T : ℝ, 0 < K ∧ 1 ≤ T ∧
          ∀ M ≥ T, IntervalEstimate k a C M (K * M ^ (1 - δ)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    intro a ha ha'
    by_cases hk0 : k = 0
    · subst k
      refine ⟨a, ha, by linarith, ?_⟩
      intro C hC
      let T := max 1 ((C + 1) ^ a⁻¹)
      refine ⟨5 + 8 * |C|, T, by positivity, le_max_left _ _, ?_⟩
      intro M hMT I p q g l hI _ hp hq hd hm hl hu hb
      have hM : 0 < M := zero_lt_one.trans_le ((le_max_left _ _).trans hMT)
      have hlp : 0 < l := (Real.rpow_pos_of_pos hM _).trans_le hl
      have hbig : C + 1 ≤ M ^ a :=
        power_threshold (by linarith) ha ((le_max_right _ _).trans hMT)
      have hsmall : C * l < 1 := by
        calc
          _ ≤ C * M ^ (-a) := mul_le_mul_of_nonneg_left hu (by linarith)
          _ = C / M ^ a := by rw [Real.rpow_neg hM.le, div_eq_mul_inv]
          _ < 1 := (div_lt_one (Real.rpow_pos_of_pos hM a)).mpr (by linarith)
      by_cases hpq : p ≤ q
      · calc
          _ ≤ (5 + 8 * |C|) / l :=
            interval_sum_bound I (g 0) (g 1) l C p q hI (hd 0 (by omega)) hm hlp hsmall hb hp hq hpq
          _ ≤ (5 + 8 * |C|) / M ^ (-(1 : ℝ) + a) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by simpa using hl)
          _ = _ := by
            rw [show -(1 : ℝ) + a = -(1 - a) by ring, Real.rpow_neg hM.le]
            simp [div_eq_mul_inv]
      · simp [Icc_eq_empty hpq, show 0 ≤ (5 + 8 * |C|) * M ^ (1 - a) by positivity]
    · have hk1 : 1 ≤ k := by omega
      let b := a / 8
      have hb : 0 < b := by dsimp [b]; positivity
      have hb' : b < 1 / 4 := by dsimp [b]; linarith
      obtain ⟨e, he, he', hie⟩ := ih hk1 b hb hb'
      refine ⟨min b e / 2, by positivity, ?_, ?_⟩
      · linarith [min_le_right b e]
      intro C hC
      obtain ⟨K, T, hK, hT, hih⟩ := hie C hC
      refine ⟨24 + 6 * K, max T (2 ^ b⁻¹), by positivity, hT.trans (le_max_left _ _), ?_⟩
      intro M hM
      have hb8 : 8 * b = a := by dsimp [b]; ring
      rw [← hb8]
      exact interval_step hk1 hb (by rw [hb8]; linarith)
        (hT.trans ((le_max_left _ _).trans hM))
        (power_threshold (by norm_num) hb ((le_max_right _ _).trans hM)) hK
        (hih M ((le_max_left _ _).trans hM))

theorem derivativeEstimate : DerivativeEstimate := by
  classical
  intro k hk a ha ha'
  obtain ⟨δ, hδ, hδ', hd⟩ := eventual_interval_estimate k hk a ha ha'
  refine ⟨δ, hδ, ?_⟩
  intro C hC
  obtain ⟨K, T, hK, hT, hlarge⟩ := hd C hC
  refine ⟨max K (2 * T), hK.trans_le (le_max_left _ _), ?_⟩
  intro M l I J g hM hI hlen hJ hJI hgd hm hl hu hb
  have hM1 : 1 ≤ M := by
    by_contra! h
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact (not_lt_of_ge (hl.trans hu))
      (Real.rpow_lt_rpow_of_exponent_gt hM h (by linarith))
  have hfinite : {n : ℤ | (n : ℝ) ∈ J}.Finite := by
    by_cases hj : J.Nonempty
    · obtain ⟨x, hx⟩ := hj
      apply OrdinaryV89.FirstDifference.finite_integer_trace
      · exact ⟨x - M, fun y hy => by linarith [hlen y (hJI hy) x (hJI hx)]⟩
      · exact ⟨x + M, fun y hy => by linarith [hlen x (hJI hx) y (hJI hy)]⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hj]
      simp
  let S := hfinite.toFinset
  have hs (n : ℤ) : n ∈ S ↔ (n : ℝ) ∈ J := Set.Finite.mem_toFinset hfinite
  have hf : (∑ᶠ n : ℤ, if (n : ℝ) ∈ J then phase (g 0 n) else 0) =
      ∑ n ∈ S, phase (g 0 n) := by
    rw [finsum_eq_sum_of_support_subset (s := S)]
    · exact sum_congr rfl fun n hn => ite_eq_left ((hs n).mp hn)
    · intro n hn
      by_contra hnot
      have hnJ := mt (hs n).mpr hnot
      simp only [Function.mem_support, ite_eq_right hnJ, ne_self_iff_false] at hn
  rw [hf]
  by_cases hS : S.Nonempty
  · let p := S.min' hS
    let q := S.max' hS
    have hp := (hs p).mp (S.min'_mem hS)
    have hq := (hs q).mp (S.max'_mem hS)
    have hS' : S = Icc p q := by
      ext n
      rw [mem_Icc]
      constructor
      · intro hn
        exact ⟨S.min'_le _ hn, S.le_max' _ hn⟩
      · intro hn
        exact (hs n).mpr (hJ.ordConnected.out hp hq
          ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩)
    rw [hS']
    by_cases hMT : T ≤ M
    · exact (hlarge M hMT I p q g l hI hlen (hJI hp) (hJI hq) hgd hm hl hu hb).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · calc
        _ ≤ 2 * M := norm_sum_le_length _ hM1 (hlen p (hJI hp) q (hJI hq))
          (fun n => (norm_phase (g 0 n)).le)
        _ ≤ 2 * T := by linarith
        _ ≤ max K (2 * T) * M ^ (1 - δ) := by
          calc
            _ ≤ max K (2 * T) := le_max_right _ _
            _ ≤ _ := le_mul_of_one_le_right (hK.trans_le (le_max_left _ _)).le
              (Real.one_le_rpow hM1 (by linarith))
  · simp [not_nonempty_iff_eq_empty.mp hS,
      show 0 ≤ max K (2 * T) * M ^ (1 - δ) by positivity]

end

end OrdinaryV89.Derivative
