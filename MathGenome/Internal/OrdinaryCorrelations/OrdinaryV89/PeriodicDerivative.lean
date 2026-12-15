import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PeriodicDerivative
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.Derivative
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.Ring.Periodic

open scoped BigOperators
open Finset
open Specs.OrdinaryV89.FirstDifference
open Specs.OrdinaryV89.PeriodicDerivative

namespace OrdinaryV89.PeriodicDerivative

noncomputable section

open private norm_phase from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.FirstDifference

private def logDerivatives (v r b : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => v * (Real.log r + Real.log (x + b / r))
  | j + 1 => fun x =>
    (v * (-1 : ℝ) ^ j * j.factorial) * (x + b / r) ^ (-(j + 1 : ℝ))

private theorem logDerivatives_hasDerivAt (v r b : ℝ) (j : ℕ) (x : ℝ)
    (hx : 0 < x + b / r) :
    HasDerivAt (logDerivatives v r b j) (logDerivatives v r b (j + 1) x) x := by
  have h := (hasDerivAt_id x).add_const (b / r)
  cases j with
  | zero =>
    have hlog := (Real.hasDerivAt_log hx.ne').comp x h
    simpa [logDerivatives, Function.comp_def, Real.rpow_neg_one] using
      (hlog.const_add (Real.log r)).const_mul v
  | succ j =>
    have hp := (Real.hasDerivAt_rpow_const (p := -(j + 1 : ℝ))
      (Or.inl hx.ne')).comp x h
    have hd := hp.const_mul (v * (-1 : ℝ) ^ j * j.factorial)
    have he : -(j + 1 : ℝ) - 1 = -((j + 1 : ℕ) + 1 : ℝ) := by push_cast; ring
    simp only [Function.comp_def, id_eq, mul_one, he, Nat.cast_succ] at hd
    simp only [logDerivatives, Nat.cast_succ, Nat.factorial_succ, pow_succ, Nat.cast_mul]
    convert hd using 1; ring

private theorem logDerivatives_top {v r b M : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hM : 0 < M) {I : Set ℝ}
    (hI : ∀ x ∈ I, M / 8 ≤ x + b / r ∧ x + b / r ≤ M) :
    (MonotoneOn (logDerivatives v r b k) I ∨ AntitoneOn (logDerivatives v r b k) I) ∧
      ∀ x ∈ I, |v| * M ^ (-(k : ℝ)) ≤ |logDerivatives v r b k x| ∧
        |logDerivatives v r b k x| ≤
          (((k - 1).factorial : ℝ) * 8 ^ (k : ℝ)) * (|v| * M ^ (-(k : ℝ))) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let c : ℝ := v * (-1 : ℝ) ^ j * j.factorial
  have hpos x (hx : x ∈ I) : 0 < x + b / r := by linarith [(hI x hx).1]
  have hanti : AntitoneOn (fun x : ℝ => (x + b / r) ^ (-(j + 1 : ℝ))) I :=
    fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos (hpos x hx)
      (by linarith) (neg_nonpos.mpr (by positivity))
  constructor
  · rcases le_total 0 c with hc | hc
    · exact Or.inr fun x hx y hy hxy => mul_le_mul_of_nonneg_left (hanti hx hy hxy) hc
    · exact Or.inl fun x hx y hy hxy => mul_le_mul_of_nonpos_left (hanti hx hy hxy) hc
  · intro x hx
    have habs : |c| = |v| * j.factorial := by
      simp [c, abs_mul, abs_pow]
    have hfact : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
    have hex : -(j + 1 : ℝ) ≤ 0 := neg_nonpos.mpr (by positivity)
    have hhi := Real.rpow_le_rpow_of_nonpos (show 0 < M / 8 by positivity) (hI x hx).1 hex
    have hlo := Real.rpow_le_rpow_of_nonpos (hpos x hx) (hI x hx).2 hex
    simp only [logDerivatives, Nat.cast_succ, Nat.succ_sub_one]
    change _ ≤ |c * (x + b / r) ^ (-(j + 1 : ℝ))| ∧
      |c * (x + b / r) ^ (-(j + 1 : ℝ))| ≤ _
    rw [abs_mul, habs, abs_of_pos (Real.rpow_pos_of_pos (hpos x hx) _)]
    constructor
    · calc
        _ ≤ |v| * (x + b / r) ^ (-(j + 1 : ℝ)) := by gcongr
        _ ≤ _ := by
          have hh := mul_le_mul_of_nonneg_left hfact (abs_nonneg v)
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg (hpos x hx).le _)
    · calc
        _ ≤ |v| * j.factorial * (M / 8) ^ (-(j + 1 : ℝ)) := by gcongr
        _ = _ := by
          rw [Real.div_rpow hM.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8)]
          simp only [div_inv_eq_mul]
          ring

open Classical in
private theorem sum_on_integer_trace (J : Set ℝ) (f : ℤ → ℂ)
    (s : Finset ℤ) (hs : ∀ n : ℤ, n ∈ s ↔ (n : ℝ) ∈ J) :
    (∑ᶠ n : ℤ, if (n : ℝ) ∈ J then f n else 0) = ∑ n ∈ s, f n := by
  classical
  rw [finsum_eq_sum_of_support_subset (s := s)]
  · exact sum_congr rfl fun n hn => ite_eq_left ((hs n).mp hn)
  · intro n hn
    by_contra hns
    simp [Function.mem_support, mt (hs n).mpr hns] at hn

private theorem integer_trace_interval {J : Set ℝ} (hJ : Convex ℝ J)
    {s : Finset ℤ} (hs : ∀ n : ℤ, n ∈ s ↔ (n : ℝ) ∈ J) (hne : s.Nonempty) :
    ∃ p q : ℤ, p ≤ q ∧ (p : ℝ) ∈ J ∧ (q : ℝ) ∈ J ∧ s = Icc p q := by
  let p := s.min' hne
  let q := s.max' hne
  have hp := (hs p).mp (s.min'_mem hne)
  have hq := (hs q).mp (s.max'_mem hne)
  refine ⟨p, q, s.min'_le _ (s.max'_mem hne), hp, hq, ?_⟩
  ext n
  rw [mem_Icc]
  exact ⟨fun hn => ⟨s.min'_le _ hn, s.le_max' _ hn⟩, fun hn =>
    (hs n).mpr (hJ.ordConnected.out hp hq ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩)⟩

private def affineInterval (r b : ℝ) (J : Set ℝ) : Set ℝ :=
  (fun x => r * x + b) ⁻¹' J

private theorem convex_affineInterval {J : Set ℝ} (hJ : Convex ℝ J) (r b : ℝ) :
    Convex ℝ (affineInterval r b J) := by
  intro x hx y hy a c ha hc hac
  change r * x + b ∈ J at hx
  change r * y + b ∈ J at hy
  change r * (a • x + c • y) + b ∈ J
  have he : r * (a • x + c • y) + b = a • (r * x + b) + c • (r * y + b) := by
    simp only [smul_eq_mul]
    nlinarith [congrArg (fun u : ℝ => u * b) hac]
  rw [he]
  exact hJ hx hy ha hc hac

private theorem scale_bounds {Y r M : ℝ} (hY : 4 ≤ Y) (hr : 1 ≤ r)
    (hrY : r ≤ Real.sqrt Y) (hM : M = 4 * Y / r) :
    Real.sqrt Y ≤ M ∧ M ≤ Y ^ 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ Y by linarith)
  have hmul : r * Real.sqrt Y ≤ Y := by
    nlinarith [mul_le_mul_of_nonneg_right hrY (Real.sqrt_nonneg Y)]
  rw [hM]
  constructor
  · apply (le_div_iff₀ (by linarith : 0 < r)).mpr
    nlinarith
  · apply (div_le_iff₀ (by linarith : 0 < r)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hY) (show 0 ≤ Y by linarith),
      mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg Y)]

open Classical in
private theorem bound_one_residue {k : ℕ} {a B α δ K Y v r b : ℝ}
    (hk : 1 ≤ k) (hka : 2 * B + a ≤ k) (ha : 0 < a) (haα : 2 * a ≤ α)
    (hB : 1 ≤ B) (hY : 4 ≤ Y) (hr : 1 ≤ r) (hrY : r ≤ Real.sqrt Y)
    (hvlo : Y ^ α ≤ |v|) (hvhi : |v| ≤ Y ^ B)
    (hd : ∀ (M l : ℝ) (I J : Set ℝ) (g : ℕ → ℝ → ℝ),
        0 < M → Convex ℝ I → (∀ x ∈ I, ∀ y ∈ I, y - x ≤ M) →
        Convex ℝ J → J ⊆ I →
        (∀ j < k, ∀ x ∈ I, HasDerivWithinAt (g j) (g (j + 1) x) I x) →
        (MonotoneOn (g k) I ∨ AntitoneOn (g k) I) →
        M ^ (-(k : ℝ) + a) ≤ l → l ≤ M ^ (-a) →
        (∀ x ∈ I, l ≤ |g k x| ∧
          |g k x| ≤ (((k - 1).factorial : ℝ) * 8 ^ (k : ℝ)) * l) →
        ‖∑ᶠ n : ℤ, if (n : ℝ) ∈ J then phase (g 0 n) else 0‖ ≤ K * M ^ (1 - δ))
    {J : Set ℝ} (hJ : Convex ℝ J) (hJI : J ⊆ Set.Icc (Y / 2) (3 * Y)) :
    ‖∑ᶠ n : ℤ, if (n : ℝ) ∈ affineInterval r b J then
      phase (v * Real.log (r * n + b)) else 0‖ ≤ K * (4 * Y / r) ^ (1 - δ) := by
  let M := 4 * Y / r
  let I := affineInterval r b (Set.Icc (Y / 2) (3 * Y))
  have hr0 : 0 < r := by linarith
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨hsM, hMY⟩ := scale_bounds hY hr hrY (rfl : M = 4 * Y / r)
  have hM1 : 1 ≤ M := by linarith [hrY.trans hsM]
  have hY0 : 0 ≤ Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hYM : Y ≤ M ^ 2 := by
    nlinarith [Real.sq_sqrt hY0, mul_nonneg (sub_nonneg.mpr hsM)
      (add_nonneg (Real.sqrt_nonneg Y) hM.le)]
  have hlow : M ^ a ≤ |v| := calc
    _ ≤ (Y ^ (2 : ℕ)) ^ a := Real.rpow_le_rpow hM.le hMY ha.le
    _ = Y ^ (2 * a) := by rw [Real.rpow_mul hY0, Real.rpow_two]
    _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le hY1 haα).trans hvlo
  have hupp : |v| ≤ M ^ ((k : ℝ) - a) := calc
    _ ≤ Y ^ B := hvhi
    _ ≤ (M ^ (2 : ℕ)) ^ B := Real.rpow_le_rpow hY0 hYM (by linarith)
    _ = M ^ (2 * B) := by rw [Real.rpow_mul hM.le, Real.rpow_two]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have hsize (x : ℝ) (hx : x ∈ I) : M / 8 ≤ x + b / r ∧ x + b / r ≤ M := by
    change Y / 2 ≤ r * x + b ∧ r * x + b ≤ 3 * Y at hx
    have he : x + b / r = (r * x + b) / r := by field_simp
    rw [he, show M / 8 = (Y / 2) / r by dsimp [M]; ring]
    exact ⟨div_le_div_of_nonneg_right hx.1 hr0.le,
      div_le_div_of_nonneg_right (by linarith [hx.2]) hr0.le⟩
  have hlen (x : ℝ) (hx : x ∈ I) (y : ℝ) (hy : y ∈ I) : y - x ≤ M := by
    linarith [(hsize x hx).1, (hsize y hy).2]
  have hsub : affineInterval r b J ⊆ I := fun _ hx => hJI hx
  obtain ⟨hmono, hmag⟩ := logDerivatives_top hk hM hsize (v := v)
  have heq :
      (fun n : ℤ => if (n : ℝ) ∈ affineInterval r b J then
          phase (logDerivatives v r b 0 n) else 0) =
      (fun n : ℤ => if (n : ℝ) ∈ affineInterval r b J then
          phase (v * Real.log (r * n + b)) else 0) := by
    funext n
    split_ifs with hn
    · have hnpos : 0 < (n : ℝ) + b / r := by linarith [(hsize n (hsub hn)).1]
      have hrw : r * (n + b / r) = r * (n : ℝ) + b := by field_simp
      rw [← hrw, Real.log_mul hr0.ne' hnpos.ne']
      rfl
    · rfl
  rw [← heq]
  apply hd M (|v| * M ^ (-(k : ℝ))) I (affineInterval r b J)
    (logDerivatives v r b) hM (convex_affineInterval (convex_Icc _ _) _ _) hlen
    (convex_affineInterval hJ _ _) hsub _ hmono _ _ hmag
  · intro j _ x hx
    exact (logDerivatives_hasDerivAt v r b j x (by linarith [(hsize x hx).1])).hasDerivWithinAt
  · rw [add_comm, Real.rpow_add hM]
    gcongr
  · calc
      _ ≤ M ^ ((k : ℝ) - a) * M ^ (-(k : ℝ)) := by gcongr
      _ = _ := by rw [← Real.rpow_add hM]; congr 1; ring

open Classical in
private theorem residue_sum_bound {Y v L : ℝ} {r : ℕ} (hr : 0 < r)
    {ξ : ℤ → ℂ} (hper : Function.Periodic ξ (r : ℤ)) (hξ : ∀ n, ‖ξ n‖ ≤ 1)
    {J : Set ℝ} (hJI : J ⊆ Set.Icc (Y / 2) (3 * Y))
    (hb : ∀ b : ℤ, ‖∑ᶠ m : ℤ, if (m : ℝ) ∈ affineInterval (r : ℝ) b J then
        phase (v * Real.log ((r : ℝ) * m + b)) else 0‖ ≤ L) :
    ‖∑ᶠ n : ℤ, if (n : ℝ) ∈ J then ξ n * phase (v * Real.log n) else 0‖ ≤ (r : ℝ) * L := by
  classical
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hrz : (0 : ℤ) < r := by exact_mod_cast hr
  let s := (OrdinaryV89.FirstDifference.finite_integer_trace
    (show BddBelow J from ⟨Y / 2, fun _ hx => (hJI hx).1⟩)
    (show BddAbove J from ⟨3 * Y, fun _ hx => (hJI hx).2⟩)).toFinset
  have hs (n : ℤ) : n ∈ s ↔ (n : ℝ) ∈ J := Set.Finite.mem_toFinset _
  let residues := Ico (0 : ℤ) (r : ℤ)
  have hfiber (b : ℤ) (hbr : b ∈ residues) :
      ‖∑ n ∈ s.filter (fun n => n % (r : ℤ) = b), ξ n * phase (v * Real.log n)‖ ≤ L := by
    let Jb := affineInterval (r : ℝ) (b : ℝ) J
    have htfinite : {m : ℤ | (m : ℝ) ∈ Jb}.Finite :=
      OrdinaryV89.FirstDifference.finite_integer_trace
        ⟨(Y / 2 - b) / r, fun x hx => (div_le_iff₀ hr0).mpr (by
          have hh := (hJI (show (r : ℝ) * x + b ∈ J from hx)).1
          linarith)⟩
        ⟨(3 * Y - b) / r, fun x hx => (le_div_iff₀ hr0).mpr (by
          have hh := (hJI (show (r : ℝ) * x + b ∈ J from hx)).2
          linarith)⟩
    let t := htfinite.toFinset
    have ht (m : ℤ) : m ∈ t ↔ (m : ℝ) ∈ Jb := Set.Finite.mem_toFinset _
    have hbr' := mem_Ico.mp hbr
    have hsum :
        ∑ m ∈ t, ξ b * phase (v * Real.log ((r : ℝ) * m + b)) =
          ∑ n ∈ s.filter (fun n => n % (r : ℤ) = b), ξ n * phase (v * Real.log n) := by
      apply sum_bij (fun m _ => (r : ℤ) * m + b)
      · intro m hm
        apply mem_filter.mpr
        constructor
        · apply (hs _).mpr
          push_cast
          exact (ht m).mp hm
        · rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hbr'.1 hbr'.2]
      · intro m _ m' _ he
        exact mul_left_cancel₀ hrz.ne' (add_right_cancel he)
      · intro n hn
        obtain ⟨hns, hnb⟩ := mem_filter.mp hn
        have hnrepr : (r : ℤ) * (n / (r : ℤ)) + b = n := by
          rw [← hnb, Int.mul_ediv_add_emod]
        refine ⟨n / (r : ℤ), (ht _).mpr ?_, hnrepr⟩
        change ((r : ℝ) * (((n / (r : ℤ)) : ℤ) : ℝ) + b) ∈ J
        rw [← Int.cast_natCast r, ← Int.cast_mul, ← Int.cast_add, hnrepr]
        exact (hs _).mp hns
      · intro m _
        have hh := hper.zsmul m b
        simpa [zsmul_eq_mul, add_comm, mul_comm, Int.cast_add, Int.cast_mul, hh] using
          congrArg (fun z => z * phase (v * Real.log ((r : ℝ) * m + b))) hh.symm
    rw [← hsum, ← mul_sum, norm_mul]
    calc
      _ ≤ 1 * ‖∑ m ∈ t, phase (v * Real.log ((r : ℝ) * m + b))‖ :=
        mul_le_mul_of_nonneg_right (hξ b) (norm_nonneg _)
      _ ≤ L := by
        rw [one_mul, ← sum_on_integer_trace Jb _ t ht]
        exact hb b
  rw [sum_on_integer_trace J _ s hs,
    ← sum_fiberwise_of_maps_to (t := residues) (g := fun n : ℤ => n % (r : ℤ))
      (fun n _ => mem_Ico.mpr ⟨Int.emod_nonneg _ hrz.ne', Int.emod_lt_of_pos _ hrz⟩)]
  calc
    _ ≤ ∑ b ∈ residues, ‖∑ n ∈ s.filter (fun n => n % (r : ℤ) = b),
          ξ n * phase (v * Real.log n)‖ := norm_sum_le _ _
    _ ≤ ∑ _b ∈ residues, L := sum_le_sum hfiber
    _ = _ := by simp [residues, Int.card_Ico, nsmul_eq_mul]

theorem periodicDerivativeEstimate : PeriodicDerivativeEstimate := by
  classical
  intro B α hB hα hα'
  let a := α / 8
  have ha : 0 < a := by dsimp [a]; positivity
  have ha' : a < 1 / 4 := by dsimp [a]; linarith
  have haα : 2 * a ≤ α := by dsimp [a]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * B + a)
  have hk1 : 1 ≤ k := by
    by_contra! hh
    have : k = 0 := by omega
    rw [this, Nat.cast_zero] at hk
    linarith
  let C : ℝ := ((k - 1).factorial : ℝ) * 8 ^ (k : ℝ)
  have hC : 1 ≤ C := mul_le_mul
    (show (1 : ℝ) ≤ (k - 1).factorial by exact_mod_cast Nat.factorial_pos (k - 1))
    (Real.one_le_rpow (by norm_num) (by positivity)) (by norm_num) (by positivity)
    |>.trans_eq' (one_mul 1)
  obtain ⟨δ, hδ, hD⟩ := OrdinaryV89.Derivative.derivativeEstimate k hk1 a ha ha'
  obtain ⟨K, hK, hD⟩ := hD C hC
  let ε := min δ 1
  have hε : 0 < ε := lt_min hδ zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right _ _
  refine ⟨ε / 2, max (4 * K) 12, by positivity, by positivity, ?_⟩
  intro Y v r ξ J hr hrY hvlo hvhi hper hξ hJ hJI
  rw [← Real.sqrt_eq_rpow] at hrY
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hYnonneg := (Real.sqrt_pos.mp (zero_lt_one.trans_le (hr1.trans hrY))).le
  have hY1 : 1 ≤ Y := by
    simpa using (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) hYnonneg).mp (hr1.trans hrY)
  have hY0 : 0 < Y := by linarith
  let M := 4 * Y / r
  have hM0 : 0 < M := by dsimp [M]; positivity
  by_cases hY : 4 ≤ Y
  · obtain ⟨hsM, _⟩ := scale_bounds hY hr1 hrY (rfl : M = 4 * Y / r)
    have hM1 : 1 ≤ M := hr1.trans (hrY.trans hsM)
    have hres := residue_sum_bound hr hper hξ hJI
      (fun b => bound_one_residue hk1 hk.le ha haα hB hY hr1 hrY hvlo hvhi hD hJ hJI (b := b))
    have hMsaving : M ^ (-ε) ≤ Y ^ (-(ε / 2)) := calc
      _ ≤ (Real.sqrt Y) ^ (-ε) :=
        Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.2 hY0) hsM (neg_nonpos.mpr hε.le)
      _ = _ := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hY0.le]; congr 1; ring
    have hscale : (r : ℝ) * M = 4 * Y := by dsimp [M]; field_simp
    calc
      _ ≤ (r : ℝ) * (K * M ^ (1 - δ)) := hres
      _ ≤ (r : ℝ) * (K * M ^ (1 - ε)) := by
        gcongr
        exact min_le_left _ _
      _ = (4 * K) * (Y * M ^ (-ε)) := by
        rw [sub_eq_add_neg, Real.rpow_add hM0, Real.rpow_one]
        calc
          _ = K * ((r : ℝ) * M) * M ^ (-ε) := by ring
          _ = _ := by rw [hscale]; ring
      _ ≤ (4 * K) * (Y * Y ^ (-(ε / 2))) := by gcongr
      _ = (4 * K) * Y ^ (1 - ε / 2) := by
        rw [sub_eq_add_neg, Real.rpow_add hY0, Real.rpow_one]
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · let s := (OrdinaryV89.FirstDifference.finite_integer_trace
      (show BddBelow J from ⟨Y / 2, fun _ hx => (hJI hx).1⟩)
      (show BddAbove J from ⟨3 * Y, fun _ hx => (hJI hx).2⟩)).toFinset
    have hs (n : ℤ) : n ∈ s ↔ (n : ℝ) ∈ J := Set.Finite.mem_toFinset _
    have hsmall : s ⊆ Ico (0 : ℤ) 12 := by
      intro n hn
      have hmem := hJI ((hs _).mp hn)
      apply mem_Ico.mpr
      exact ⟨by exact_mod_cast (show (0 : ℝ) ≤ (n : ℝ) by linarith [hmem.1]),
        by exact_mod_cast (show (n : ℝ) < 12 by linarith [hmem.2])⟩
    rw [sum_on_integer_trace J _ s hs]
    calc
      _ ≤ ∑ n ∈ s, ‖ξ n * phase (v * Real.log n)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ s, (1 : ℝ) :=
        sum_le_sum fun n _ => by simpa [norm_mul, norm_phase] using hξ n
      _ ≤ 12 := by
        have hc := card_le_card hsmall
        simp [Int.card_Ico] at hc
        simpa using (show (s.card : ℝ) ≤ 12 by exact_mod_cast hc)
      _ ≤ max (4 * K) 12 * Y ^ (1 - ε / 2) := by
        have hpow : 1 ≤ Y ^ (1 - ε / 2) := Real.one_le_rpow hY1 (by linarith)
        calc
          _ ≤ max (4 * K) 12 := le_max_right _ _
          _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow

private theorem sum_by_parts (f w : ℤ → ℂ) {p q : ℤ} (hpq : p ≤ q) :
    ∑ n ∈ Icc p q, w n * f n =
      w q * (∑ n ∈ Icc p q, f n) -
        ∑ n ∈ Ico p q, (w (n + 1) - w n) * (∑ m ∈ Icc p n, f m) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, q = p + (d : ℤ) := ⟨(q - p).toNat, by omega⟩
  clear hpq
  induction d with
  | zero => simp
  | succ d ih =>
    let t := p + (d : ℤ)
    have he : p + ((d + 1 : ℕ) : ℤ) = t + 1 := by simp [t, add_assoc]
    rw [he]
    have ht : p ≤ t := by dsimp [t]; omega
    have hcc : Icc p (t + 1) = insert (t + 1) (Icc p t) := by
      ext n
      simp only [mem_Icc, mem_insert]
      omega
    have hco : Ico p (t + 1) = insert t (Ico p t) := by
      ext n
      simp only [mem_Ico, mem_insert]
      omega
    rw [hco, hcc, sum_insert (by simp), sum_insert (by simp), sum_insert (by simp)]
    rw [ih]
    ring

theorem weightedPeriodicDerivativeEstimate : WeightedPeriodicDerivativeEstimate := by
  classical
  intro B α hB hα hα'
  obtain ⟨δ, K, hδ, hK, hbase⟩ := periodicDerivativeEstimate B α hB hα hα'
  refine ⟨δ, K, hδ, hK, ?_⟩
  intro Y v r ξ w J S V hr hrY hvlo hvhi hper hξ hJ hJI hS hV hw hvar
  let f : ℤ → ℂ := fun n => ξ n * phase (v * Real.log n)
  let s := (OrdinaryV89.FirstDifference.finite_integer_trace
    (show BddBelow J from ⟨Y / 2, fun _ hx => (hJI hx).1⟩)
    (show BddAbove J from ⟨3 * Y, fun _ hx => (hJI hx).2⟩)).toFinset
  have hs (n : ℤ) : n ∈ s ↔ (n : ℝ) ∈ J := Set.Finite.mem_toFinset _
  have hnonneg : 0 ≤ K * Y ^ (1 - δ) := by
    have hy : 0 < Y := Real.sqrt_pos.mp <|
      (show (0 : ℝ) < r by exact_mod_cast hr).trans_le (by rwa [Real.sqrt_eq_rpow])
    positivity
  change ‖∑ᶠ n : ℤ, if (n : ℝ) ∈ J then w n * f n else 0‖ ≤ _
  rw [sum_on_integer_trace J _ s hs]
  by_cases hne : s.Nonempty
  · obtain ⟨p, q, hpq, hp, hq, hsq⟩ := integer_trace_interval hJ hs hne
    have hprefix (n : ℤ) (hn : n ∈ Icc p q) :
        ‖∑ m ∈ Icc p n, f m‖ ≤ K * Y ^ (1 - δ) := by
      have hnp := mem_Icc.mp hn
      have hnJ := (hs n).mp (hsq ▸ hn)
      have hsub : Set.Icc (p : ℝ) n ⊆ J := hJ.ordConnected.out hp hnJ
      have hsum := hbase Y v r ξ (Set.Icc (p : ℝ) n) hr hrY hvlo hvhi hper hξ
        (convex_Icc _ _) (hsub.trans hJI)
      rw [← sum_on_integer_trace (Set.Icc (p : ℝ) n) f (Icc p n) (by
        intro m
        simp)]
      exact hsum
    rw [hsq, sum_by_parts f w hpq]
    calc
      _ ≤ ‖w q * ∑ n ∈ Icc p q, f n‖ +
          ‖∑ n ∈ Ico p q, (w (n + 1) - w n) * (∑ m ∈ Icc p n, f m)‖ :=
        norm_sub_le _ _
      _ ≤ S * (K * Y ^ (1 - δ)) +
          ∑ n ∈ Ico p q, ‖w (n + 1) - w n‖ * (K * Y ^ (1 - δ)) := by
        apply add_le_add
        · rw [norm_mul]
          exact mul_le_mul (hw q hq) (hprefix q (mem_Icc.mpr ⟨hpq, le_rfl⟩))
            (norm_nonneg _) hS
        · refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (hprefix n (mem_Icc.mpr ⟨(mem_Ico.mp hn).1, (mem_Ico.mp hn).2.le⟩))
            (norm_nonneg _)
      _ ≤ (S + V) * (K * Y ^ (1 - δ)) := by
        rw [← sum_mul, add_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (hvar p q hp hq) hnonneg) _
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp [mul_nonneg (add_nonneg hS hV) hnonneg]

end

end OrdinaryV89.PeriodicDerivative
