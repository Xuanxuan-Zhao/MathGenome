import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BalancedColour
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ColourBlock
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open scoped BigOperators

namespace ArithmeticShiftLaws.BalancedColour

open ArithmeticShiftLaws.ColourBlock.Specs
open Specs

noncomputable def colourDistance : ColourDistanceType := @Specs.colourDistance

theorem mem_primePool {N p : ℕ} {α : ℝ} {D : Finset ℕ} :
    p ∈ primePool N α D ↔ p.Prime ∧ (p : ℝ) ≤ (N : ℝ) ^ α ∧ p ∉ D := by
  classical
  simp only [primePool, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  tauto

private noncomputable def coefficient {P : Finset ℕ} {k : ℕ}
    (colour : P → Fin k) (i : Fin k) (p : P) : ℝ :=
  ((if colour p = i then 1 else 0) - 1 / (k : ℝ)) / (p.val : ℝ)

private theorem discrepancy_eq_sum {P : Finset ℕ} {k : ℕ}
    (colour : P → Fin k) (i : Fin k) (f : P → ℝ) :
    discrepancy colour i f = ∑ p : P, coefficient colour i p * f p := by
  rw [discrepancy, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by unfold coefficient; ring

private theorem abs_coefficient_le {P : Finset ℕ} {k : ℕ} (hk : 0 < k)
    (colour : P → Fin k) (i : Fin k) (p : P) :
    |coefficient colour i p| ≤ 1 / (p.val : ℝ) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  have hu : (1 : ℝ) / k ≤ 1 := (div_le_one (by positivity)).2 hk'
  rw [coefficient, abs_div, abs_of_nonneg (by positivity : 0 ≤ (p.val : ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  split <;> apply abs_le.2 <;> constructor <;> linarith

private theorem reciprocal_mass_le_one {l : ℕ} {P : Finset ℕ} (hl : 2 ≤ l)
    (hP : InBlock l P) : (∑ p : P, (1 : ℝ) / (p.val : ℝ)) ≤ 1 := by
  have hcard : P.card ≤ l := by
    calc
      P.card ≤ (Finset.Ico l (2 * l)).card :=
        Finset.card_le_card fun p hp => Finset.mem_Ico.2 (hP p hp).2
      _ = l := by rw [Nat.card_Ico]; omega
  calc
    (∑ p : P, (1 : ℝ) / (p.val : ℝ)) ≤ ∑ _p : P, (1 : ℝ) / (l : ℝ) := by
      apply Finset.sum_le_sum
      intro p _
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hP p p.property).2.1)
    _ = (P.card : ℝ) * (1 / (l : ℝ)) := by simp
    _ ≤ (l : ℝ) * (1 / (l : ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = 1 := by field_simp

private theorem discrepancy_sub_le {l k : ℕ} {P : Finset ℕ} (hl : 2 ≤ l)
    (hP : InBlock l P) (hk : 0 < k) (colour : P → Fin k) (i : Fin k)
    {f g : P → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : ∀ p, |f p - g p| ≤ A) :
    |discrepancy colour i f - discrepancy colour i g| ≤ A := by
  rw [discrepancy_eq_sum, discrepancy_eq_sum, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  calc
    |∑ p : P, coefficient colour i p * (f p - g p)| ≤
        ∑ p : P, (1 / (p.val : ℝ)) * A := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro p _
      rw [abs_mul]
      exact mul_le_mul (abs_coefficient_le hk colour i p) (h p) (abs_nonneg _) (by positivity)
    _ = (∑ p : P, (1 : ℝ) / (p.val : ℝ)) * A := by rw [Finset.sum_mul]
    _ ≤ A := by simpa using mul_le_mul_of_nonneg_right (reciprocal_mass_le_one hl hP) hA

open MeasureTheory Set in
private theorem clipped_bound {P : Finset ℕ} {d k : ℕ} (colour : P → Fin k) (i : Fin k)
    (a : P → Fin d → ℝ) (u : Fin d → ℝ) (c B : ℝ)
    (h : ∀ s, 0 ≤ s → |discrepancy colour i (thresholdWeight a u c s)| ≤ B) :
    |discrepancy colour i (clippedSquare a u c)| ≤ B := by
  let r (p : P) := |∑ j : Fin d, u j * a p j - c * Real.log (p.val : ℝ)|
  let F (p : P) : ℝ → ℝ := (Iio (r p ^ 2)).indicator (fun _ => 1)
  let J := Ioc (0 : ℝ) 1
  have hF (p : P) : IntegrableOn (F p) J := by
    exact (integrableOn_const (by simp [J, Real.volume_Ioc])).indicator measurableSet_Iio
  have hInt (p : P) : (∫ t in J, F p t) = clippedSquare a u c p := by
    change (∫ t in J, (Iio (r p ^ 2)).indicator (fun _ => (1 : ℝ)) t) = min 1 (r p ^ 2)
    rw [setIntegral_indicator measurableSet_Iio]
    have he : J ∩ Iio (r p ^ 2) =ᵐ[volume] Ioc 0 (min 1 (r p ^ 2)) := by
      filter_upwards [volume.ae_ne (r p ^ 2)] with t ht
      apply propext
      simp only [J, mem_inter_iff, mem_Ioc, mem_Iio, le_min_iff]
      exact ⟨fun ⟨⟨h0, h1⟩, h2⟩ => ⟨h0, h1, h2.le⟩,
        fun ⟨h0, h1, h2⟩ => ⟨⟨h0, h1⟩, h2.lt_of_ne ht⟩⟩
    rw [setIntegral_congr_set he, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Ioc_of_le (le_min zero_le_one (sq_nonneg _)), sub_zero]
  let H (t : ℝ) := ∑ p : P, coefficient colour i p * F p t
  have hH : IntegrableOn H J :=
    integrable_finsetSum _ fun p _ => (hF p).const_mul _
  have h' (t : ℝ) (ht : t ∈ J) : |H t| ≤ B := by
    have hweight (p : P) : F p t = thresholdWeight a u c (Real.sqrt t) p := by
      change (if t < r p ^ 2 then 1 else 0) = (if Real.sqrt t < r p then 1 else 0)
      have he : t < r p ^ 2 ↔ Real.sqrt t < r p := by
        rw [← Real.sqrt_lt_sqrt_iff ht.1.le, Real.sqrt_sq (abs_nonneg _)]
      simp only [he]
    simpa only [discrepancy_eq_sum, H, hweight] using h (Real.sqrt t) (Real.sqrt_nonneg t)
  calc
    |discrepancy colour i (clippedSquare a u c)| = |∫ t in J, H t| := by
      congr 1
      rw [discrepancy_eq_sum, integral_finsetSum _ (fun p _ => (hF p).const_mul _)]
      simp_rw [integral_const_mul, hInt]
    _ ≤ ∫ t in J, |H t| := abs_integral_le_integral_abs
    _ ≤ ∫ _t in J, B :=
      setIntegral_mono_on hH.abs (integrableOn_const (by simp [J, Real.volume_Ioc]))
        measurableSet_Ioc h'
    _ = B := by simp [J, Real.volume_real_Ioc]

private theorem cosine_bound {l k : ℕ} {P : Finset ℕ} (hl : 2 ≤ l)
    (hP : InBlock l P) (hk : 0 < k) (colour : P → Fin k) (i : Fin k)
    {B : ℝ} (hB : 0 ≤ B)
    (hgrid : ∀ j : Fin (2 * l ^ 3 + 1),
      |discrepancy colour i (cosineWeight (gridPoint l j))| ≤ B)
    {T v : ℝ} (hv : |v| ≤ T) :
    |discrepancy colour i (cosineWeight v)| ≤
      B + (2 + 2 * max T 0) * (1 / (l : ℝ)) := by
  have hl' : (0 : ℝ) < l := by positivity
  by_cases hvl : |v| ≤ (l : ℝ)
  · obtain ⟨j, _, hj⟩ := ArithmeticShiftLaws.ColourBlock.gridCovers l hl v hvl
    let w := gridPoint l j
    have hclose (p : P) :
        |cosineWeight v p - cosineWeight w p| ≤ 2 / (l : ℝ) := by
      have hp : (1 : ℝ) ≤ p.val := by
        exact_mod_cast (show 1 ≤ p.val from (by omega : 1 ≤ l).trans (hP p p.property).2.1)
      have hp' : (p.val : ℝ) ≤ 2 * (l : ℝ) := by exact_mod_cast (hP p p.property).2.2.le
      have hlog := Real.log_nonneg hp
      calc
        _ = |Real.cos (w * Real.log (p.val : ℝ)) - Real.cos (v * Real.log (p.val : ℝ))| := by
          unfold cosineWeight
          congr 1
          ring
        _ ≤ |w * Real.log (p.val : ℝ) - v * Real.log (p.val : ℝ)| :=
          Real.abs_cos_sub_cos_le _ _
        _ = |v - w| * Real.log (p.val : ℝ) := by
          rw [← sub_mul, abs_mul, abs_sub_comm w v, abs_of_nonneg hlog]
        _ ≤ (1 / (l : ℝ) ^ 2) * (2 * (l : ℝ)) :=
          mul_le_mul hj ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
            hlog (by positivity)
        _ = _ := by field_simp
    have hdiff := discrepancy_sub_le hl hP hk colour i (by positivity) hclose
    calc
      _ ≤ |discrepancy colour i (cosineWeight v) - discrepancy colour i (cosineWeight w)| +
          |discrepancy colour i (cosineWeight w)| := by
        simpa only [sub_add_cancel] using
          abs_add_le (discrepancy colour i (cosineWeight v) -
            discrepancy colour i (cosineWeight w)) (discrepancy colour i (cosineWeight w))
      _ ≤ 2 / (l : ℝ) + B := add_le_add hdiff (hgrid j)
      _ ≤ _ := by
        have : 0 ≤ 2 * max T 0 * (1 / (l : ℝ)) := by positivity
        rw [add_mul]
        linarith [show (2 : ℝ) * (1 / (l : ℝ)) = 2 / (l : ℝ) by ring]
  · have htrivial (p : P) : |cosineWeight v p - (0 : ℝ)| ≤ 2 := by
      rw [sub_zero, cosineWeight, abs_of_nonneg (sub_nonneg.2 (Real.cos_le_one _))]
      linarith [Real.neg_one_le_cos (v * Real.log (p.val : ℝ))]
    have hdiff := discrepancy_sub_le hl hP hk colour i (g := fun _ => 0) (by norm_num) htrivial
    have hz : discrepancy colour i (fun _ => 0) = 0 := by simp [discrepancy_eq_sum]
    rw [hz, sub_zero] at hdiff
    have hratio : 1 ≤ max T 0 * (1 / (l : ℝ)) := by
      rw [mul_one_div, le_div_iff₀ hl', one_mul]
      exact (lt_of_not_ge hvl).le.trans (hv.trans (le_max_left _ _))
    apply hdiff.trans
    rw [add_mul, mul_assoc]
    nlinarith [show 0 ≤ (2 : ℝ) * (1 / (l : ℝ)) by positivity]

private def dyadic (j : ℕ) : ℕ := 2 ^ (j + 1)

private theorem two_le_dyadic (j : ℕ) : 2 ≤ dyadic j := by
  unfold dyadic
  rw [pow_succ]
  have : 0 < 2 ^ j := by positivity
  omega

private noncomputable def blockError (j : ℕ) : ℝ :=
  Real.sqrt (Real.log (2 * (dyadic j : ℝ)) / (dyadic j : ℝ))

private theorem sqrt_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx _), ih, pow_succ]

private theorem blockError_summable : Summable blockError := by
  let q := Real.sqrt (Real.sqrt 2)
  have hq : 1 < q := by
    dsimp [q]
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) Real.one_lt_sqrt_two
  have hqinv : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hs : Summable (fun j : ℕ => 2 * q⁻¹ ^ j) :=
    (summable_geometric_of_lt_one (by positivity) hqinv).mul_left 2
  apply Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) _ hs
  intro j
  let l : ℝ := dyadic j
  have hl : 0 < l := by
    dsimp [l]
    exact_mod_cast (show 0 < dyadic j from lt_of_lt_of_le (by decide) (two_le_dyadic j))
  have hl' : l = (2 : ℝ) ^ (j + 1) := by simp [l, dyadic]
  have hlogs : Real.log (2 * l) ≤ 4 * Real.sqrt l := by
    have h0 : 0 < Real.sqrt (2 * l) := Real.sqrt_pos.2 (by positivity)
    have h1 := Real.log_le_sub_one_of_pos h0
    rw [Real.log_sqrt (by positivity : 0 ≤ 2 * l), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have h2 : Real.sqrt (2 : ℝ) ≤ 2 := by
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)] at ⊢
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg l)]
  have hid : Real.sqrt (Real.sqrt l) = q ^ (j + 1) := by
    rw [hl', sqrt_pow_of_nonneg (by norm_num), sqrt_pow_of_nonneg (by positivity)]
  change Real.sqrt (Real.log (2 * l) / l) ≤ _
  calc
    _ ≤ Real.sqrt ((4 : ℝ) / Real.sqrt l) := by
      apply Real.sqrt_le_sqrt
      calc
        Real.log (2 * l) / l ≤ (4 * Real.sqrt l) / l := by gcongr
        _ = _ := by
          rw [div_eq_div_iff (ne_of_gt hl) (Real.sqrt_pos.2 hl).ne', mul_assoc,
            Real.mul_self_sqrt hl.le]
    _ = 2 * q⁻¹ ^ (j + 1) := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4), hid, inv_pow, div_eq_mul_inv]
      rw [show Real.sqrt (4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    _ ≤ _ := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by positivity) hqinv.le) (by norm_num)

private theorem dyadic_reciprocal_summable :
    Summable (fun j => (1 : ℝ) / (dyadic j : ℝ)) := by
  have he (j : ℕ) : (1 : ℝ) / (dyadic j : ℝ) = (1 / 2) ^ j * (1 / 2) := by
    rw [dyadic, Nat.cast_pow, Nat.cast_ofNat, one_div, ← inv_pow, pow_succ]
    norm_num
  simpa only [he] using summable_geometric_two.mul_right (1 / 2)

private def blockIndex (p : ℕ) : ℕ := Nat.log 2 p - 1

private def block (P : Finset ℕ) (j : ℕ) : Finset ℕ :=
  P.filter fun p => blockIndex p = j

private theorem block_subset (P : Finset ℕ) (j : ℕ) : block P j ⊆ P :=
  Finset.filter_subset _ _

private def embedBlock (P : Finset ℕ) (j : ℕ) (p : block P j) : P :=
  ⟨p.val, block_subset P j p.property⟩

private theorem index_embedBlock (P : Finset ℕ) (j : ℕ) (p : block P j) :
    blockIndex (embedBlock P j p).val = j :=
  (Finset.mem_filter.1 p.property).2

private theorem block_in_range {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (j : ℕ) :
    InBlock (dyadic j) (block P j) := by
  intro p hp
  have hprime := hP p (block_subset P j hp)
  have hindex : blockIndex p = j := (Finset.mem_filter.1 hp).2
  have hpos : 0 < Nat.log 2 p := Nat.log_pos (by decide) hprime.two_le
  have he : j + 1 = Nat.log 2 p := by unfold blockIndex at hindex; omega
  refine ⟨hprime, ?_, ?_⟩
  · rw [dyadic, he]
    exact Nat.pow_log_le_self _ hprime.ne_zero
  · rw [dyadic, he, Nat.mul_comm 2, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _

private theorem discrepancy_by_blocks {P : Finset ℕ} {k : ℕ}
    (localColour : ∀ j : ℕ, block P j → Fin k)
    (colour : P → Fin k)
    (hcolour : ∀ j p, colour (embedBlock P j p) = localColour j p)
    (i : Fin k) (f : P → ℝ) :
    discrepancy colour i f =
      ∑ j ∈ Finset.univ.image (fun p : P => blockIndex p.val),
        discrepancy (localColour j) i (f ∘ embedBlock P j) := by
  classical
  simp only [discrepancy_eq_sum]
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun (p : P) _ => Finset.mem_image_of_mem (fun p : P => blockIndex p.val) (Finset.mem_univ p))]
  apply Finset.sum_congr rfl
  intro j _
  symm
  refine Finset.sum_bij (fun p _ => embedBlock P j p) ?_ ?_ ?_ ?_
  · intro p _
    simp [index_embedBlock]
  · intro p _ q _ hpq
    exact Subtype.ext (congrArg (fun x : P => x.val) hpq)
  · intro p hp
    have he : blockIndex p.val = j := (Finset.mem_filter.1 hp).2
    exact ⟨⟨p.val, Finset.mem_filter.2 ⟨p.property, he⟩⟩, Finset.mem_univ _, rfl⟩
  · intro p _
    simp only [Function.comp_apply, coefficient, hcolour]
    rfl

private theorem balanced_primes (d k : ℕ) (hk : 0 < k) :
    ∃ (C : ℝ) (K : ℝ → ℝ), 0 < C ∧ (∀ T, 0 < K T) ∧
      ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) →
      ∀ a : P → Fin d → ℝ, ∃ colour : P → Fin k, IsBalanced a colour C K := by
  classical
  obtain ⟨A, hA, hblock⟩ := ArithmeticShiftLaws.ColourBlock.balancedBlock d k hk
  let C := 1 + ∑' j, A * blockError j
  let K (T : ℝ) := C + ∑' j, (2 + 2 * max T 0) * (1 / (dyadic j : ℝ))
  have ha (j : ℕ) : 0 ≤ A * blockError j := mul_nonneg hA.le (Real.sqrt_nonneg _)
  have hb (T : ℝ) (j : ℕ) : 0 ≤ (2 + 2 * max T 0) * (1 / (dyadic j : ℝ)) := by positivity
  have hsumA := blockError_summable.mul_left A
  have hsumB (T : ℝ) := dyadic_reciprocal_summable.mul_left (2 + 2 * max T 0)
  have hC : 0 < C := by
    dsimp [C]
    have hnonneg : 0 ≤ ∑' j, A * blockError j := tsum_nonneg ha
    linarith
  refine ⟨C, K, hC, fun T => add_pos_of_pos_of_nonneg hC (tsum_nonneg (hb T)), ?_⟩
  intro P hP a
  let aBlock (j : ℕ) := a ∘ embedBlock P j
  choose localColour hlocal using fun j =>
    hblock (dyadic j) (block P j) (two_le_dyadic j) (block_in_range hP j) (aBlock j)
  let colour (p : P) :=
    localColour (blockIndex p.val)
      ⟨p.val, Finset.mem_filter.2 ⟨p.property, rfl⟩⟩
  have hcolour (j : ℕ) (p : block P j) :
      colour (embedBlock P j p) = localColour j p := by
    have hlocalq (q : P) (n : ℕ) (he : blockIndex q.val = n) :
        colour q = localColour n
          ⟨q.val, Finset.mem_filter.2 ⟨q.property, he⟩⟩ := by
      subst n
      rfl
    exact hlocalq (embedBlock P j p) j (index_embedBlock P j p)
  let J := Finset.univ.image (fun p : P => blockIndex p.val)
  have hglobal (i : Fin k) (f : P → ℝ) (bound : ℕ → ℝ)
      (h : ∀ j, |discrepancy (localColour j) i (f ∘ embedBlock P j)| ≤ bound j) :
      |discrepancy colour i f| ≤ ∑ j ∈ J, bound j := by
    rw [discrepancy_by_blocks localColour colour hcolour]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h j)
  have hpartial : (∑ j ∈ J, A * blockError j) ≤ C := by
    exact (hsumA.sum_le_tsum J (fun j _ => ha j)).trans (by dsimp [C]; linarith)
  refine ⟨colour, ?_, ?_, ?_⟩
  · intro i x hx
    exact (hglobal i (initialWeight x) (fun j => A * blockError j)
      (fun j => (hlocal j).1 i x hx)).trans hpartial
  · intro i u c
    exact (hglobal i (clippedSquare a u c) (fun j => A * blockError j)
      (fun j => clipped_bound _ i (aBlock j) u c _ ((hlocal j).2.1 i u c))).trans hpartial
  · intro T i v hv
    refine (hglobal i (cosineWeight v)
      (fun j => A * blockError j + (2 + 2 * max T 0) * (1 / (dyadic j : ℝ)))
      (fun j => cosine_bound (two_le_dyadic j) (block_in_range hP j) hk
        (localColour j) i (ha j) ((hlocal j).2.2 i) hv)).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add hpartial ((hsumB T).sum_le_tsum J (fun j _ => hb T j))

theorem balancedColouring : BalancedColouring := by
  intro d k _ hk
  obtain ⟨C, K, hC, hK, h⟩ := balanced_primes d k hk
  refine ⟨C, K, hC, hK, ?_⟩
  intro N α R _ _ D _ _ a
  apply h (Specs.primePool N α D) _ a
  intro p hp
  exact (mem_primePool.1 hp).1

end ArithmeticShiftLaws.BalancedColour
