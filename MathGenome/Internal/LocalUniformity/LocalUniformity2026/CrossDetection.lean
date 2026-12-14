import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CrossDetection
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.AllResidues
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CrossDetectionResidueLocations
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CrossDetectionWeightRemoval
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Net
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Pairing
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Responses
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.AllResidues
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CrossDetectionResidueLocations
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.CrossDetectionWeightRemoval
open Filter MeasureTheory
open scoped BigOperators

namespace LocalUniformity.CrossDetection

noncomputable section

open ResponsesSpec SampleSpec CrossDetectionResidueLocationsSpec

open private card_grid_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Responses


private def residueField (p : ℕ) (hp : 0 < p) (A : Fin p → IntegerSequence) :
    IntegerSequence :=
  fun n => A (residue p hp n) ((n - 1) / (p : ℤ))

private theorem phase_align (z : ℂ) :
    ∃ c : ℂ, ‖c‖ ≤ 1 ∧ c * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨0, by simp, by simp [hz]⟩
  let c : ℂ := (‖z‖ : ℂ) / z
  refine ⟨c, ?_, div_mul_cancel₀ _ hz⟩
  simp [c, norm_ne_zero_iff.mpr hz]

private theorem phase_averaged_response
    {primes : Finset ℕ} {N k : ℕ} {t C ε : ℝ}
    (ν : ℕ → ℝ) (rs : Residues primes) (Wc : ℕ → ℝ) (a : Rows primes)
    (tests : (q : Label primes) → Fin q.val → Set IntegerSequence)
    (hν : IsProbabilityWeight primes ν)
    (hT : ∀ q r, (tests q r).Nonempty)
    (hTc : ∀ q r B, B ∈ tests q r → ControlledSpec.IsTestAt.{0,0} k t C B)
    (hε : 0 < ε) :
    ∃ A : (q : Label primes) → Fin q.val → IntegerSequence,
      (∀ q r, ControlledSpec.IsTestAt.{0,0} k t C (A q r)) ∧
      allResidueMean N ν rs Wc a tests - ε ≤
        (∑ q : Label primes, ν q.val • ((q.val : ℝ)⁻¹ •
          ∑ r : Fin q.val, response N ν rs Wc a q r (fun m => conjugate (A q r m)))).re := by
  classical
  have hchoose (q : Label primes) (r : Fin q.val) :
      ∃ B ∈ tests q r,
        responseSup N ν rs Wc a q r (tests q r) - ε <
          ‖response N ν rs Wc a q r B‖ := by
    obtain ⟨x, ⟨B, hB, rfl⟩, hx⟩ := exists_lt_of_lt_csSup
      ((hT q r).image (fun B => ‖response N ν rs Wc a q r B‖))
      (show responseSup N ν rs Wc a q r (tests q r) - ε <
        responseSup N ν rs Wc a q r (tests q r) from sub_lt_self _ hε)
    exact ⟨B, hB, hx⟩
  choose B hB hnear using hchoose
  choose c hc hprod using fun q r => phase_align (response N ν rs Wc a q r (B q r))
  let A (q : Label primes) (r : Fin q.val) : IntegerSequence :=
    fun m => c q r * conjugate (B q r m)
  have hA (q : Label primes) (r : Fin q.val) :
      ControlledSpec.IsTestAt.{0,0} k t C (A q r) :=
    Controlled.test_contract _ _ _ _ _ _ (hc q r)
      (Controlled.test_conjugate _ _ _ _ _ (hTc q r _ (hB q r)))
  have hresp (q : Label primes) (r : Fin q.val) :
      response N ν rs Wc a q r (fun m => conjugate (A q r m)) =
        (‖response N ν rs Wc a q r (B q r)‖ : ℂ) := by
    rw [← hprod q r]
    unfold response
    simp only [A, conjugate, star_star, Algebra.smul_def, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring_nf
  refine ⟨A, hA, ?_⟩
  simp only [hresp, Complex.re_sum, Complex.smul_re, Complex.ofReal_re, smul_eq_mul]
  unfold allResidueMean
  have hsum (q : Label primes) :
      (q.val : ℝ)⁻¹ * (∑ r : Fin q.val, responseSup N ν rs Wc a q r (tests q r)) - ε ≤
        (q.val : ℝ)⁻¹ * (∑ r : Fin q.val, ‖response N ν rs Wc a q r (B q r)‖) := by
    by_cases hq : q.val = 0
    · simp [hq, hε.le]
    have hs := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun (r : Fin q.val) (_ : r ∈ Finset.univ) => (hnear q r).le)
      (inv_nonneg.mpr (Nat.cast_nonneg q.val : (0 : ℝ) ≤ q.val))
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast hq), one_mul] at hs
    exact hs
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Label primes)))
    fun q _ => mul_le_mul_of_nonneg_left (hsum q) (hν.1 q.val q.prop)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at hs
  have hp : ∑ q : Label primes, ν q.val = 1 := by
    exact (Finset.sum_finset_coe ν primes).trans hν.2
  simpa only [hp, one_mul] using hs


private theorem residueField_controlled {p k r : ℕ} {t C : ℝ} (hp : 0 < p)
    (A : Fin p → IntegerSequence)
    (hA : ∀ s, ControlledSpec.IsTestAt.{0,0} k t C (A s)) :
    ∃ B : IntegerSequence, ControlledSpec.IsTestAt.{0,0} k t C B ∧
      ∀ m : ℤ, residueField p hp A ((r : ℤ) + (p : ℤ) * m) = B m := by
  let s := residue p hp (r : ℤ)
  let shift := ((r : ℤ) - 1) / (p : ℤ)
  refine ⟨ControlledSpec.translate shift (A s),
    Controlled.test_translate _ _ _ _ _ _ (hA s), ?_⟩
  intro m
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : (r : ℤ) + (p : ℤ) * m - 1 = ((r : ℤ) - 1) + (p : ℤ) * m := by ring
  have hres : residue p hp ((r : ℤ) + (p : ℤ) * m) = s := by
    apply Fin.ext
    simp only [residue, s, he, Int.add_mul_emod_self_left]
  unfold residueField ControlledSpec.translate
  rw [hres, he, Int.add_mul_ediv_left _ _ hpz, add_comm]

/-- Averaging over the virtual residues cancels the factor q in the response. -/
private theorem averaged_response_eq (fieldIndices : field_indicesStatement)
    {primes : Finset ℕ} {N : ℕ} (ν : ℕ → ℝ) (rs : Residues primes)
    (Wc : ℕ → ℝ) (a : Rows primes) (q : Label primes) (hq : 0 < q.val)
    (A : Fin q.val → IntegerSequence) :
    (q.val : ℝ)⁻¹ • (∑ r : Fin q.val,
        response N ν rs Wc a q r (fun m => conjugate (A r m))) =
      (N : ℝ)⁻¹ • ∑ i ∈ initialSegment N,
        ((Wc i : ℂ) * residueField q.val hq A i) *
          ∑ p ∈ Finset.univ.erase q, rowTerm ν rs a p i := by
  classical
  unfold response
  simp only [conjugate, star_star, ← Finset.smul_sum, smul_smul]
  have hqR : (q.val : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hqR, one_mul]
  congr 1
  let r (i : ℕ) := residue q.val hq (i : ℤ)
  let f (i : ℕ) := ((Wc i : ℂ) * residueField q.val hq A i) *
    ∑ p ∈ Finset.univ.erase q, rowTerm ν rs a p i
  rw [← Finset.sum_fiberwise_of_maps_to (g := r)
    (fun i (_ : i ∈ initialSegment N) => Finset.mem_univ (r i)) f]
  apply Finset.sum_congr rfl
  intro rr _
  have hgrid : grid N q.val rr = (initialSegment N).filter (fun i => r i = rr) := by
    apply Finset.filter_congr
    intro i hi
    have h := (fieldIndices hq (Finset.mem_Icc.mp hi).1).1
    exact (Fin.ext_iff.trans (by simp only [r, h])).symm
  rw [← hgrid]
  apply Finset.sum_congr rfl
  intro i hi
  have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1
  have hi' : i ∈ (initialSegment N).filter (fun i => r i = rr) := hgrid ▸ hi
  have hrr := (Finset.mem_filter.mp hi').2
  change residue q.val hq (i : ℤ) = rr at hrr
  simp only [f, residueField, hrr, (fieldIndices hq h1).2, rowTerm]

private theorem restore_label_bound (fieldIndices : field_indicesStatement)
    {primes : Finset ℕ} {N : ℕ} {D₀ : ℝ}
    (ν : ℕ → ℝ) (rs : Residues primes) (Wc : ℕ → ℝ) (a : Rows primes)
    (hp : ∀ q : Label primes, 0 < q.val) (hqN : ∀ q : Label primes, q.val ≤ N)
    (hW : ClippedWeight N D₀ Wc) (hD₀ : 0 ≤ D₀)
    (ha : ∀ p, OneBoundedOnIntegers (a p))
    (A : (q : Label primes) → Fin q.val → IntegerSequence)
    (hA : ∀ q r, OneBoundedOnIntegers (A q r))
    (hν : IsProbabilityWeight primes ν) (hνmax : ∀ q ∈ primes, ν q ≤ 2 / (primes.card : ℝ)) :
    ‖(N : ℝ)⁻¹ • ∑ i ∈ initialSegment N,
        (Wc i : ℂ) * (∑ p : Label primes, rowTerm ν rs a p i) *
          (∑ q : Label primes, ν q.val • residueField q.val (hp q) (A q) i) -
      (∑ q : Label primes, ν q.val • ((q.val : ℝ)⁻¹ •
        ∑ r : Fin q.val, response N ν rs Wc a q r (fun m => conjugate (A q r m))))‖ ≤
      4 * D₀ / (primes.card : ℝ) := by
  classical
  have hdiag(q : Label primes) (i : ℕ) :
      (∑ p : Label primes, rowTerm ν rs a p i) -
        (∑ p ∈ Finset.univ.erase q, rowTerm ν rs a p i) = rowTerm ν rs a q i := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ q), add_sub_cancel_left]
  have hswap :
      ((N : ℝ)⁻¹ • ∑ i ∈ initialSegment N,
        (Wc i : ℂ) * (∑ p : Label primes, rowTerm ν rs a p i) *
          (∑ q : Label primes, ν q.val • residueField q.val (hp q) (A q) i)) =
      ∑ q : Label primes, ν q.val • ((N : ℝ)⁻¹ • ∑ i ∈ initialSegment N,
        ((Wc i : ℂ) * residueField q.val (hp q) (A q) i) *
          ∑ p : Label primes, rowTerm ν rs a p i) := by
    simp only [Algebra.smul_def, Finset.mul_sum]
    rw [Finset.sum_comm (s := initialSegment N)]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have heq :
    (N : ℝ)⁻¹ • ∑ i ∈ initialSegment N,
        (Wc i : ℂ) * (∑ p : Label primes, rowTerm ν rs a p i) *
          (∑ q : Label primes, ν q.val • residueField q.val (hp q) (A q) i) -
      (∑ q : Label primes, ν q.val • ((q.val : ℝ)⁻¹ •
        ∑ r : Fin q.val, response N ν rs Wc a q r (fun m => conjugate (A q r m)))) =
      ∑ q : Label primes, ν q.val • ((N : ℝ)⁻¹ •
        ∑ i ∈ initialSegment N, ((Wc i : ℂ) * residueField q.val (hp q) (A q) i) *
          rowTerm ν rs a q i) := by
    rw [hswap]
    simp only [averaged_response_eq fieldIndices ν rs Wc a _ (hp _)]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro q _
    rw [← smul_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_sub, hdiag]
  rw [heq]
  refine (norm_sum_le _ _).trans ?_
  have hb (q : Label primes) :
      ‖(N : ℝ)⁻¹ • ∑ i ∈ initialSegment N,
        ((Wc i : ℂ) * residueField q.val (hp q) (A q) i) * rowTerm ν rs a q i‖ ≤
        2 * D₀ * ν q.val := by
    have hq0 : (0 : ℝ) < q.val := by exact_mod_cast hp q
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (hp q).trans_le (hqN q)
    have hband := hν.1 q.val q.prop
    have hsum :
        (∑ i ∈ initialSegment N,
          ((Wc i : ℂ) * residueField q.val (hp q) (A q) i) * rowTerm ν rs a q i) =
        ∑ i ∈ grid N q.val (rs q),
          ((Wc i : ℂ) * residueField q.val (hp q) (A q) i) * rowTerm ν rs a q i := by
      rw [grid, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : (i - 1) % q.val = (rs q).val
      · simp [hi]
      · simp [rowTerm, gridIndicator, hi]
    have hterm (i : ℕ) (hi : i ∈ grid N q.val (rs q)) :
        ‖((Wc i : ℂ) * residueField q.val (hp q) (A q) i) * rowTerm ν rs a q i‖ ≤
          D₀ * (ν q.val * q.val) := by
      obtain ⟨hiN, hir⟩ := Finset.mem_filter.mp hi
      have hWi := hW i hiN
      have hAi := hA q (residue q.val (hp q) (i : ℤ)) (((i : ℤ) - 1) / (q.val : ℤ))
      have hAi' : ‖residueField q.val (hp q) (A q) i‖ ≤ 1 := hAi
      simp only [CrossDetectionResidueLocationsSpec.rowTerm, gridIndicator, ite_eq_left hir, mul_one, norm_mul, norm_smul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hWi.1]
      calc
        _ ≤ (D₀ * 1) * ((ν q.val * q.val) * 1) := by
          rw [abs_of_nonneg hband, abs_of_nonneg hq0.le]
          exact mul_le_mul (mul_le_mul hWi.2 hAi' (norm_nonneg _) hD₀)
            (mul_le_mul_of_nonneg_left (ha q _) (mul_nonneg hband hq0.le))
            (by positivity) (by positivity)
        _ = _ := by ring
    rw [hsum, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hN0.le)]
    refine mul_le_mul_of_nonneg_left
      ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm)) (inv_nonneg.mpr hN0.le) |>.trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : ((grid N q.val (rs q)).card : ℝ) ≤ 2 * (N : ℝ) / q.val := by
      have h₁ : ((grid N q.val (rs q)).card : ℝ) ≤ ((N / q.val : ℕ) : ℝ) + 1 := by
        exact_mod_cast card_grid_le N q.val (rs q)
      have h₂ : ((N / q.val : ℕ) : ℝ) ≤ (N : ℝ) / q.val := Nat.cast_div_le
      have h₃ : (1 : ℝ) ≤ (N : ℝ) / q.val :=
        (le_div_iff₀ hq0).mpr (by simpa using (show (q.val : ℝ) ≤ N by exact_mod_cast hqN q))
      rw [mul_div_assoc, two_mul]
      exact h₁.trans (add_le_add h₂ h₃)
    calc
      _ ≤ (N : ℝ)⁻¹ * (2 * (N : ℝ) / q.val * (D₀ * (ν q.val * q.val))) := by gcongr
      _ = _ := by field_simp
  calc
    _ ≤ ∑ q : Label primes, ν q.val * (2 * D₀ * ν q.val) := by
      apply Finset.sum_le_sum
      intro q _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hν.1 q.val q.prop)]
      exact mul_le_mul_of_nonneg_left (hb q) (hν.1 q.val q.prop)
    _ ≤ ∑ q : Label primes, ν q.val * (2 * D₀ * (2 / (primes.card : ℝ))) := by
      gcongr with q _
      · exact hν.1 q.val q.prop
      · exact hνmax q.val q.prop
    _ = _ := by
      have hsumν : ∑ q : Label primes, ν q.val = 1 :=
        (Finset.sum_finset_coe ν primes).trans hν.2
      rw [← Finset.sum_mul, hsumν, one_mul]
      ring

private theorem average_sample_eq {N : ℕ} (f : IntegerSequence) :
    finiteAverage (DenseBoxesSpec.sample N).integers f =
      (N : ℝ)⁻¹ • ∑ i ∈ initialSegment N, f (i : ℤ) := by
  let e : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  have h : (DenseBoxesSpec.sample N).integers = (initialSegment N).map e := by
    ext n
    simp only [DenseBoxesSpec.sample, ShortInterval.integers, Int.floor_zero,
      zero_add, Int.floor_natCast, Finset.mem_Ioc, Finset.mem_map, initialSegment, Finset.mem_Icc]
    constructor
    · intro hn
      exact ⟨n.toNat, ⟨by omega, by omega⟩, Int.toNat_of_nonneg hn.1.le⟩
    · rintro ⟨i, hi, rfl⟩
      change 0 < (i : ℤ) ∧ (i : ℤ) ≤ N
      exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
  have hc : (initialSegment N).card = N := by simp [initialSegment, Nat.card_Icc]
  rw [finiteAverage, Finset.expect_eq_sum_div_card, h, Finset.card_map, hc, Finset.sum_map,
    Algebra.smul_def, div_eq_inv_mul]
  push_cast
  rfl

private theorem norm_row_sum_le
    {primes : Finset ℕ} {N : ℕ} {D₁ : ℝ} (ν : ℕ → ℝ) (rs : Residues primes)
    (a : Rows primes) (hν : ∀ p ∈ primes, 0 ≤ ν p) (hcount : Count N ν rs D₁)
    (ha : ∀ p, OneBoundedOnIntegers (a p)) (i : ℕ) (hi : i ∈ initialSegment N) :
    ‖∑ p : Label primes, rowTerm ν rs a p i‖ ≤ D₁ := by
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (fun p _ => ?_))).trans (hcount i hi)
  have hnonneg : 0 ≤ ν p.val * (p.val : ℝ) * gridIndicator p.val (rs p) i := by
    unfold gridIndicator
    exact mul_nonneg (mul_nonneg (hν p.val p.prop) (Nat.cast_nonneg _)) (by split <;> norm_num)
  rw [rowTerm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  exact mul_le_of_le_one_right hnonneg (ha p _)

/-- Construct the normalized dense input from the averaged, off-diagonal
responses. The quantified tests for the dense input may vary with the residue. -/
private theorem dense_input (fieldIndices : field_indicesStatement)
    {primes : Finset ℕ} {N k : ℕ} {t C η D₀ D₁ : ℝ}
    (ν : ℕ → ℝ) (rs : Residues primes) (Wc : ℕ → ℝ) (a : Rows primes)
    (tests : Set IntegerSequence)
    (hp : ∀ q : Label primes, 0 < q.val) (hqN : ∀ q : Label primes, q.val ≤ N)
    (hW : ClippedWeight N D₀ Wc) (hD₀ : 1 ≤ D₀) (hD₁ : 1 ≤ D₁)
    (hcount : Count N ν rs D₁) (ha : ∀ p, OneBoundedOnIntegers (a p))
    (hT : tests.Nonempty) (hTc : ∀ B ∈ tests, ControlledSpec.IsTestAt.{0,0} k t C B)
    (hν : IsProbabilityWeight primes ν) (hνmax : ∀ q ∈ primes, ν q ≤ 2 / (primes.card : ℝ))
    (hη : 0 < η)
    (hmean : 2 * η + 4 * D₀ / (primes.card : ℝ) ≤
      allResidueMean N ν rs Wc a (fun _ _ => tests)) :
    let f : IntegerSequence := fun n =>
      (D₀ * D₁)⁻¹ • ((Wc n.toNat : ℂ) * ∑ p : Label primes, rowTerm ν rs a p n.toNat)
    (∀ n ∈ (DenseBoxesSpec.sample N).integers, ‖f n‖ ≤ 1) ∧
    ∃ B : ℕ → IntegerSequence,
      (∀ q ∈ primes, OneBoundedOnIntegers (B q) ∧
        ∀ r < q, ∃ A : IntegerSequence,
          ControlledSpec.IsTestAt.{0,0} k t C A ∧
          ∀ m ∈ (DenseBoxesSpec.progression N q r).integers,
            B q ((r : ℤ) + (q : ℤ) * m) = A m) ∧
      η / (D₀ * D₁) ≤ ‖finiteAverage (DenseBoxesSpec.sample N).integers
        (fun n => f n * weightedAverage primes ν (fun q => B q n))‖ := by
  classical
  dsimp only
  have hd : 0 < D₀ * D₁ := by positivity
  refine ⟨?_, ?_⟩
  · intro n hn
    have hn' : n.toNat ∈ initialSegment N := by
      simp only [DenseBoxesSpec.sample, ShortInterval.integers, Int.floor_zero, zero_add,
        Int.floor_natCast, Finset.mem_Ioc] at hn
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hWi := hW n.toNat hn'
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hd.le), norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hWi.1]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul hWi.2 (norm_row_sum_le ν rs a hν.1 hcount ha _ hn')
        (norm_nonneg _) (zero_le_one.trans hD₀)) (inv_nonneg.mpr hd.le)).trans_eq
          (inv_mul_cancel₀ hd.ne')
  obtain ⟨A, hA, hphase⟩ :=
    phase_averaged_response ν rs Wc a (fun _ _ => tests) hν (fun _ _ => hT)
      (fun _ _ => hTc) hη
  let B (q : ℕ) : IntegerSequence :=
    if hq : q ∈ primes then residueField q (hp ⟨q, hq⟩) (A ⟨q, hq⟩) else 0
  have hB (q : Label primes) : B q.val = residueField q.val (hp q) (A q) := by
    simp only [B, dite_eq_left q.prop]
  have hA₁ q r : OneBoundedOnIntegers (A q r) := Controlled.test_oneBounded _ _ _ _ _ (hA q r)
  refine ⟨B, ?_, ?_⟩
  · intro q hq
    rw [show B q = _ from hB ⟨q, hq⟩]
    refine ⟨fun n => hA₁ _ _ _, ?_⟩
    intro r _
    obtain ⟨a, ha, he⟩ := residueField_controlled (r := r) (hp ⟨q, hq⟩) (A ⟨q, hq⟩) (hA ⟨q, hq⟩)
    exact ⟨a, ha, fun m _ => he m⟩
  let L : ℂ := (N : ℝ)⁻¹ • ∑ i ∈ initialSegment N,
    (Wc i : ℂ) * (∑ p : Label primes, rowTerm ν rs a p i) *
      (∑ q : Label primes, ν q.val • residueField q.val (hp q) (A q) i)
  let R : ℂ := ∑ q : Label primes, ν q.val • ((q.val : ℝ)⁻¹ •
    ∑ r : Fin q.val, response N ν rs Wc a q r (fun m => conjugate (A q r m)))
  have hcost : ‖L - R‖ ≤ 4 * D₀ / (primes.card : ℝ) :=
    restore_label_bound fieldIndices ν rs Wc a hp hqN hW (zero_le_one.trans hD₀) ha A hA₁ hν hνmax
  have hL : η ≤ ‖L‖ := by
    have hR : allResidueMean N ν rs Wc a (fun _ _ => tests) - η ≤ R.re := hphase
    have hre := Complex.re_le_norm (R - L)
    rw [norm_sub_rev, Complex.sub_re] at hre
    let cost := 4 * D₀ / (primes.card : ℝ)
    change 2 * η + cost ≤ _ at hmean
    change ‖L - R‖ ≤ cost at hcost
    exact le_trans (by linarith only [hmean, hR, hre, hcost]) (Complex.re_le_norm L)
  have hf : finiteAverage (DenseBoxesSpec.sample N).integers
      (fun n => ((D₀ * D₁)⁻¹ • ((Wc n.toNat : ℂ) *
        ∑ p : Label primes, rowTerm ν rs a p n.toNat)) *
        weightedAverage primes ν (fun q => B q n)) = (D₀ * D₁)⁻¹ • L := by
    rw [average_sample_eq]
    dsimp only [L]
    rw [← smul_comm]
    congr 1
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Int.toNat_natCast, smul_mul_assoc, weightedAverage,
      ← Finset.sum_finset_coe (fun q => ν q • B q i) primes, hB]
    rfl
  rw [hf, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hd.le),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hL (inv_nonneg.mpr hd.le)

/-- The consecutive index in the virtual grid differs from the original
division index by a translation depending only on the location and label. -/

private theorem norm_average_le (I : ShortInterval) (hI : 0 ≤ I.length)
    (f : IntegerSequence) (W : ℤ → ℝ) (B : ℤ → ℝ)
    (h : ∀ n ∈ I.integers, ‖(W n : ℂ) * f n‖ ≤ B n) :
    ‖I.average f W‖ ≤ (∑ n ∈ I.integers, B n) / I.length := by
  unfold ShortInterval.average
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hI]
  exact div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum h)) hI

/-- The diagonal of the source's two-grid form uses the interval divided by
p². This bound also applies when that interval has fewer than one integer in
expectation. -/
private theorem actual_diagonal_bound
    (I : ShortInterval) (hI : 0 ≤ I.length) (primes : Finset ℕ) (ν : ℕ → ℝ)
    (a b : PairingSpec.GridArray) (W : ℤ → ℝ) (hW : ∀ n, 0 ≤ W n)
    (ha : ∀ p ∈ primes, OneBoundedOnIntegers (a p))
    (hb : ∀ p ∈ primes, OneBoundedOnIntegers (b p)) :
    ‖∑ p ∈ primes, (ν p : ℂ) ^ 2 * (I.divide ((p : ℝ) ^ 2)).average
      (fun m => a p ((p : ℤ) * m) * conjugate (b p ((p : ℤ) * m))) W‖ ≤
      ∑ p ∈ primes, (ν p) ^ 2 *
        ((∑ m ∈ (I.divide ((p : ℝ) ^ 2)).integers, W m) / (I.divide ((p : ℝ) ^ 2)).length) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine mul_le_mul_of_nonneg_left
    (norm_average_le _ (div_nonneg hI (sq_nonneg _)) _ _ _ (fun m _ => ?_)) (sq_nonneg _)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW m)]
  refine mul_le_of_le_one_right (hW m) ?_
  rw [norm_mul, conjugate, norm_star]
  exact (mul_le_mul (ha p hp _) (hb p hp _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem offDiagonal_sum
    {primes : Finset ℕ} {N : ℕ} (ν : ℕ → ℝ) (rs : Residues primes)
    (W : ℕ → ℝ) (a b : Rows primes) :
    offDiagonal N ν rs W a b =
      (N : ℝ)⁻¹ • ∑ i ∈ initialSegment N, (W i : ℂ) *
        ∑ q : Label primes, ∑ p ∈ Finset.univ.erase q,
          rowTerm ν rs a p i * conjugate (rowTerm ν rs b q i) := by
  classical
  unfold offDiagonal response
  conv_lhs =>
    enter [2, q]
    rw [grid, Finset.sum_filter]
  simp only [Complex.real_smul, Finset.mul_sum, div_eq_mul_inv]
  rw [Finset.sum_comm (s := Finset.univ) (t := initialSegment N)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : (i - 1) % q.val = (rs q).val
  · simp only [ite_eq_left hq, rowTerm, gridIndicator, mul_one, Complex.real_smul,
      Finset.mul_sum,  conjugate, star_mul]
    apply Finset.sum_congr rfl
    intro p _
    push_cast
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_natCast]
    ring
  · simp [hq, rowTerm, gridIndicator, conjugate]


private theorem offDiagonal_location (rowTranslate : rowTerm_translateStatement)
    (windowAt : windowEmbedding_applyStatement) (windowMap : window_mapStatement)
    (I : ShortInterval) (primes : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (a b : PairingSpec.GridArray) (hp : ∀ p : Label primes, 0 < p.val)
    (hN : 0 < I.integers.card) (hV : 0 < I.length) :
    ((I.integers.card : ℂ) / I.length) * offDiagonal I.integers.card ν
      (locationResidues I hp) (fun i => W (⌊I.v⌋ + (i : ℤ)))
      (locationRows I hp a) (locationRows I hp b) =
    I.average (fun n =>
      ∑ q : Label primes, ∑ p ∈ Finset.univ.erase q,
        (ν p.val • PairingSpec.gridComponent p.val (a p.val) n) *
          conjugate (ν q.val • PairingSpec.gridComponent q.val (b q.val) n)) W := by
  classical
  rw [offDiagonal_sum]
  unfold ShortInterval.average
  conv_rhs =>
    arg 1
    rw [windowMap I, Finset.sum_map]
  have hnz : (I.integers.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hvz : (I.length : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV.ne'
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  field_simp
  apply Finset.sum_congr rfl
  intro i hi
  have h₁ := Finset.mem_Icc.mp hi |>.1
  simp only [show ∀ p : Label primes,
      rowTerm ν (locationResidues I hp) (locationRows I hp a) p i =
        ν p.val • PairingSpec.gridComponent p.val (a p.val) (⌊I.v⌋ + i) from
          fun p => rowTranslate ν a ⌊I.v⌋ hp p i h₁,
    show ∀ p : Label primes,
      rowTerm ν (locationResidues I hp) (locationRows I hp b) p i =
        ν p.val • PairingSpec.gridComponent p.val (b p.val) (⌊I.v⌋ + i) from
          fun p => rowTranslate ν b ⌊I.v⌋ hp p i h₁,
    Complex.real_smul, windowAt I i]

/-- Splitting an ordered sum over unequal labels leaves its value unchanged
when changing the order of summation. -/
private theorem sum_distinct_flip (s : Finset ℕ) (f : ℕ → ℕ → ℂ) :
    (∑ q ∈ s, ∑ p ∈ s.erase q, f p q) = ∑ p ∈ s, ∑ q ∈ s.erase p, f p q := by
  classical
  have he (q : ℕ) (g : ℕ → ℂ) :
      (∑ p ∈ s.erase q, g p) = ∑ p ∈ s, if p ≠ q then g p else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext x
    simp [and_comm]
  simp only [he]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by simp [ne_comm]))

private theorem pairing_split_in_location (rowTranslate : rowTerm_translateStatement)
    (windowAt : windowEmbedding_applyStatement) (windowMap : window_mapStatement)
    (I : ShortInterval) (primes : Finset ℕ) (ν : ℕ → ℝ)
    (W : ℤ → ℝ) (a b : PairingSpec.GridArray) (hp : ∀ p ∈ primes, p.Prime)
    (hW : ∀ p ∈ primes, ∀ m, W ((p : ℤ) * m) = W m)
    (hN : 0 < I.integers.card) (hV : 0 < I.length) :
    let hpos := fun p : Label primes => (hp p.val p.prop).pos
    PairingSpec.twoGrid I primes ν W a b =
      ((I.integers.card : ℂ) / I.length) * offDiagonal I.integers.card ν
        (locationResidues I hpos) (fun i => W (⌊I.v⌋ + (i : ℤ)))
        (locationRows I hpos a) (locationRows I hpos b) +
      ∑ p ∈ primes, (ν p : ℂ) ^ 2 * (I.divide ((p : ℝ) ^ 2)).average
        (fun m => a p ((p : ℤ) * m) * conjugate (b p ((p : ℤ) * m))) W := by
  classical
  dsimp only
  rw [Pairing.two_grid_split I primes ν W a b hp hW,
    offDiagonal_location rowTranslate windowAt windowMap I primes ν W a b _ hN hV]
  congr 1
  have hf (n : ℤ) :
      (∑ q : Label primes, ∑ p ∈ Finset.univ.erase q,
        (ν p.val • PairingSpec.gridComponent p.val (a p.val) n) *
          conjugate (ν q.val • PairingSpec.gridComponent q.val (b q.val) n)) =
      ∑ p ∈ primes, ∑ q ∈ primes.erase p,
        ((ν p : ℂ) * (ν q : ℂ)) *
          (PairingSpec.gridComponent p (a p) n * conjugate (PairingSpec.gridComponent q (b q) n)) := by
    let f (p q : ℕ) :=
      (ν p • PairingSpec.gridComponent p (a p) n) *
        conjugate (ν q • PairingSpec.gridComponent q (b q) n)
    have he (q : Label primes) :
        (∑ p ∈ Finset.univ.erase q, f p.val q.val) = ∑ p ∈ primes.erase q.val, f p q.val := by
      have hp' : (Finset.univ.erase q).map ⟨Subtype.val, Subtype.val_injective⟩ =
          primes.erase q.val := by
        ext p
        simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨p, hpq, rfl⟩
          exact ⟨fun e => hpq (Subtype.ext e), p.prop⟩
        · rintro ⟨hpq, hps⟩
          exact ⟨⟨p, hps⟩, fun e => hpq (congrArg Subtype.val e), rfl⟩
      rw [← hp', Finset.sum_map]
      rfl
    change (∑ q : Label primes, ∑ p ∈ Finset.univ.erase q, f p.val q.val) = _
    simp only [he]
    refine (Finset.sum_finset_coe (fun q => ∑ p ∈ primes.erase q, f p q) primes).trans ?_
    rw [sum_distinct_flip]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    simp only [f, Complex.real_smul, conjugate, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  simp only [ShortInterval.average, hf, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm (s := I.integers)]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm (s := I.integers)]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro n _
  ring


private theorem controlled_family_collapse
    {k m : ℕ} {t C : ℝ} {B : IntegerSequence}
    (hC : 0 ≤ C) (ht : (max 1 m : ℕ) ≤ t)
    (h : ControlledSpec.IsTestAt.{0,0} k t C B ∨
      ∃ f : Fin m → IntegerSequence,
        (∀ j, ControlledSpec.IsTestAt.{0,0} k t C (f j)) ∧ ∀ n, B n = ∏ j, f j n) :
    ControlledSpec.IsTestAt.{0,0} k t (C + 1) B := by
  have ht₁ : 1 ≤ t := (show (1 : ℝ) ≤ (max 1 m : ℕ) by exact_mod_cast (le_max_left 1 m)).trans ht
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  rcases h with hB | ⟨f, hf, heq⟩
  · exact Controlled.test_exponent_increase _ _ _ _ _ ht₁ (le_add_of_nonneg_right zero_le_one) hB
  · have he : 1 ≤ Real.exp (t ^ C) := Real.one_le_exp (Real.rpow_nonneg ht₀.le _)
    obtain ⟨N, j, hj, X, d, V, F, hd, hM, hL, hF⟩ :=
      Net.test_product k m (t ^ C) (Real.exp (t ^ C)) (Real.exp (t ^ C)) f
        (Real.rpow_nonneg ht₀.le _) he he hf
    have hd' : (d : ℝ) ≤ t ^ (C + 1) := by
      rw [Real.rpow_add ht₀, Real.rpow_one, mul_comm]
      exact hd.trans (mul_le_mul_of_nonneg_right
        ((show (m : ℝ) ≤ (max 1 m : ℕ) by exact_mod_cast le_max_right 1 m).trans ht)
        (Real.rpow_nonneg ht₀.le _))
    have hM' : Real.exp (t ^ C) ≤ Real.exp (t ^ (C + 1)) :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht₁ (le_add_of_nonneg_right zero_le_one))
    have hL' : ((max 1 m : ℕ) : ℝ) * Real.exp (t ^ C) ≤ Real.exp (t ^ (C + 1)) := by
      have hpos : (0 : ℝ) < (max 1 m : ℕ) := by positivity
      have hlog : Real.log ((max 1 m : ℕ) : ℝ) ≤ t - 1 :=
        (Real.log_le_sub_one_of_pos hpos).trans (sub_le_sub_right ht _)
      rw [← Real.exp_log hpos, ← Real.exp_add, Real.rpow_add ht₀, Real.rpow_one, Real.exp_le_exp]
      nlinarith [mul_nonneg (sub_nonneg.mpr (Real.one_le_rpow ht₁ hC)) (sub_nonneg.mpr ht₁)]
    rw [funext heq]
    exact ⟨N, j, hj, X, d, V, F, hd', (fun x y z => by
      obtain ⟨q, hq, h⟩ := hM x y z
      exact ⟨q, hq, h.trans hM'⟩), hL.trans hL', hF⟩

/-- The all-residues conclusion can be used uniformly over the functions and
length at each scale by taking the filter on all admissible instances. -/
private theorem uniform_all_residues.{w}
    (allResidues : AllResiduesSpec.allResiduesStatement.{w,0,0}) (k : ℕ) :
    ∃ D : ℕ, ∀ {ι : Type w} (l : Filter ι) (t h P X : ι → ℝ)
      (primes : ι → Finset ℕ) (ν : ι → ℕ → ℝ) (J j : ℕ) (c d C : ℝ),
      QuantSpec.LocalScale l t h P X primes ν →
      1 ≤ j → j ≤ J → 0 < c → c ≤ d → 0 < C →
      ∃ F : ℝ, 0 < F ∧ ∀ᶠ i in l,
        ∀ (N : ℕ) (f : IntegerSequence) (B : ℕ → IntegerSequence),
          c * (h i * P i ^ j) ≤ (N : ℝ) →
          (N : ℝ) ≤ d * (h i * P i ^ j) →
          (∀ n ∈ (DenseBoxesSpec.sample N).integers, ‖f n‖ ≤ 1) →
          (∀ q ∈ primes i, OneBoundedOnIntegers (B q) ∧
            ∀ r < q, ∃ a : IntegerSequence, ControlledSpec.IsTestAt.{0,0} k (t i) C a ∧
              ∀ m ∈ (DenseBoxesSpec.progression N q r).integers,
                B q ((r : ℤ) + (q : ℤ) * m) = a m) →
          (Real.exp (t i ^ C))⁻¹ ≤
            ‖finiteAverage (DenseBoxesSpec.sample N).integers
              (fun n => f n * weightedAverage (primes i) (ν i) (fun q => B q n))‖ →
          ∃ G : IntegerSequence, ControlledSpec.IsTestAt.{0,0} D (t i) F G ∧
            (Real.exp (t i ^ F))⁻¹ ≤
              ‖finiteAverage (DenseBoxesSpec.sample N).integers
                (fun n => f n * conjugate (G n))‖ := by
  obtain ⟨D, hD⟩ := allResidues k
  refine ⟨D, ?_⟩
  intro ι l t h P X primes ν J j c d C hs hj hJ hc hcd hC
  let U := ι × ℕ × IntegerSequence × (ℕ → IntegerSequence)
  let base : U → ι := Prod.fst
  let sampleSize : U → ℕ := fun x => x.2.1
  let input : U → IntegerSequence := fun x => x.2.2.1
  let tests : U → ℕ → IntegerSequence := fun x => x.2.2.2
  let admissible : Set U := {x |
    c * (h (base x) * P (base x) ^ j) ≤ (sampleSize x : ℝ) ∧
    (sampleSize x : ℝ) ≤ d * (h (base x) * P (base x) ^ j) ∧
    (∀ n ∈ (DenseBoxesSpec.sample (sampleSize x)).integers, ‖input x n‖ ≤ 1) ∧
    (∀ q ∈ primes (base x), OneBoundedOnIntegers (tests x q) ∧
      ∀ r < q, ∃ a : IntegerSequence, ControlledSpec.IsTestAt.{0,0} k (t (base x)) C a ∧
        ∀ m ∈ (DenseBoxesSpec.progression (sampleSize x) q r).integers,
          tests x q ((r : ℤ) + (q : ℤ) * m) = a m) ∧
    (Real.exp (t (base x) ^ C))⁻¹ ≤
      ‖finiteAverage (DenseBoxesSpec.sample (sampleSize x)).integers
        (fun n => input x n * weightedAverage (primes (base x)) (ν (base x))
          (fun q => tests x q n))‖}
  let g : Filter U := comap base l ⊓ 𝓟 admissible
  have hg : Tendsto base g l := Filter.map_le_iff_le_comap.mpr inf_le_left
  have had : ∀ᶠ x in g, x ∈ admissible := (show g ≤ 𝓟 admissible from inf_le_right) (by simp)
  have hscale : QuantSpec.LocalScale g (t ∘ base) (h ∘ base) (P ∘ base)
      (X ∘ base) (primes ∘ base) (ν ∘ base) := by
    obtain ⟨⟨ht, hp, hh, K, hK, hlog⟩, C₀, hC₀, hband⟩ := hs
    exact ⟨⟨ht.comp hg, hg.eventually hp, hh.comp hg, K, hK, hg.eventually hlog⟩,
      C₀, hC₀, hg.eventually hband⟩
  have hdense : DenseBoxesSpec.hypotheses.{w,0,0} g (t ∘ base) (h ∘ base)
      (P ∘ base) (X ∘ base) sampleSize (primes ∘ base) (ν ∘ base) k J j input tests := by
    exact ⟨hscale, hj, hJ, ⟨c, d, hc, hcd, had.mono fun x hx => ⟨hx.1, hx.2.1⟩⟩,
      C, hC, had.mono fun x hx => hx.2.2⟩
  obtain ⟨F, hF, he⟩ := hD g (t ∘ base) (h ∘ base) (P ∘ base) (X ∘ base)
    sampleSize (primes ∘ base) (ν ∘ base) J j input tests hdense
  refine ⟨F, hF, ?_⟩
  filter_upwards [eventually_comap.mp (eventually_inf_principal.mp he)] with i hi
  intro N f B hN hN' hf hB hcorr
  exact hi (i, N, f, B) rfl ⟨hN, hN', hf, hB, hcorr⟩
/-- Detection in the clipped integer window once sampling has furnished the
all-residue response lower bound. The exponent is uniform over all inputs
admitted by the scale and bounds. -/
private theorem detect_in_clipped_window.{w} (fieldIndices : field_indicesStatement)
    (allResidues : AllResiduesSpec.allResiduesStatement.{w,0,0}) (k : ℕ) :
    ∃ D : ℕ, ∀ {ι : Type w} (l : Filter ι) (t h P X : ι → ℝ)
      (primes : ι → Finset ℕ) (ν : ι → ℕ → ℝ) (J : ℕ) (c d C : ℝ),
      QuantSpec.LocalScale l t h P X primes ν →
      0 < c → c ≤ d → 0 < C →
      ∃ F : ℝ, 0 < F ∧ ∀ᶠ i in l,
        ∀ j : ℕ, 1 ≤ j → j ≤ J →
        ∀ (N : ℕ) (rs : Residues (primes i)) (Wc : ℕ → ℝ) (a : Rows (primes i))
          (tests : Set IntegerSequence) (D₀ D₁ η : ℝ),
          c * (h i * P i ^ j) ≤ (N : ℝ) → (N : ℝ) ≤ d * (h i * P i ^ j) →
          (∀ q : Label (primes i), q.val ≤ N) →
          1 ≤ D₀ → 1 ≤ D₁ → 0 < η → ClippedWeight N D₀ Wc → Count N (ν i) rs D₁ →
          (∀ p, OneBoundedOnIntegers (a p)) →
          tests.Nonempty → (∀ B ∈ tests, ControlledSpec.IsTestAt.{0,0} k (t i) C B) →
          (Real.exp (t i ^ C))⁻¹ ≤ η / (D₀ * D₁) →
          2 * η + 4 * D₀ / ((primes i).card : ℝ) ≤
            allResidueMean N (ν i) rs Wc a (fun _ _ => tests) →
          ∃ G : IntegerSequence, ControlledSpec.IsTestAt.{0,0} D (t i) F G ∧
            (Real.exp (t i ^ F))⁻¹ ≤ ‖finiteAverage (DenseBoxesSpec.sample N).integers
              (fun n => ((Wc n.toNat : ℂ) * ∑ p : Label (primes i), rowTerm (ν i) rs a p n.toNat) *
                conjugate (G n))‖ := by
  obtain ⟨D, hD⟩ := uniform_all_residues allResidues k
  refine ⟨D, ?_⟩
  intro ι l t h P X primes ν J c d C hs hc hcd hC
  classical
  let levels := initialSegment J
  choose F hF htest using fun j : levels =>
    hD l t h P X primes ν J j.val c d C hs (Finset.mem_Icc.mp j.prop).1
      (Finset.mem_Icc.mp j.prop).2 hc hcd hC
  let bound := 1 + ∑ j : levels, F j
  have hbound (j : levels) : F j ≤ bound := by
    have hs := Finset.single_le_sum (f := F) (fun k _ => (hF k).le) (Finset.mem_univ j)
    exact hs.trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨bound, add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun j _ => (hF j).le), ?_⟩
  obtain ⟨_, _, hband⟩ := hs.2
  filter_upwards [Filter.eventually_all.2 htest, hband, hs.1.1.eventually_ge_atTop 1]
    with i htest hband ht
  intro j hj hJ N rs Wc a tests D₀ D₁ η hN hN' hqN hD₀ hD₁ hη hW hcount ha hT hTc hcorr hmean
  let level : levels := ⟨j, Finset.mem_Icc.mpr ⟨hj, hJ⟩⟩
  let T : IntegerSequence := fun n =>
    (Wc n.toNat : ℂ) * ∑ p : Label (primes i), rowTerm (ν i) rs a p n.toNat
  have hband := hband.2.2.1
  have hp (q : Label (primes i)) : 0 < q.val := (hband.2 _ q.prop).1.pos
  have hm (q : ℕ) (hq : q ∈ primes i) : ν i q ≤ 2 / ((primes i).card : ℝ) :=
    (hband.2 q hq).2.2.2.2
  obtain ⟨hf, B, hB, hlow⟩ :=
    dense_input fieldIndices (ν i) rs Wc a tests hp hqN hW hD₀ hD₁ hcount ha hT hTc hband.1 hm hη hmean
  obtain ⟨G, hG, hcor⟩ :=
    htest level N (fun n => (D₀ * D₁)⁻¹ • T n) B hN hN' hf hB (hcorr.trans hlow)
  have hexp : (Real.exp (t i ^ bound))⁻¹ ≤ (Real.exp (t i ^ F level))⁻¹ :=
    inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht (hbound level)))
  refine ⟨G, Controlled.test_exponent_increase _ _ _ _ _ ht (hbound level) hG,
    hexp.trans (hcor.trans ?_)⟩
  simp only [average_sample_eq, smul_mul_assoc, ← Finset.smul_sum]
  rw [smul_comm ((N : ℝ)⁻¹) ((D₀ * D₁)⁻¹), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (D₀ * D₁)⁻¹)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hD₀ hD₁))

section ArrayInputs

open CrossDetectionSpec PairingSpec Classical

private theorem cross_array_extension
    (I : ShortInterval) (s : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ)
    (x y : GridArray) (hp : ∀ p ∈ s, p.Prime)
    (da db fa fb : ℕ) (t Ca Cb K : ℝ)
    (hx : IsGridArrayAt I s da fa t Ca K x) (hy : IsGridArrayAt I s db fb t Cb K y) :
    ∃ x' y' : GridArray,
      (∀ p ∈ s, x' p ∈ {a | ControlledSpec.IsTestAt.{0,0} da t Ca a ∨
        ∃ f : Fin fa → IntegerSequence,
          (∀ j, ControlledSpec.IsTestAt.{0,0} da t Ca (f j)) ∧ ∀ n, a n = ∏ j, f j n}) ∧
      (∀ p ∈ s, y' p ∈ {a | ControlledSpec.IsTestAt.{0,0} db t Cb a ∨
        ∃ f : Fin fb → IntegerSequence,
          (∀ j, ControlledSpec.IsTestAt.{0,0} db t Cb (f j)) ∧ ∀ n, a n = ∏ j, f j n}) ∧
      twoGrid I s ν W x y = (K : ℂ) ^ 2 * twoGrid I s ν W x' y' ∧
      ∀ U G, oneGrid I s ν U x G = (K : ℂ) * oneGrid I s ν U x' G := by
  let x' (p : ℕ) : IntegerSequence := if h : p ∈ s then Classical.choose (hx p h) else 0
  let y' (p : ℕ) : IntegerSequence := if h : p ∈ s then Classical.choose (hy p h) else 0
  have hxp (p : ℕ) (hp : p ∈ s) :
      ∀ m ∈ (I.divide p).integers, x p m = (K : ℂ) * x' p m := by
    simpa only [x', dite_eq_left hp] using (Classical.choose_spec (hx p hp)).2
  have hyp (p : ℕ) (hp : p ∈ s) :
      ∀ m ∈ (I.divide p).integers, y p m = (K : ℂ) * y' p m := by
    simpa only [y', dite_eq_left hp] using (Classical.choose_spec (hy p hp)).2
  have hdiv (p q : ℕ) (hp' : p ∈ s) (hq' : q ∈ s) (m : ℤ)
      (hm : m ∈ (I.divide ((p : ℝ) * q)).integers) :
      ((q : ℤ) * m) ∈ (I.divide p).integers := by
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast (hp p hp').pos
    have hq₀ : (0 : ℝ) < q := by exact_mod_cast (hp q hq').pos
    rw [LocalUniformity.mem_integers, LocalUniformity.mem_divide I _ _ (mul_pos hp₀ hq₀)] at hm
    rw [LocalUniformity.mem_integers, LocalUniformity.mem_divide I _ _ hp₀]
    push_cast
    convert hm using 1; ring
  refine ⟨x', y', ?_, ?_, ?_, ?_⟩
  · intro p hp'
    simpa only [Set.mem_ofPred_eq, x', dite_eq_left hp'] using (Classical.choose_spec (hx p hp')).1
  · intro p hp'
    simpa only [Set.mem_ofPred_eq, y', dite_eq_left hp'] using (Classical.choose_spec (hy p hp')).1
  · unfold twoGrid weightedAverage
    simp only [Complex.real_smul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp'
    apply Finset.sum_congr rfl
    intro q hq'
    unfold twoGridTerm ShortInterval.average
    have he : (∑ m ∈ (I.divide ((p : ℝ) * q)).integers,
        (W m : ℂ) * (x p ((q : ℤ) * m) * conjugate (y q ((p : ℤ) * m)))) =
        (K : ℂ) ^ 2 * (∑ m ∈ (I.divide ((p : ℝ) * q)).integers,
          (W m : ℂ) * (x' p ((q : ℤ) * m) * conjugate (y' q ((p : ℤ) * m)))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [hxp p hp' _ (hdiv p q hp' hq' m hm), hyp q hq' _ (hdiv q p hq' hp' m (by rwa [mul_comm]))]
      simp only [conjugate, star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    rw [he]
    ring
  · intro U G
    simp only [oneGrid, weightedAverage, Complex.real_smul, Finset.mul_sum, ShortInterval.average]
    apply Finset.sum_congr rfl
    intro p hp'
    have he : (∑ n ∈ (I.divide p).integers, (U n : ℂ) * (x p n * conjugate (G ((p : ℤ) * n)))) =
        (K : ℂ) * (∑ n ∈ (I.divide p).integers, (U n : ℂ) * (x' p n * conjugate (G ((p : ℤ) * n)))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      rw [hxp p hp' n hn]
      ring
    rw [he]
    ring

end ArrayInputs

private theorem one_grid_from_window (rowTranslate : rowTerm_translateStatement)
    (windowAt : windowEmbedding_applyStatement) (windowMap : window_mapStatement)
    (I : ShortInterval) (primes : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ) (Wc : ℕ → ℝ)
    (a : PairingSpec.GridArray) (G : IntegerSequence)
    (hprime : ∀ p ∈ primes, p.Prime)
    (hW : ∀ p ∈ primes, ∀ m, W ((p : ℤ) * m) = W m)
    (hclip : ∀ i ∈ initialSegment I.integers.card, Wc i = W (windowEmbedding I i))
    (hN : 0 < I.integers.card) (hV : 0 < I.length) :
    let hp := fun q : Label primes => (hprime q.val q.prop).pos
    PairingSpec.oneGrid I primes ν W a (ControlledSpec.translate (-⌊I.v⌋) G) =
      ((I.integers.card : ℂ) / I.length) *
        finiteAverage (DenseBoxesSpec.sample I.integers.card).integers
          (fun n => ((Wc n.toNat : ℂ) * ∑ p : Label primes,
            rowTerm ν (locationResidues I hp) (locationRows I hp a) p n.toNat) *
            conjugate (G n)) := by
  classical
  dsimp only
  rw [Pairing.one_grid_transport _ _ _ _ _ _ hprime hW, average_sample_eq]
  unfold ShortInterval.average
  conv_lhs =>
    arg 1
    rw [windowMap I, Finset.sum_map]
  simp only [Int.toNat_natCast, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  have hnz : (I.integers.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hvz : (I.length : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hV.ne'
  field_simp
  apply Finset.sum_congr rfl
  intro i hi
  have ht : PairingSpec.transport primes ν a (windowEmbedding I i) =
      ∑ p : Label primes, rowTerm ν
        (locationResidues I (fun q => (hprime q.val q.prop).pos))
        (locationRows I (fun q => (hprime q.val q.prop).pos) a) p i := by
    unfold PairingSpec.transport weightedAverage
    rw [← Finset.sum_finset_coe (fun p => ν p • PairingSpec.gridComponent p (a p)
      (windowEmbedding I i)) primes, windowAt I i]
    exact Finset.sum_congr rfl fun p _ =>
      (rowTranslate ν a ⌊I.v⌋ (fun q => (hprime q.val q.prop).pos) p i
        (Finset.mem_Icc.mp hi).1).symm
  rw [ht, hclip i hi, ControlledSpec.translate, windowAt I i]
  rw [show ⌊I.v⌋ + (i : ℤ) + -⌊I.v⌋ = i by omega, mul_assoc]

/-- The true repeated-prime term is charged before passing to the clipped
off-diagonal form with integer-count normalization. -/
private theorem sample_from_two_grid (rowTranslate : rowTerm_translateStatement)
    (windowAt : windowEmbedding_applyStatement) (windowMap : window_mapStatement)
    (I : ShortInterval) (primes : Finset ℕ) (ν : ℕ → ℝ) (W : ℤ → ℝ) (Wc : ℕ → ℝ)
    (a b : PairingSpec.GridArray) (hp : ∀ p ∈ primes, p.Prime)
    (hW : ∀ p ∈ primes, ∀ m, W ((p : ℤ) * m) = W m)
    (hWpos : ∀ n, 0 ≤ W n)
    (hN : 0 < I.integers.card) (hV : 0 < I.length)
    (hNV : (I.integers.card : ℝ) / I.length ≤ 2)
    (hclip : ∀ i ∈ initialSegment I.integers.card, Wc i = W (windowEmbedding I i))
    (ha : ∀ p ∈ primes, OneBoundedOnIntegers (a p))
    (hb : ∀ p ∈ primes, OneBoundedOnIntegers (b p))
    (ρ : ℝ) (hlarge : ρ ≤ ‖PairingSpec.twoGrid I primes ν W a b‖)
    (hdiag : (∑ p ∈ primes, (ν p) ^ 2 *
      ((∑ m ∈ (I.divide ((p : ℝ) ^ 2)).integers, W m) /
        (I.divide ((p : ℝ) ^ 2)).length)) ≤ ρ / 4) :
    let hpos := fun p : Label primes => (hp p.val p.prop).pos
    ρ / 4 ≤ ‖offDiagonal I.integers.card ν (locationResidues I hpos)
      Wc (locationRows I hpos a) (locationRows I hpos b)‖ := by
  let hpos := fun p : Label primes => (hp p.val p.prop).pos
  let rs := locationResidues I hpos
  let ar := locationRows I hpos a
  let br := locationRows I hpos b
  let F := offDiagonal I.integers.card ν rs Wc ar br
  let diag : ℂ := ∑ p ∈ primes, (ν p : ℂ) ^ 2 * (I.divide ((p : ℝ) ^ 2)).average
    (fun m => a p ((p : ℤ) * m) * conjugate (b p ((p : ℤ) * m))) W
  have hWc : offDiagonal I.integers.card ν rs (fun i => W (⌊I.v⌋ + (i : ℤ))) ar br = F := by
    dsimp only [F]
    rw [offDiagonal_sum, offDiagonal_sum]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [hclip i hi, windowAt I i]
  let rate : ℝ := (I.integers.card : ℝ) / I.length
  have hrate : (I.integers.card : ℂ) / I.length = (rate : ℂ) := by
    simp only [rate, Complex.ofReal_div, Complex.ofReal_natCast]
  have hsplit := pairing_split_in_location rowTranslate windowAt windowMap I
    primes ν W a b hp hW hN hV
  dsimp only at hsplit
  rw [hrate] at hsplit
  change PairingSpec.twoGrid I primes ν W a b =
    (rate : ℂ) * offDiagonal I.integers.card ν rs
      (fun i => W (⌊I.v⌋ + (i : ℤ))) ar br + diag at hsplit
  rw [hWc] at hsplit
  have hnorm := norm_add_le ((rate : ℂ) * F) diag
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hV.le : 0 ≤ rate)] at hnorm
  change ‖(rate : ℂ) * F + diag‖ ≤ rate * ‖F‖ + ‖diag‖ at hnorm
  have hdiag' : ‖diag‖ ≤ ρ / 4 :=
    (actual_diagonal_bound I hV.le primes ν a b W hWpos ha hb).trans hdiag
  rw [hsplit] at hlarge
  have hr := mul_le_mul_of_nonneg_right (show rate ≤ 2 from hNV) (norm_nonneg F)
  have hlower := hlarge.trans (hnorm.trans (add_le_add hr hdiag'))
  change ρ / 4 ≤ ‖F‖
  linarith only [hlower, norm_nonneg F]

private abbrev threshold (t A : ℝ) : ℝ := Real.exp (-(t ^ A))

private theorem threshold_absorb {ι : Type*} {l : Filter ι} {t : ι → ℝ}
    (ht : Tendsto t l atTop) {A : ℝ} (hA : 0 ≤ A) (K : ℝ) :
    ∀ᶠ i in l, K * threshold (t i) (A + 1) ≤ threshold (t i) A := by
  filter_upwards [ht.eventually_ge_atTop (max 1 K)] with i hi
  have ht₁ : 1 ≤ t i := (le_max_left _ _).trans hi
  have hpow := Real.one_le_rpow ht₁ hA
  have hdiff : t i - 1 ≤ t i ^ (A + 1) - t i ^ A := by
    rw [Real.rpow_add (zero_lt_one.trans_le ht₁), Real.rpow_one]
    nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr ht₁)]
  have hK : K ≤ Real.exp (t i ^ (A + 1) - t i ^ A) := calc
    K ≤ t i := (le_max_right _ _).trans hi
    _ ≤ Real.exp (t i - 1) := by linarith [Real.add_one_le_exp (t i - 1)]
    _ ≤ _ := Real.exp_le_exp.mpr hdiff
  calc
    _ ≤ Real.exp (t i ^ (A + 1) - t i ^ A) * threshold (t i) (A + 1) :=
      mul_le_mul_of_nonneg_right hK (Real.exp_nonneg _)
    _ = _ := by rw [threshold, ← Real.exp_add]; congr 1; ring

private theorem normalized_threshold {t A F C D₀ D₁ : ℝ}
    (ht : 11 ≤ t) (hA : 0 ≤ A) (hC : max A F + 1 ≤ C)
    (hcut : CutoffBounds D₀ D₁ (Real.exp (t ^ F))) :
    (Real.exp (t ^ C))⁻¹ ≤ (threshold t A / 8) / (D₀ * D₁) := by
  let S := max A F
  have ht₁ : 1 ≤ t := by linarith
  have hS : 0 ≤ S := hA.trans (le_max_left _ _)
  have hcutprod : D₀ * D₁ ≤ Real.exp (t ^ F + t ^ F) := by
    rw [Real.exp_add]
    exact mul_le_mul hcut.2.1 hcut.2.2.2
      (zero_le_one.trans hcut.2.2.1) (Real.exp_nonneg _)
  have htS := Real.one_le_rpow ht₁ hS
  have hbudget : 8 + t ^ F + t ^ F + t ^ A ≤ t ^ C := calc
    _ ≤ 8 + t ^ S + t ^ S + t ^ S := by
      gcongr
      · exact le_max_right A F
      · exact le_max_right A F
      · exact le_max_left A F
    _ ≤ t ^ (S + 1) := by
      rw [Real.rpow_add (by linarith : 0 < t), Real.rpow_one]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr htS)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ht₁ hC
  have hD : 0 < D₀ * D₁ := mul_pos (zero_lt_one.trans_le hcut.1)
    (zero_lt_one.trans_le hcut.2.2.1)
  rw [div_div, le_div_iff₀ (by positivity : 0 < 8 * (D₀ * D₁)), ← Real.exp_neg]
  calc
    _ ≤ Real.exp (-(t ^ C)) * (Real.exp 8 * Real.exp (t ^ F + t ^ F)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [Real.add_one_le_exp 8]) hcutprod
        hD.le (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = Real.exp (-(t ^ C) + (8 + (t ^ F + t ^ F))) := by simp only [Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hbudget])

section LocationDetection

open QuantSpec PairingSpec

private theorem previous_weight_properties
    {ι : Type*} {l : Filter ι} {t h P R : ι → ℝ}
    {primes old : ι → Finset ℕ} {ν μ : ι → ℕ → ℝ} (useOld : Bool)
    (hs : GrowthRegime l t h P)
    (hold : useOld = true → PreviousPrimeBand l t h R old μ)
    (hband : ∀ᶠ i in l, PrimeBandLaw (P i) (primes i) (ν i)) :
    ∀ᶠ i in l,
      let W := previousGridWeight (WeightMomSpec.oldLaw useOld old μ i)
      (∀ p ∈ primes i, ∀ m, W ((p : ℤ) * m) = W m) ∧ ∀ n, 0 ≤ W n := by
  cases useOld with
  | false =>
      exact Eventually.of_forall fun i => by
        simp [WeightMomSpec.oldLaw, previousGridWeight, previousWeight]
  | true =>
      have hOld := hold rfl
      have hdis := Quant.previous_band_disjoint l t h P R primes old ν μ hs hOld hband
      filter_upwards [hband, hOld.1, hdis] with i hi hOldi hdisi
      have hdata : ∀ band law,
          WeightMomSpec.oldLaw true old μ i = some (band, law) →
            Disjoint (primes i) band ∧ ∀ r ∈ band, r.Prime := by
        intro band law heq
        simp [WeightMomSpec.oldLaw] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨hdisi, fun r hr => (hOldi.2.2.2 r hr).1⟩
      refine ⟨Pairing.previous_grid_weight_dilation _ _ _ _ hi hdata, ?_⟩
      intro n
      change 0 ≤ previousWeight (some (old i, μ i)) n.natAbs
      rw [Quant.previous_weight_formula.2]
      apply Finset.sum_nonneg
      intro r hr
      apply Finset.sum_nonneg
      intro s hs
      exact mul_nonneg (mul_nonneg (hOldi.2.2.1.1 r hr) (hOldi.2.2.1.1 s hs))
        (by split <;> positivity)

/-- The exceptions from sampling and from removal of the old weight are
chosen before the unit test arrays. -/
private theorem unit_detection.{w}
    (allResidues : AllResiduesSpec.allResiduesStatement.{w,0,0})
    (fieldIndices : field_indicesStatement)
    (goodLocations : good_locationsStatement.{w})
    (rowTranslate : rowTerm_translateStatement)
    (windowAt : windowEmbedding_applyStatement) (windowMap : window_mapStatement)
    (removeWeight : CrossDetectionWeightRemovalSpec.weightRemovalStatement.{w})
    {ι : Type w} (l : Filter ι) (t h P X R Z : ι → ℝ)
    (primes old : ι → Finset ℕ) (ν μ : ι → ℕ → ℝ) (useOld : Bool)
    (hs : LocalScale l t h P X primes ν)
    (hold : useOld = true → PreviousPrimeBand l t h R old μ)
    (a b : ℝ) (J : ℕ) (V : ι → ℕ → ℝ → ℝ)
    (hI : IntervalRegime l h P X Z a b J V)
    (da db : ℕ) (Ca Cb A : ℝ) (hCa : 0 < Ca) (hCb : 0 < Cb) (hA : 0 < A) :
    ∃ d : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ E : ℝ, 0 < E → ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l,
        ∃ bad : Set ℝ, MeasurableSet bad ∧ bad ⊆ locationRange (Z i) a b ∧
          locationMeasure bad ≤ ENNReal.ofReal (c * threshold (t i) E) ∧
          ∀ j : ℕ, 1 ≤ j → j ≤ J →
            ∀ z ∈ locationRange (Z i) a b, z ∉ bad →
              let I : ShortInterval := ⟨z, V i j z⟩
              let W := previousGridWeight (WeightMomSpec.oldLaw useOld old μ i)
              ∀ x y : GridArray,
                (∀ p ∈ primes i, ControlledSpec.IsTestAt.{0,0} da (t i) Ca (x p)) →
                (∀ p ∈ primes i, ControlledSpec.IsTestAt.{0,0} db (t i) Cb (y p)) →
                threshold (t i) A ≤ ‖twoGrid I (primes i) (ν i) W x y‖ →
                ∃ G : IntegerSequence,
                  ControlledSpec.IsTestAt.{0,0} d (t i) C G ∧
                  threshold (t i) C / 4 ≤ ‖oneGrid I (primes i) (ν i) W x G‖ ∧
                  threshold (t i) C / 4 ≤ ‖oneGrid I (primes i) (ν i) (fun _ => 1) x G‖ := by
  classical
  obtain ⟨c, d, F, hc, hcd, hF, D₀, D₁, hgood⟩ :=
    goodLocations l t h P X R Z primes old ν μ useOld hs hold a b J V hI da db Ca Cb A hCa hCb hA
  let B := max Cb (max (A + 1) F + 1)
  obtain ⟨degree, hd⟩ := detect_in_clipped_window fieldIndices allResidues db
  obtain ⟨C, hC, hdetect⟩ := hd l t h P X primes ν J c d B hs hc hcd
    (hCb.trans_le (le_max_left _ _))
  refine ⟨degree, C, hC, ?_⟩
  intro E hE
  obtain ⟨cS, hcS, heS⟩ := hgood E hE
  obtain ⟨cW, hcW, heW⟩ := removeWeight l t h P X R Z primes old ν μ useOld hs hold
    a b J V hI da degree 0 Ca C (C + 1) E hCa hC (by linarith) hE
  let levels := initialSegment J
  let cost : ℝ := cS + (Fintype.card levels : ℝ) * cW
  have hband : ∀ᶠ i in l, PrimeBandLaw (P i) (primes i) (ν i) := by
    obtain ⟨_, _, he⟩ := hs.2
    exact he.mono fun i hi => hi.2.2.1
  refine ⟨cost, by positivity, ?_⟩
  filter_upwards [heS, heW, hdetect, hband, previous_weight_properties useOld hs.1 hold hband,
    hs.1.1.eventually_ge_atTop (11 : ℝ), threshold_absorb hs.1.1 hA.le 4,
    threshold_absorb hs.1.1 hC.le 4] with i hsample hweight hdense hband hW ht hσ hsmall
  obtain ⟨hcut, _, hrestore, sampleBad, hsmeas, hssub, hsbound, hsample⟩ := hsample
  have hwLevel (j : levels) := hweight j.val
    (Finset.mem_Icc.mp j.prop).1 (Finset.mem_Icc.mp j.prop).2
  choose weightBad hwmeas hwsub hwbound hremove using hwLevel
  let bad : Set ℝ := sampleBad ∪ ⋃ j : levels, weightBad j
  refine ⟨bad, hsmeas.union (MeasurableSet.iUnion hwmeas), ?_, ?_, ?_⟩
  · exact Set.union_subset hssub (Set.iUnion_subset hwsub)
  · let ε := threshold (t i) E
    calc
      locationMeasure bad ≤ locationMeasure sampleBad + locationMeasure (⋃ j, weightBad j) :=
        measure_union_le _ _
      _ ≤ ENNReal.ofReal (cS * ε) + ∑ _j : levels, ENNReal.ofReal (cW * ε) :=
        add_le_add hsbound ((measure_iUnion_fintype_le _ _).trans
          (Finset.sum_le_sum fun j _ => hwbound j))
      _ = ENNReal.ofReal (cost * ε) := by
        rw [Finset.sum_const, Finset.card_univ, ← ENNReal.ofReal_nsmul,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        simp only [cost, nsmul_eq_mul]
        ring
  intro j hj hJ z hz hzb
  simp only [bad, Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hzb
  let level : levels := ⟨j, Finset.mem_Icc.mpr ⟨hj, hJ⟩⟩
  let I : ShortInterval := ⟨z, V i j z⟩
  let W := previousGridWeight (WeightMomSpec.oldLaw useOld old μ i)
  have hp (p : ℕ) (hp : p ∈ primes i) : p.Prime := (hband.2 p hp).1
  let hpos := fun p : Label (primes i) => (hp p.val p.prop).pos
  let N := I.integers.card
  let Wc := fun n => min (W (windowEmbedding I n)) (D₀ i)
  let rs := locationResidues I hpos
  let σ := threshold (t i) (A + 1)
  let T := {G : IntegerSequence | ControlledSpec.IsTestAt.{0,0} db (t i) Cb G}
  have hloc := hsample j hj hJ z hz hzb.1 hpos
  dsimp only at hloc
  obtain ⟨hN, hNlo, hNhi, hNVlo, hNVhi, hpN, hcap, hcount, hdiag, hresponse⟩ := hloc
  have hV : 0 < I.length := (div_pos_iff_of_pos_left (by exact_mod_cast hN : (0 : ℝ) < N)).mp
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hNVlo)
  have hw (n : ℕ) (hn : n ∈ initialSegment N) : windowEmbedding I n ∈ I.integers := by
    rw [windowMap I]
    exact Finset.mem_map.mpr ⟨n, hn, rfl⟩
  have hclip (n : ℕ) (hn : n ∈ initialSegment N) :
      Wc n = W (windowEmbedding I n) := min_eq_left (hcap _ (hw n hn)).2
  have hWc : ClippedWeight N (D₀ i) Wc := fun n hn => by
    rw [hclip n hn]
    exact hcap _ (hw n hn)
  dsimp only
  intro x y hx hy hlarge
  let rows := locationRows I hpos x
  let cols := locationRows I hpos y
  have hrows (p : Label (primes i)) : ControlledSpec.IsTestAt.{0,0} da (t i) Ca (rows p) :=
    Controlled.test_translate _ _ _ _ _ _ (hx p.val p.prop)
  have hcols (p : Label (primes i)) : cols p ∈ T :=
    Controlled.test_translate _ _ _ _ _ _ (hy p.val p.prop)
  have hxb p hp' : OneBoundedOnIntegers (x p) :=
    Controlled.test_oneBounded _ _ _ _ _ (hx p hp')
  have hyb p hp' : OneBoundedOnIntegers (y p) :=
    Controlled.test_oneBounded _ _ _ _ _ (hy p hp')
  have hnorm : σ ≤ ‖offDiagonal N (ν i) rs Wc rows cols‖ := by
    refine (show σ ≤ threshold (t i) A / 4 by linarith only [hσ]).trans ?_
    exact sample_from_two_grid rowTranslate windowAt windowMap I (primes i) (ν i)
      W Wc x y hp hW.1 hW.2 hN hV hNVhi hclip hxb hyb _ hlarge hdiag
  have hmean := hresponse rows cols hrows hcols hnorm
  have hnonempty : (primes i).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he => by
    have hmass := hband.1.2
    simp [he] at hmass
  obtain ⟨q, hq⟩ := hnonempty
  have hT : T.Nonempty := ⟨cols ⟨q, hq⟩, hcols ⟨q, hq⟩⟩
  have ht₁ : 1 ≤ t i := by linarith
  have hlow := normalized_threshold ht (by positivity : 0 ≤ A + 1)
    (le_max_right Cb (max (A + 1) F + 1)) hcut
  have hmean' : 2 * (σ / 8) + 4 * D₀ i / ((primes i).card : ℝ) ≤
      allResidueMean N (ν i) rs Wc rows (fun _ _ => T) := by
    change σ / 2 ≤ allResidueMean N (ν i) rs Wc rows (fun _ _ => T) at hmean
    change 4 * D₀ i / ((primes i).card : ℝ) ≤ σ / 4 at hrestore
    linarith only [hmean, hrestore]
  obtain ⟨G, hG, hcorr⟩ := hdense j hj hJ N rs Wc rows T (D₀ i) (D₁ i) (σ / 8)
    hNlo hNhi (fun p => hpN p.val p.prop) hcut.1 hcut.2.2.1 (by dsimp [σ]; positivity)
    hWc hcount (fun p => Controlled.test_oneBounded _ _ _ _ _ (hrows p)) hT
    (fun G hG => Controlled.test_exponent_increase _ _ _ _ _ ht₁ (le_max_left _ _) hG)
    hlow hmean'
  let G' := ControlledSpec.translate (-⌊I.v⌋) G
  have hG' : ControlledSpec.IsTestAt.{0,0} degree (t i) C G' :=
    Controlled.test_translate _ _ _ _ _ _ hG
  have hpair := one_grid_from_window rowTranslate windowAt windowMap I
    (primes i) (ν i) W Wc x G hp hW.1 hclip hN hV
  have hweighted : threshold (t i) C / 2 ≤ ‖oneGrid I (primes i) (ν i) W x G'‖ := by
    change threshold (t i) C / 2 ≤ ‖oneGrid I (primes i) (ν i) W x
      (ControlledSpec.translate (-⌊I.v⌋) G)‖
    rw [hpair, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hV.le, show threshold (t i) C / 2 = (1 / 2) * threshold (t i) C by ring]
    exact mul_le_mul hNVlo (by simpa only [threshold, Real.exp_neg] using hcorr)
      (Real.exp_nonneg _) (div_nonneg (Nat.cast_nonneg _) hV.le)
  have hrem := hremove level z hz (hzb.2 level) x G'
    (fun p hp' => ⟨x p, Or.inl (hx p hp'), fun _ _ => rfl⟩) hG'
  change ‖oneGrid I (primes i) (ν i) W x G' - oneGrid I (primes i) (ν i) (fun _ => 1) x G'‖
    ≤ threshold (t i) (C + 1) at hrem
  have htri := norm_add_le
    (oneGrid I (primes i) (ν i) W x G' - oneGrid I (primes i) (ν i) (fun _ => 1) x G')
    (oneGrid I (primes i) (ν i) (fun _ => 1) x G')
  rw [sub_add_cancel] at htri
  refine ⟨G', hG', ?_, ?_⟩
  · linarith only [hweighted, Real.exp_nonneg (-(t i ^ C))]
  · linarith only [hweighted, htri, hrem, hsmall]

theorem cross_detection_conditional.{w}
    (allResidues : AllResiduesSpec.allResiduesStatement.{w,0,0})
    (fieldIndices : field_indicesStatement)
    (goodLocations : good_locationsStatement.{w})
    (rowTranslate : rowTerm_translateStatement)
    (windowAt : windowEmbedding_applyStatement) (windowMap : window_mapStatement)
    (removeWeight : CrossDetectionWeightRemovalSpec.weightRemovalStatement.{w}) :
    CrossDetectionSpec.crossDetectionStatement.{w} := by
  intro ι l t h P X R Z primes old ν μ useOld hs hold a b J V hI da db fa fb Ca Cb K A hCa hCb hK hA
  obtain ⟨d, C, hC, hdetect⟩ := unit_detection allResidues fieldIndices goodLocations rowTranslate
    windowAt windowMap removeWeight l t h P X R Z primes old ν μ useOld hs hold a b J V hI
    da db (Ca + 1) (Cb + 1) (A + 1) (by positivity) (by positivity) (by positivity)
  refine ⟨d, C + 1, by positivity, ?_⟩
  intro E hE
  obtain ⟨c, hc, he⟩ := hdetect E hE
  obtain ⟨_, _, hband⟩ := hs.2
  refine ⟨c, hc, ?_⟩
  filter_upwards [he, hband, hs.1.1.eventually_ge_atTop ((max 1 fa : ℕ) : ℝ),
    hs.1.1.eventually_ge_atTop ((max 1 fb : ℕ) : ℝ), threshold_absorb hs.1.1 hA.le (K ^ 2),
    threshold_absorb hs.1.1 hC.le (4 / K)] with i he hband hta htb hinput houtput
  obtain ⟨bad, hmeas, hsub, hmeasure, hdetect⟩ := he
  refine ⟨bad, hmeas, hsub, hmeasure, ?_⟩
  intro j hj hJ z hz hzb
  dsimp only
  intro x y hx hy hlarge
  let I : ShortInterval := ⟨z, V i j z⟩
  let W := previousGridWeight (WeightMomSpec.oldLaw useOld old μ i)
  have hprime (p : ℕ) (hp : p ∈ primes i) : p.Prime := (hband.2.2.1.2 p hp).1
  obtain ⟨x', y', hx', hy', hcross, hone⟩ :=
    cross_array_extension I (primes i) (ν i) W x y hprime da db fa fb (t i) Ca Cb K hx hy
  have hxTest (p : ℕ) (hp : p ∈ primes i) :
      ControlledSpec.IsTestAt.{0,0} da (t i) (Ca + 1) (x' p) :=
    controlled_family_collapse hCa.le hta (hx' p hp)
  have hyTest (p : ℕ) (hp : p ∈ primes i) :
      ControlledSpec.IsTestAt.{0,0} db (t i) (Cb + 1) (y' p) :=
    controlled_family_collapse hCb.le htb (hy' p hp)
  have hlarge' : threshold (t i) (A + 1) ≤ ‖twoGrid I (primes i) (ν i) W x' y'‖ := by
    change threshold (t i) A ≤ ‖twoGrid I (primes i) (ν i) W x y‖ at hlarge
    rw [hcross, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK] at hlarge
    exact le_of_mul_le_mul_left (hinput.trans hlarge) (sq_pos_of_pos hK)
  obtain ⟨G, hG, hweighted, hunweighted⟩ :=
    hdetect j hj hJ z hz hzb x' y' hxTest hyTest hlarge'
  have ht₁ : 1 ≤ t i :=
    (show (1 : ℝ) ≤ (max 1 fa : ℕ) by exact_mod_cast le_max_left 1 fa).trans hta
  have hscale : threshold (t i) (C + 1) ≤ K * (threshold (t i) C / 4) := calc
    _ = (K / 4) * ((4 / K) * threshold (t i) (C + 1)) := by field_simp
    _ ≤ (K / 4) * threshold (t i) C := mul_le_mul_of_nonneg_left houtput (by positivity)
    _ = _ := by ring
  have hscaled (U : ℤ → ℝ) :
      ‖oneGrid I (primes i) (ν i) U x G‖ = K * ‖oneGrid I (primes i) (ν i) U x' G‖ := by
    rw [hone U G, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hK]
  refine ⟨G, Controlled.test_exponent_increase _ _ _ _ _ ht₁ (by linarith) hG, ?_, ?_⟩
  · exact hscale.trans ((mul_le_mul_of_nonneg_left hweighted hK.le).trans_eq (hscaled W).symm)
  · exact hscale.trans ((mul_le_mul_of_nonneg_left hunweighted hK.le).trans_eq (hscaled _).symm)

end LocationDetection

end

end LocalUniformity.CrossDetection

universe v8_closure_830f3a42b5273b6c_u0
theorem _root_.«LocalUniformity».«CrossDetection».«cross_detection» : _root_.«LocalUniformity».«CrossDetectionSpec».«crossDetectionStatement».{v8_closure_830f3a42b5273b6c_u0} :=
  @_root_.«LocalUniformity».«CrossDetection».«cross_detection_conditional».{v8_closure_830f3a42b5273b6c_u0} (@_root_.«LocalUniformity».«AllResidues».«all_residues».{v8_closure_830f3a42b5273b6c_u0, 0, 0}) (@_root_.«LocalUniformity».«CrossDetectionResidueLocations».«field_indices») (@_root_.«LocalUniformity».«CrossDetectionResidueLocations».«good_locations».{v8_closure_830f3a42b5273b6c_u0}) (@_root_.«LocalUniformity».«CrossDetectionResidueLocations».«rowTerm_translate») (@_root_.«LocalUniformity».«CrossDetectionResidueLocations».«windowEmbedding_apply») (@_root_.«LocalUniformity».«CrossDetectionResidueLocations».«window_map») (@_root_.«LocalUniformity».«CrossDetectionWeightRemoval».«weight_removal».{v8_closure_830f3a42b5273b6c_u0})
