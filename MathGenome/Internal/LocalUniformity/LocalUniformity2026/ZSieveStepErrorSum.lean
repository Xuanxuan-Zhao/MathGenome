import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSieveStepErrorSum
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveStepExpansion
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveStepBandEstimate
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.ZSieveStepErrorSum

open SieveKernelSpec SieveNormSpec SieveStepExpansionSpec SieveStepBandEstimateSpec
open ZSieveStepBandEstimate (direct_band_cost dual_band_cost rowProduct_val)
open private divides_norm_le squarefree_of_le q_pos from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveKernel
open private q_rowProduct q_ge_one norm_mobius from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveStepBandEstimate
open private idealMul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount

noncomputable section

open scoped BigOperators
open Classical

private theorem cutoff_le_row_length {M N : ℝ} (hN : 0 ≤ N) (hNM : N ≤ M) (hM : 0 < M) :
    squarefreeCutoff M N ≤ M := by
  unfold squarefreeCutoff
  apply (div_le_iff₀ (by positivity)).2
  nlinarith [sq_nonneg M, mul_nonneg (sub_nonneg.mpr hNM) (add_nonneg hN hM.le)]

/-- Dyadic summation of the unretained dual bounds. A power of the band ratio
can absorb the length-dependent induction loss. This estimate holds for
every positive cutoff, including when the bands below unit norm are empty. -/
private theorem dual_tail_sum (bands : Finset ℕ) {M K β ε : ℝ}
    (hM : 0 < M) (hK : 0 < K) (hβ₁ : (1 / 2 : ℝ) ≤ β) (hβ₂ : β ≤ 2)
    (hε : ε ≤ 1) :
    (∑ j ∈ bands, let R : ℝ := 2 ^ j
      (1 + R) ^ (-4 : ℝ) * R ^ ε *
        (M + Real.sqrt M * (K * R) ^ (β - 1 / 2))) ≤
      2 * (M + Real.sqrt M * K ^ (β - 1 / 2)) := by
  let C := M + Real.sqrt M * K ^ (β - 1 / 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  calc
    _ ≤ ∑ j ∈ bands, C * ((1 / 2 : ℝ) ^ j) := by
      apply Finset.sum_le_sum
      intro j _
      let R : ℝ := 2 ^ j
      have hR : 1 ≤ R := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      have hR0 : 0 < R := zero_lt_one.trans_le hR
      have hδ : 0 ≤ β - 1 / 2 := sub_nonneg.mpr hβ₁
      have hpow : 1 ≤ R ^ (β - 1 / 2) := Real.one_le_rpow hR hδ
      have hw : (1 + R) ^ (-4 : ℝ) ≤ R ^ (-4 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hR0 (by linarith) (by norm_num)
      have hb : M + Real.sqrt M * (K * R) ^ (β - 1 / 2) ≤ C * R ^ (β - 1 / 2) := by
        rw [Real.mul_rpow hK.le hR0.le, show C = _ from rfl, add_mul]
        exact add_le_add (le_mul_of_one_le_right hM.le hpow) (by ring_nf; rfl)
      change (1 + R) ^ (-4 : ℝ) * R ^ ε * (M + Real.sqrt M * (K * R) ^ (β - 1 / 2))
        ≤ C * ((1 / 2 : ℝ) ^ j)
      calc
        _ ≤ (R ^ (-4 : ℝ) * R ^ ε) * (C * R ^ (β - 1 / 2)) := by gcongr
        _ = C * R ^ ((-4 : ℝ) + ε + (β - 1 / 2)) := by
          rw [Real.rpow_add hR0, Real.rpow_add hR0]
          ring
        _ ≤ C * R ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hR (by linarith)) hC
        _ = _ := by rw [Real.rpow_neg_one]; simp [R]
    _ = C * ∑ j ∈ bands, ((1 / 2 : ℝ) ^ j) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_comm (2 : ℝ) C]
      apply mul_le_mul_of_nonneg_left _ hC
      exact (hasSum_geometric_two.summable.sum_le_tsum bands
        (fun _ _ => by positivity)).trans_eq hasSum_geometric_two.tsum_eq

private theorem dual_J_le {M N D E : ℝ} (hM : 0 < M) (hN : 0 < N)
    (hE : 0 < E) (hD : E ≤ D) :
    (N / D) ^ 2 * E / M ≤ 4 * squarefreeCutoff M N / E := by
  have hD0 := hE.trans_le hD
  have h : (N / D) ^ 2 ≤ (N / E) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hN.le hE hD) _
  calc
    _ ≤ (N / E) ^ 2 * E / M :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h hE.le) hM.le
    _ = _ := by
      unfold squarefreeCutoff
      field_simp [hE.ne', hM.ne']

private theorem exists_dyadic_upper (x : ℝ) : ∃ k : ℕ, x < (2 : ℝ) ^ (k+1) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
  exact ⟨k, hk.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))⟩

private def dyadicIndex (x : ℝ) : ℕ := Nat.find (exists_dyadic_upper x)

private theorem dyadicIndex_spec {x : ℝ} (hx : 1 ≤ x) :
    InDyadicBand (2 ^ dyadicIndex x) x := by
  have hup : x < (2 : ℝ) ^ (dyadicIndex x + 1) := Nat.find_spec (exists_dyadic_upper x)
  refine ⟨?_, by simpa only [pow_succ', mul_assoc] using hup⟩
  cases h : dyadicIndex x with
  | zero => simpa [h] using hx
  | succ k =>
    have hk : k < Nat.find (exists_dyadic_upper x) := by
      change k < dyadicIndex x
      rw [h]
      omega
    exact le_of_not_gt (Nat.find_min (exists_dyadic_upper x) hk)

private theorem dyadicIndex_mono : Monotone dyadicIndex := by
  intro x y h
  exact Nat.find_min' (exists_dyadic_upper x) (h.trans_lt (Nat.find_spec (exists_dyadic_upper y)))

/-- The number of bands up to a bounded norm costs an arbitrarily small
power of that norm. -/
private theorem dyadic_band_count (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y ≥ (1 : ℝ), (dyadicIndex Y + 1 : ℝ) ≤ C * Y ^ ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + (ε * Real.log 2)⁻¹, by positivity, ?_⟩
  intro Y hY
  have hY0 := zero_lt_one.trans_le hY
  have h := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) (dyadicIndex_spec hY).1
  rw [Real.log_pow] at h
  have hp := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hY0 ε)
  rw [Real.log_rpow hY0] at hp
  have hN : (dyadicIndex Y : ℝ) ≤ (ε * Real.log 2)⁻¹ * Y ^ ε := by
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ (mul_pos hε hlog2)).2
    nlinarith [mul_le_mul_of_nonneg_left h hε.le]
  have h1 := Real.one_le_rpow hY hε.le
  linarith [add_le_add hN h1]

private theorem dyadicIndex_eq {x : ℝ} {k : ℕ} (hx : InDyadicBand (2 ^ k) x) :
    dyadicIndex x = k := by
  have huv := (show (1 : ℝ) ≤ (2 : ℝ) ^ k from one_le_pow₀ (by norm_num)).trans hx.1
  have h₁ := (dyadicIndex_spec huv).1
  have h₂ := (dyadicIndex_spec huv).2
  apply le_antisymm
  · by_contra! hh
    have hq : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ dyadicIndex x :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact (not_le_of_gt hx.2) (by rw [← pow_succ']; exact hq.trans h₁)
  · by_contra! hh
    have hq : (2 : ℝ) ^ (dyadicIndex x + 1) ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    exact (not_le_of_gt h₂) (by rw [← pow_succ']; exact hq.trans hx.1)

/-- Finite sums can be reorganized into the half-open dyadic bands.
This applies to residual row lengths and the two divisor lengths
independently. -/
private theorem sum_by_dyadic_band {ι G : Type*} [AddCommMonoid G] (s : Finset ι)
    (F : ι → G) (qsize : ι → ℝ) (Y : ℝ)
    (h : ∀ i ∈ s, 1 ≤ qsize i ∧ qsize i ≤ Y) :
    (∑ i ∈ s, F i) = ∑ k ∈ Finset.range (dyadicIndex Y + 1),
      ∑ i ∈ s.filter (fun i => InDyadicBand ((2 : ℝ)^k) (qsize i)), F i := by
  have hmap : ∀ i ∈ s, dyadicIndex (qsize i) ∈ Finset.range (dyadicIndex Y + 1) :=
    fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (dyadicIndex_mono (h i hi).2))
  rw [← Finset.sum_fiberwise_of_maps_to hmap F]
  apply Finset.sum_congr rfl
  intro k _
  have he : s.filter (fun i => dyadicIndex (qsize i) = k) =
      s.filter (fun i => InDyadicBand ((2 : ℝ)^k) (qsize i)) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hi, hi'⟩
      exact ⟨hi, hi' ▸ dyadicIndex_spec (h i hi).1⟩
    · rintro ⟨hi, hi'⟩
      exact ⟨hi, dyadicIndex_eq hi'⟩
  rw [he]

private theorem divisorCount_mono (hmem : mem_idealDivisorsStatement)
    (hcard : idealDivisors_cardStatement) {a d : NonzeroIdeal} (h : a.val ≤ d.val) :
    idealDivisorCount d ≤ idealDivisorCount a := by
  rw [← hcard, ← hcard]
  exact Finset.card_le_card fun r hr => (hmem a r).2 (h.trans ((hmem d r).1 hr))

private def bandDivisors (hcard : idealDivisors_cardStatement)
    {S : Set (Ideal Integer)} {N : ℝ} (k : ℕ) :
    DivisorBand (S := S) (N' := N) ((2 : ℝ) ^ k) where
  family i := (idealDivisors i.val).filter (fun r => InDyadicBand ((2 : ℝ) ^ k) (q r.val))
  norms _ _ h := (Finset.mem_filter.mp h).2
  card_le i := (Finset.card_filter_le ..).trans_eq (hcard i.val)

private def columnForm {S : Set (Ideal Integer)} {N : ℝ} (cols : Finset (Band S N))
    (z : Band S N → ℂ) (F : NonzeroIdeal → NonzeroIdeal → ℂ) : ℂ :=
  ∑ i ∈ cols, ∑ j ∈ cols, (z i * star (z j)) * F i.val j.val

private theorem columnForm_sum {S : Set (Ideal Integer)} {N : ℝ}
    (cols : Finset (Band S N)) (z : Band S N → ℂ)
    {ι : Type*} (s : Finset ι) (F : ι → NonzeroIdeal → NonzeroIdeal → ℂ) :
    columnForm cols z (fun b c => ∑ x ∈ s, F x b c) =
      ∑ x ∈ s, columnForm cols z (F x) := by
  simp only [columnForm, Finset.mul_sum]
  calc
    _ = ∑ i ∈ cols, ∑ x ∈ s, ∑ j ∈ cols, z i * star (z j) * F x i.val j.val :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem columnForm_hasSum {S : Set (Ideal Integer)} {N : ℝ}
    (cols : Finset (Band S N)) (z : Band S N → ℂ)
    {ι : Type*} (F : ι → NonzeroIdeal → NonzeroIdeal → ℂ)
    (hs : ∀ i ∈ cols, ∀ j ∈ cols, Summable fun x => F x i.val j.val) :
    HasSum (fun x => columnForm cols z (F x))
      (columnForm cols z (fun b c => ∑' x, F x b c)) := by
  apply hasSum_sum
  intro i hi
  apply hasSum_sum
  intro j hj
  exact (hs i hi j hj).hasSum.mul_left _

private theorem columnForm_norm_tsum_le {S : Set (Ideal Integer)} {N : ℝ}
    (cols : Finset (Band S N)) (z : Band S N → ℂ)
    {ι : Type*} (F : ι → NonzeroIdeal → NonzeroIdeal → ℂ) {B : ℝ}
    (hs : ∀ i ∈ cols, ∀ j ∈ cols, Summable fun x => F x i.val j.val)
    (hB : ∀ s : Finset ι, ‖∑ x ∈ s, columnForm cols z (F x)‖ ≤ B) :
    ‖columnForm cols z (fun b c => ∑' x, F x b c)‖ ≤ B :=
  le_of_tendsto' (columnForm_hasSum cols z F hs).norm hB

/-- The change of column variables preserves the two coefficient sums. -/
private theorem columnForm_map {S : Set (Ideal Integer)} {N L : ℝ}
    {cs : Finset (Band S N)} (sub : Finset cs) (e : cs ↪ Band S L)
    (z : Band S N → ℂ) (F : NonzeroIdeal → NonzeroIdeal → ℂ) :
    (∑ i ∈ sub, ∑ j ∈ sub, (z i.val * star (z j.val)) * F (e i).val (e j).val) =
      columnForm (sub.map e) (Function.extend e (fun i => z i.val) 0) F := by
  simp [columnForm, Finset.sum_map, e.injective.extend_apply]

/-- The restricted masses for a common divisor can be summed by counting
its incidences on each residual column. -/
private theorem sum_common_divisor_mass (hmem : mem_idealDivisorsStatement)
    (hcard : idealDivisors_cardStatement)
    {ι : Type*} (cs : Finset ι) (b : ι → NonzeroIdeal) (w : ι → ℝ) :
    (∑ u ∈ cs.biUnion (fun i => idealDivisors (b i)),
      ∑ i ∈ cs.filter (fun i => (b i).val ≤ u.val), w i)
      = ∑ i ∈ cs, (idealDivisorCount (b i) : ℝ) * w i := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter]
  have hfilter :
      (cs.biUnion (fun i => idealDivisors (b i))).filter (fun u => (b i).val ≤ u.val)
        = idealDivisors (b i) := by
    ext u
    simp only [Finset.mem_filter]
    exact ⟨fun h => (hmem _ _).2 h.2,
      fun hu => ⟨Finset.mem_biUnion.mpr ⟨i, hi, hu⟩, (hmem _ _).1 hu⟩⟩
  rw [hfilter, Finset.sum_const, nsmul_eq_mul, hcard]

private def errorSize (M K β : ℝ) : ℝ :=
  M + Real.sqrt M * K ^ (β - 1 / 2)

private def bandCost (M L K β δ : ℝ) (k : ℕ) : ℝ :=
  let A : ℝ := 2 ^ k
  (2 * A * L) ^ δ * errorSize M A β * (if A ≤ K then 1 else tailDecay A K)

private theorem dyadic_ge_one (k : ℕ) : (1 : ℝ) ≤ (2 : ℝ) ^ k :=
  one_le_pow₀ (by norm_num)

private theorem tailDecay_nonneg {A K : ℝ} (hA : 0 ≤ A) (hK : 0 < K) :
    0 ≤ tailDecay A K := by unfold tailDecay; positivity

private theorem tailDecay_le_one {A K : ℝ} (hA : 0 ≤ A) (hK : 0 < K) :
    tailDecay A K ≤ 1 := by
  unfold tailDecay
  apply inv_le_one_of_one_le₀
  exact one_le_pow₀ (by linarith [div_nonneg hA hK.le])

private theorem bandCost_sum {M N L K β δ : ℝ} (hM : 0 < M) (hL : 1 ≤ L)
    (hLN : L ≤ N) (hK : 1 ≤ K) (hKM : K ≤ M) (hβ : (1 / 2 : ℝ) ≤ β)
    (hβ' : β ≤ 2) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (bands : Finset ℕ) :
    ∑ k ∈ bands, bandCost M L K β δ k ≤
      ((dyadicIndex K : ℝ) + 17) * (2 * M * N) ^ δ * errorSize M K β := by
  let X : ℝ := 2 * M * N
  let j := dyadicIndex K + 1
  let small := bands.filter (fun k => (2 : ℝ) ^ k ≤ K)
  let large := bands.filter (fun k => ¬ (2 : ℝ) ^ k ≤ K)
  have hK0 : 0 < K := by positivity
  have hN : 0 < N := by linarith
  have hL0 : 0 < L := by positivity
  have hX : 0 < X := by unfold X; positivity
  have hj : K < (2 : ℝ) ^ j := Nat.find_spec (exists_dyadic_upper K)
  have hj' : (2 : ℝ) ^ j ≤ 2 * K := by
    unfold j
    rw [pow_succ']
    gcongr
    exact (dyadicIndex_spec hK).1
  have hjk (k : ℕ) (hk : k ∈ large) : j ≤ k := by
    by_contra! hh
    have hk' : k ≤ dyadicIndex K := by dsimp [j] at hh; omega
    exact (Finset.mem_filter.mp hk).2
      ((pow_le_pow_right₀ (by norm_num) hk').trans (dyadicIndex_spec hK).1)
  have hsmall : ∑ k ∈ small, bandCost M L K β δ k ≤
      ((dyadicIndex K : ℝ) + 1) * (X ^ δ * errorSize M K β) := by
    have hsub : small ⊆ Finset.range j := by
      intro k hk
      apply Finset.mem_range.mpr
      by_contra! h
      exact (not_le_of_gt (hj.trans_le (pow_le_pow_right₀ (by norm_num) h)))
        (Finset.mem_filter.mp hk).2
    calc
      _ ≤ ∑ _k ∈ small, X ^ δ * errorSize M K β := by
        apply Finset.sum_le_sum
        intro k hk
        have hk' := (Finset.mem_filter.mp hk).2
        simp only [bandCost, ite_eq_left hk', mul_one, errorSize]
        apply mul_le_mul
        · apply Real.rpow_le_rpow (by positivity) _ hδ
          unfold X
          gcongr
          exact hk'.trans hKM
        · gcongr
        · positivity
        · positivity
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (by unfold errorSize; positivity)
        have hc := Finset.card_le_card hsub
        rw [Finset.card_range] at hc
        simpa [j] using (show (small.card : ℝ) ≤ (j : ℝ) by exact_mod_cast hc)
  have hlarge : ∑ k ∈ large, bandCost M L K β δ k ≤
      16 * X ^ δ * errorSize M K β := by
    let U (i : ℕ) : ℝ :=
      let R : ℝ := 2 ^ i
      (1 + R) ^ (-4 : ℝ) * R ^ δ * errorSize M (K * R) β
    have hterm (k : ℕ) (hk : k ∈ large) :
        bandCost M L K β δ k ≤ 8 * X ^ δ * U (k - j) := by
      let R : ℝ := 2 ^ (k - j)
      let A : ℝ := 2 ^ k
      have hR : 1 ≤ R := dyadic_ge_one _
      have hR0 : 0 < R := by positivity
      have hA : A = (2 : ℝ) ^ j * R := by
        dsimp [A, R]
        rw [← pow_add, Nat.add_sub_of_le (hjk k hk)]
      have hAK : K * R ≤ A := by rw [hA]; gcongr
      have hA2 : A ≤ 2 * (K * R) := by
        rw [hA, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hj' hR0.le
      have hd : tailDecay A K ≤ (1 + R) ^ (-4 : ℝ) := by
        unfold tailDecay
        rw [Real.rpow_neg (by positivity)]
        have : R ≤ A / K := (le_div_iff₀ hK0).2 (by simpa [mul_comm] using hAK)
        apply inv_anti₀ (by positivity)
        have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + R)
          (by linarith : 1 + R ≤ 1 + A / K) 4
        simpa using hp
      have hbase : 2 * A * L ≤ 2 * (X * R) := by
        calc
          _ ≤ 2 * (2 * (K * R)) * L := by gcongr
          _ = 2 * (2 * K * L * R) := by ring
          _ ≤ _ := by unfold X; gcongr
      have hp : (2 * A * L) ^ δ ≤ 2 * X ^ δ * R ^ δ := by
        calc
          _ ≤ (2 * (X * R)) ^ δ := Real.rpow_le_rpow (by positivity) hbase hδ
          _ = 2 ^ δ * (X ^ δ * R ^ δ) := by rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow hX.le hR0.le]
          _ ≤ _ := by
            rw [mul_assoc]
            gcongr
            simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hδ'
      have hb : errorSize M A β ≤ 4 * errorSize M (K * R) β := by
        have ha : A ^ (β - 1 / 2) ≤ 4 * (K * R) ^ (β - 1 / 2) := by
          calc
            _ ≤ (2 * (K * R)) ^ (β - 1 / 2) :=
              Real.rpow_le_rpow (by positivity) hA2 (sub_nonneg.mpr hβ)
            _ = 2 ^ (β - 1 / 2) * (K * R) ^ (β - 1 / 2) :=
              Real.mul_rpow (by norm_num) (by positivity)
            _ ≤ _ := by
              gcongr
              have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
                (show β - 1 / 2 ≤ 2 by linarith)
              rw [Real.rpow_two] at hh
              norm_num at hh ⊢
              exact hh
        unfold errorSize
        nlinarith [mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg M)]
      have hnot : ¬ A ≤ K := (Finset.mem_filter.mp hk).2
      calc
        _ = (2 * A * L) ^ δ * errorSize M A β * tailDecay A K := by
          simp [bandCost, A, hnot]
        _ ≤ (2 * X ^ δ * R ^ δ) * (4 * errorSize M (K * R) β) * (1 + R) ^ (-4 : ℝ) := by
          have := tailDecay_nonneg (by positivity : 0 ≤ A) hK0
          unfold errorSize at *
          gcongr
        _ = _ := by dsimp [U, R]; ring
    have hinj : Set.InjOn (fun k : ℕ => k - j) (↑large : Set ℕ) := by
      intro a ha b hb hab
      have h1 := hjk a ha
      have h2 := hjk b hb
      change a - j = b - j at hab
      omega
    calc
      _ ≤ ∑ k ∈ large, 8 * X ^ δ * U (k - j) :=
        Finset.sum_le_sum hterm
      _ = 8 * X ^ δ * ∑ i ∈ large.image (fun k => k - j), U i := by
        rw [Finset.mul_sum, Finset.sum_image hinj]
      _ ≤ _ := by
        have hh := dual_tail_sum (large.image (fun k => k - j)) hM hK0 hβ hβ' hδ'
        change ∑ i ∈ large.image (fun k => k - j), U i ≤ 2 * errorSize M K β at hh
        calc
          _ ≤ 8 * X ^ δ * (2 * errorSize M K β) := by gcongr
          _ = _ := by ring
  have he : ∑ k ∈ small, bandCost M L K β δ k +
      ∑ k ∈ large, bandCost M L K β δ k = ∑ k ∈ bands, bandCost M L K β δ k :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rw [← he]
  calc
    _ ≤ _ := add_le_add hsmall hlarge
    _ = _ := by unfold X; ring

private def divisorForm {S : Set (Ideal Integer)} {L : ℝ}
    (cols : Finset (Band S L)) (z : Band S L → ℂ) (a : NonzeroIdeal)
    (D E : Band S L → Finset NonzeroIdeal)
    (F : NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → ℂ) : ℂ :=
  ∑ i ∈ cols, ∑ j ∈ cols, ∑ r ∈ D i, ∑ s ∈ E j,
    (z i * star (z j)) * pairCharacter i.val j.val a *
      (idealMobius r : ℂ) * (idealMobius s : ℂ) * F i.val j.val r s

private def fullDivisorForm {S : Set (Ideal Integer)} {L : ℝ}
    (cols : Finset (Band S L)) (z : Band S L → ℂ) (a : NonzeroIdeal)
    (F : NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → ℂ) : ℂ :=
  divisorForm cols z a (fun i => idealDivisors i.val) (fun i => idealDivisors i.val) F

private theorem fullDivisorForm_eq_columnForm {S : Set (Ideal Integer)} {L : ℝ}
    (cols : Finset (Band S L)) (z : Band S L → ℂ) (a : NonzeroIdeal)
    (F : NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → ℂ) :
    fullDivisorForm cols z a F =
      columnForm cols z (fun b c => pairCharacter b c a *
        ∑ r ∈ idealDivisors b, ∑ s ∈ idealDivisors c,
          (idealMobius r : ℂ) * (idealMobius s : ℂ) * F b c r s) := by
  simp only [fullDivisorForm, divisorForm, columnForm, Finset.mul_sum, mul_assoc]

private theorem fullDivisorForm_split (hmem : mem_idealDivisorsStatement)
    (hcard : idealDivisors_cardStatement) {S : Set (Ideal Integer)} {L Y : ℝ}
    (cols : Finset (Band S L)) (z : Band S L → ℂ) (a : NonzeroIdeal)
    (hY : ∀ i ∈ cols, q i.val.val ≤ Y)
    (F : NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → ℂ) :
    let J := Finset.range (dyadicIndex Y + 1)
    fullDivisorForm cols z a F =
      ∑ k ∈ J, ∑ l ∈ J, divisorForm cols z a (bandDivisors hcard k).family
        (bandDivisors hcard l).family F := by
  let J := Finset.range (dyadicIndex Y + 1)
  let D (k : ℕ) := (bandDivisors (S := S) (N := L) hcard k).family
  let G (i j : Band S L) (r s : NonzeroIdeal) :=
    (z i * star (z j)) * pairCharacter i.val j.val a *
      (idealMobius r : ℂ) * (idealMobius s : ℂ) * F i.val j.val r s
  have hb (i : Band S L) (hi : i ∈ cols) (r : NonzeroIdeal) (hr : r ∈ idealDivisors i.val) :
      1 ≤ q r.val ∧ q r.val ≤ Y :=
    ⟨q_ge_one r, (divides_norm_le ((hmem _ _).1 hr)).trans (hY i hi)⟩
  have hsplit (i : Band S L) (hi : i ∈ cols) (j : Band S L) (hj : j ∈ cols) :
      ∑ r ∈ idealDivisors i.val, ∑ s ∈ idealDivisors j.val, G i j r s =
        ∑ k ∈ J, ∑ l ∈ J, ∑ r ∈ D k i, ∑ s ∈ D l j, G i j r s := by
    rw [sum_by_dyadic_band (idealDivisors i.val) _ (fun r => q r.val) Y (hb i hi)]
    apply Finset.sum_congr rfl
    intro k hk
    calc
      _ = ∑ r ∈ D k i, ∑ l ∈ J, ∑ s ∈ D l j, G i j r s :=
        Finset.sum_congr rfl fun r _ => sum_by_dyadic_band (idealDivisors j.val)
          (G i j r) (fun r => q r.val) Y (hb j hj)
      _ = _ := Finset.sum_comm
  calc
    fullDivisorForm cols z a F =
        ∑ i ∈ cols, ∑ j ∈ cols, ∑ k ∈ J, ∑ l ∈ J,
          ∑ r ∈ D k i, ∑ s ∈ D l j, G i j r s :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hsplit i hi j hj
    _ = ∑ k ∈ J, ∑ i ∈ cols, ∑ l ∈ J, ∑ j ∈ cols,
          ∑ r ∈ D k i, ∑ s ∈ D l j, G i j r s := by
      calc
        _ = ∑ i ∈ cols, ∑ k ∈ J, ∑ j ∈ cols, ∑ l ∈ J,
              ∑ r ∈ D k i, ∑ s ∈ D l j, G i j r s :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
          refine Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => ?_)
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- Apply the band estimate before taking absolute values across the two
divisor bands. -/
private theorem sum_fullDivisorForm_le (hmem : mem_idealDivisorsStatement)
    (hcard : idealDivisors_cardStatement) {S : Set (Ideal Integer)} {A L Y : ℝ}
    (rows : Finset (Band S A)) (cols : Finset (Band S L)) (z : Band S L → ℂ)
    (a : NonzeroIdeal) (hY : ∀ i ∈ cols, q i.val.val ≤ Y)
    (F : Band S A → NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → NonzeroIdeal → ℂ)
    (B : ℝ) (hB : ∀ k l : ℕ, bandSum a rows cols (bandDivisors hcard k)
      (bandDivisors hcard l) z (fun i => star (z i)) F ≤ B) :
    ‖∑ h ∈ rows, fullDivisorForm cols z (rowProduct a h.val) (F h)‖ ≤
      ((dyadicIndex Y : ℝ) + 1) ^ 2 * B := by
  let J := Finset.range (dyadicIndex Y + 1)
  let G (h : Band S A) (k l : ℕ) := divisorForm cols z (rowProduct a h.val) (bandDivisors hcard k).family
    (bandDivisors hcard l).family (F h)
  calc
    _ = ‖∑ h ∈ rows, ∑ k ∈ J, ∑ l ∈ J, G h k l‖ := by
      congr 1
      exact Finset.sum_congr rfl fun h _ => fullDivisorForm_split hmem hcard cols z (rowProduct a h.val) hY (F h)
    _ = ‖∑ k ∈ J, ∑ l ∈ J, ∑ h ∈ rows, G h k l‖ := by
      congr 1
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
    _ ≤ ∑ k ∈ J, ∑ l ∈ J, ∑ h ∈ rows, ‖G h k l‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro k _
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum fun l _ => norm_sum_le _ _
    _ ≤ ∑ _k ∈ J, ∑ _l ∈ J, B := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro l hl
      have hb := hB k l
      unfold bandSum at hb
      dsimp only [G, divisorForm]
      exact hb
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, J, Finset.card_range, Nat.cast_add, Nat.cast_one]
      ring

private theorem rowProduct_assoc (a b c : NonzeroIdeal) :
    rowProduct (rowProduct a b) c = rowProduct a (rowProduct b c) := by
  apply Subtype.ext
  simp only [rowProduct_val, mul_assoc]

private theorem sum_fibers_norm_le {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (labels : Finset κ)
    (label : ι → κ) (hlabel : ∀ x ∈ s, label x ∈ labels)
    (F : ι → ℂ) (B : κ → ℝ)
    (hB : ∀ k ∈ labels, ‖∑ x ∈ s.filter (fun x => label x = k), F x‖ ≤ B k) :
    ‖∑ x ∈ s, F x‖ ≤ ∑ k ∈ labels, B k := by
  rw [← Finset.sum_fiberwise_of_maps_to hlabel F]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hB)

private structure GoodFactors (S : Set (Ideal Integer)) (a : NonzeroIdeal) where
  excluded : NonzeroIdeal
  good : NonzeroIdeal
  product_eq : rowProduct excluded good = a
  isGood : IsGood S good.val
  squarefree : IsSquarefree good

private theorem exists_goodFactors (hgood : squarefree_good_partStatement)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} (hs : ValidExclusions moduli S)
    (a : SieveStepExpansionSpec.SquarefreeIdeal) :
    ∃ fs : GoodFactors S a.val, fs.excluded.val ∈ excludedProducts hs := by
  obtain ⟨f, h, heq, hf, _, _, hg, hsq⟩ := hgood hs a.val a.property
  exact ⟨⟨f, h, Subtype.ext ((rowProduct_val f h).trans heq), hg, hsq⟩, hf⟩

set_option maxHeartbeats 800000 in
/-- Group the rows by the excluded part and by the norm band of the
remaining good part. Multiplication by the fixed excluded part recovers
the original row. -/
private theorem good_rows_norm_le (hgood : squarefree_good_partStatement)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} (hs : ValidExclusions moduli S)
    (as : Finset SieveStepExpansionSpec.SquarefreeIdeal)
    (P : NonzeroIdeal → Prop) (hP : ∀ a ∈ as, P a.val)
    (F : NonzeroIdeal → ℂ) (B : ℕ → ℝ) (T : ℝ)
    (hT : ∀ bands : Finset ℕ, ∑ k ∈ bands, B k ≤ T)
    (hB : ∀ k (f : NonzeroIdeal) (rows : Finset (Band S ((2 : ℝ) ^ k))),
      (∀ h ∈ rows, P (rowProduct f h.val)) →
      ‖∑ h ∈ rows, F (rowProduct f h.val)‖ ≤ B k) :
    ‖∑ a ∈ as, F a.val‖ ≤ (excludedProducts hs).card * T := by
  let fs (a : SieveStepExpansionSpec.SquarefreeIdeal) := (exists_goodFactors hgood hs a).choose
  let index (a : SieveStepExpansionSpec.SquarefreeIdeal) := dyadicIndex (q (fs a).good.val)
  calc
    _ ≤ ∑ _f ∈ excludedProducts hs, T := by
      refine sum_fibers_norm_le as (excludedProducts hs) (fun a => (fs a).excluded.val)
        ?_ (fun a => F a.val) (fun _ => T) ?_
      · exact fun a _ => (exists_goodFactors hgood hs a).choose_spec
      · intro f hf
        let sub := as.filter (fun a => (fs a).excluded.val = f)
        apply le_trans (b := ∑ k ∈ sub.image index, B k) _ (hT _)
        refine sum_fibers_norm_le sub (sub.image index) index ?_ (fun a => F a.val) B ?_
        · exact fun a ha => Finset.mem_image_of_mem index ha
        · intro k hk
          let block := sub.filter (fun a => index a = k)
          let toRow (a : block) : Band S ((2 : ℝ) ^ k) :=
            ⟨(fs a.val).good, (fs a.val).isGood, (fs a.val).squarefree, by
              have h := (Finset.mem_filter.mp a.property).2
              exact h ▸ dyadicIndex_spec (q_ge_one (fs a.val).good)⟩
          have heq (a : block) : rowProduct ⟨f, by
              intro h
              have h' := (Finset.mem_filter.mp (Finset.mem_filter.mp a.property).1).2
              exact (fs a.val).excluded.property (h'.trans h)⟩ (toRow a).val = a.val.val := by
            have h' := (Finset.mem_filter.mp (Finset.mem_filter.mp a.property).1).2
            exact (congrArg (fun e => rowProduct e (fs a.val).good) (Subtype.ext h')).symm.trans
              (fs a.val).product_eq
          by_cases hn : block.Nonempty
          · obtain ⟨a₁, ha₁⟩ := hn
            have hf0 : f ≠ ⊥ := by
              have h' := (Finset.mem_filter.mp (Finset.mem_filter.mp ha₁).1).2
              exact h' ▸ (fs a₁).excluded.property
            let f' : NonzeroIdeal := ⟨f, hf0⟩
            have hinj : Function.Injective toRow := by
              intro a b hab
              have heq' : rowProduct f' (toRow a).val = rowProduct f' (toRow b).val :=
                congrArg (fun h : Band S ((2 : ℝ) ^ k) => rowProduct f' h.val) hab
              rw [heq a, heq b] at heq'
              exact Subtype.ext (Subtype.ext heq')
            let e : block ↪ Band S ((2 : ℝ) ^ k) := ⟨toRow, hinj⟩
            let rows := block.attach.map e
            have hr (h : Band S ((2 : ℝ) ^ k)) (hh : h ∈ rows) :
                P (rowProduct f' h.val) := by
              change h ∈ block.attach.map e at hh
              obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hh
              change P (rowProduct f' (toRow a).val)
              rw [heq a]
              exact hP a.val (Finset.mem_filter.mp (Finset.mem_filter.mp a.property).1).1
            calc
              _ = ‖∑ h ∈ rows, F (rowProduct f' h.val)‖ := by
                congr 1
                change ∑ a ∈ block, F a.val = _
                rw [← Finset.sum_attach block, show rows = block.attach.map e from rfl, Finset.sum_map]
                exact Finset.sum_congr rfl fun a _ => congrArg F (heq a).symm
              _ ≤ _ := hB k f' rows hr
          · have he : block = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
            have hz := hB k unitIdeal ∅ (by simp)
            rw [Finset.sum_empty, norm_zero] at hz
            simpa [show sub.filter (fun a => index a = k) = ∅ from he] using hz
    _ = _ := by simp [nsmul_eq_mul]

-- The frozen band-cost propositions use a natural exponent. Separation
-- and the all-length induction hypothesis give the real loss needed here.
private def dividedErrorCost (M N K β δ : ℝ) : ℝ :=
  ((dyadicIndex (2 * N) : ℝ) + 1) ^ 2 *
    (((dyadicIndex K : ℝ) + 17) * (2 * M * N) ^ δ * errorSize M K β)

private theorem bandCost_nonneg {M K L β δ : ℝ} (hM : 0 < M) (hK : 0 < K)
    (hL : 0 < L) (k : ℕ) : 0 ≤ bandCost M L K β δ k := by
  dsimp [bandCost, errorSize]
  split_ifs
  · positivity
  · exact mul_nonneg (by positivity) (tailDecay_nonneg (by positivity) hK)

private theorem scaled_bandCost_sum {M N L K β δ C m : ℝ} (hM : 0 < M) (hL : 1 ≤ L)
    (hLN : L ≤ N) (hK : 1 ≤ K) (hKM : K ≤ M) (hβ : (1 / 2 : ℝ) ≤ β)
    (hβ' : β ≤ 2) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hC : 0 ≤ C) (hm : 0 ≤ m)
    (bands : Finset ℕ) :
    (∑ k ∈ bands, ((dyadicIndex (2 * N) : ℝ) + 1) ^ 2 *
      (C * bandCost M L K β δ k * m)) ≤ C * dividedErrorCost M N K β δ * m := by
  have hB := bandCost_sum hM hL hLN hK hKM hβ hβ' hδ hδ' bands
  simp_rw [show ∀ k, ((dyadicIndex (2 * N) : ℝ) + 1) ^ 2 *
      (C * bandCost M L K β δ k * m) =
      (C * ((dyadicIndex (2 * N) : ℝ) + 1) ^ 2 * m) * bandCost M L K β δ k
        from fun _ => by ring, ← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left hB (by positivity)).trans_eq
  unfold dividedErrorCost
  ring

private theorem divisorMass_nonneg {S : Set (Ideal Integer)} {L : ℝ}
    (cols : Finset (Band S L)) (z : Band S L → ℂ) : 0 ≤ divisorMass cols z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem norm_lt_band_upper {S : Set (Ideal Integer)} {L : ℝ} (i : Band S L) :
    q i.val.val < 2 * L :=
  i.property.2.2.2

private theorem errorSize_nonneg {M K β : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K) :
    0 ≤ errorSize M K β := by unfold errorSize; positivity

set_option maxHeartbeats 1300000 in
private theorem direct_finite_rows_le
    (hmem : mem_idealDivisorsStatement) (hcard : idealDivisors_cardStatement)
    (hgood : squarefree_good_partStatement) (hband : directBandStatement)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} (hs : ValidExclusions moduli S)
    {β : ℝ} (hβ : (1 / 2 : ℝ) ≤ β) (hβ' : β ≤ 2) (hInd : InductionBound S β)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (W : ℝ → ℝ) (hW : IsWeight W) :
    ∃ C > 0, ∀ {M N L K : ℝ}, 0 < M → N ≤ M → 1 ≤ L → L ≤ N → 1 ≤ K → K ≤ M →
      ∀ (cols : Finset (Band S L)) (z : Band S L → ℂ) (v : NonzeroIdeal)
        (as : Finset SieveStepExpansionSpec.SquarefreeIdeal),
        (∀ a ∈ as, q a.val.val ≤ K) →
        ‖∑ a ∈ as, fullDivisorForm cols z a.val (directErrorKernel W M a.val v)‖ ≤
          (excludedProducts hs).card * (C * dividedErrorCost M N K β δ * divisorMass cols z) := by
  obtain ⟨C, hC, hband⟩ := hband hs hInd δ hδ W hW
  refine ⟨C, hC, ?_⟩
  intro M N L K hM hNM hL hLN hK hKM cols z v as has
  let m := divisorMass cols z
  let B (k : ℕ) := ((dyadicIndex (2 * N) : ℝ) + 1) ^ 2 * (C * bandCost M L K β δ k * m)
  refine good_rows_norm_le hgood hs as (fun a => q a.val ≤ K) has
    (fun a => fullDivisorForm cols z a (directErrorKernel W M a v)) B _ ?_ ?_
  · exact scaled_bandCost_sum hM hL hLN hK hKM hβ hβ' hδ.le hδ' hC.le
      (divisorMass_nonneg cols z)
  · intro k f rows hr
    by_cases hn : rows.Nonempty
    · obtain ⟨h, hh⟩ := hn
      let A : ℝ := 2 ^ k
      have hA : 1 ≤ A := dyadic_ge_one _
      have hA0 : 0 < A := by positivity
      have hL0 : 0 < L := by positivity
      have hAK : A ≤ K := calc
        A ≤ q h.val.val := h.property.2.2.1
        _ ≤ q (rowProduct f h.val).val := by
          rw [q_rowProduct]
          exact le_mul_of_one_le_left (q_pos h.val).le (q_ge_one f)
        _ ≤ K := hr h hh
      refine sum_fullDivisorForm_le hmem hcard (Y := 2 * N) rows cols z f
        (fun i _ => (norm_lt_band_upper i).le.trans (by gcongr))
        (fun h => directErrorKernel W M (rowProduct f h.val) v) _ ?_
      intro k₁ k₂
      refine (hband hM hA hL (by positivity) (by positivity) f v rows cols
        (bandDivisors hcard k₁) (bandDivisors hcard k₂) z (fun j => star (z j))
        (fun i _ => (norm_star (z i)).le)).trans ?_
      have hd := direct_band_cost (β := β) (hLN.trans hNM) hA0 le_rfl (hAK.trans hKM) hβ
      change L + A ^ β ≤ errorSize M A β at hd
      calc
        _ ≤ C * (2 * A * L) ^ δ * errorSize M A β * m :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity))
            (divisorMass_nonneg cols z)
        _ = C * bandCost M L K β δ k * m := by simp [bandCost, A, hAK, mul_assoc]
    · have he : rows = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      have hm := divisorMass_nonneg cols z
      have hb := bandCost_nonneg (β := β) (δ := δ) hM
        (zero_lt_one.trans_le hK) (zero_lt_one.trans_le hL) k
      simp only [he, Finset.sum_empty, norm_zero]
      dsimp [B, m]
      positivity

private def dualErrorKernel (raw : Bool) (W : ℝ → ℝ) (M : ℝ) (a e : NonzeroIdeal) :=
  if raw then rawTailKernel W M a e else retainedErrorKernel W M a e

private def dualRowCondition (raw : Bool) (K : ℝ) (e t a₀ : NonzeroIdeal) : Prop :=
  if raw then K / q e.val < q (rowProduct t a₀).val
  else q a₀.val * q e.val / q t.val ≤ K

set_option maxHeartbeats 2200000 in
private theorem dual_finite_rows_fixed_t_le
    (hmem : mem_idealDivisorsStatement) (hcard : idealDivisors_cardStatement)
    (hgood : squarefree_good_partStatement) (hret : retainedDualBandStatement)
    (htail : rawTailBandStatement)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} (hs : ValidExclusions moduli S)
    {β : ℝ} (hβ : (1 / 2 : ℝ) ≤ β) (hβ' : β ≤ 2) (hInd : InductionBound S β)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (W : ℝ → ℝ) (hW : IsWeight W) :
    ∃ C > 0, ∀ {M N L K : ℝ}, 0 < M → 1 ≤ L → L ≤ N → 1 ≤ K → K ≤ M →
      ∀ (cols : Finset (Band S L)) (z : Band S L → ℂ) (e t : NonzeroIdeal),
        t.val ∣ e.val → L ^ 2 * q e.val / M ≤ 4 * K / q e.val →
        ∀ (raw : Bool) (as : Finset SieveStepExpansionSpec.SquarefreeIdeal),
        (∀ a₀ ∈ as, dualRowCondition raw K e t a₀.val) →
        ‖∑ a₀ ∈ as, fullDivisorForm cols z (rowProduct (rowProduct e t) a₀.val)
          (dualErrorKernel raw W M (rowProduct t a₀.val) e)‖ ≤
          (excludedProducts hs).card * (C * dividedErrorCost M N K β δ * divisorMass cols z) := by
  obtain ⟨C₁, hC₁, hret⟩ := hret hs hInd δ hδ W hW
  obtain ⟨C₂, hC₂, htail⟩ := htail hs hInd δ hδ W hW
  let C := C₁ + C₂
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro M N L K hM hL hLN hK hKM cols z e t hte hJ raw as has
  let m := divisorMass cols z
  let B (k : ℕ) := ((dyadicIndex (2 * N) : ℝ) + 1) ^ 2 * (C * bandCost M L K β δ k * m)
  have hm := divisorMass_nonneg cols z
  have hK0 : 0 < K := by positivity
  have hL0 : 0 < L := by positivity
  refine good_rows_norm_le hgood hs as (dualRowCondition raw K e t) has
    (fun a => fullDivisorForm cols z (rowProduct (rowProduct e t) a)
      (dualErrorKernel raw W M (rowProduct t a) e)) B _ ?_ ?_
  · exact scaled_bandCost_sum hM hL hLN hK hKM hβ hβ' hδ.le hδ' hC.le hm
  · intro k f rows hr
    by_cases hn : rows.Nonempty
    · let A : ℝ := 2 ^ k
      have hA : 1 ≤ A := dyadic_ge_one _
      have hA0 : 0 < A := by positivity
      have hhY (i : Band S L) (_hi : i ∈ cols) : q i.val.val ≤ 2 * N :=
        (norm_lt_band_upper i).le.trans (by gcongr)
      simp_rw [← rowProduct_assoc t f, ← rowProduct_assoc (rowProduct e t) f]
      refine sum_fullDivisorForm_le hmem hcard rows cols z (rowProduct (rowProduct e t) f)
        hhY (fun h => dualErrorKernel raw W M (rowProduct (rowProduct t f) h.val) e) _ ?_
      intro k₁ k₂
      have hZ : ∀ i ∈ cols, ‖star (z i)‖ ≤ ‖z i‖ := fun i _ => (norm_star (z i)).le
      have hB := dual_band_cost (β := β) hM hL0 (q_ge_one e) (q_ge_one t) hA0
      change dualEnvelope M L A e t * (L + A ^ β) ≤ errorSize M A β at hB
      have hEnv : 0 ≤ dualEnvelope M L A e t := by
        unfold dualEnvelope
        exact mul_nonneg (by have := q_pos e; positivity)
          (le_min zero_le_one (Real.sqrt_nonneg _))
      cases raw
      · obtain ⟨h, hh⟩ := hn
        have hhA : A ≤ q (rowProduct f h.val).val := by
          rw [q_rowProduct]
          exact h.property.2.2.1.trans
            (le_mul_of_one_le_left (q_pos h.val).le (q_ge_one f))
        have hte' := divides_norm_le (Ideal.dvd_iff_le.mp hte : e.val ≤ t.val)
        have hr' : q (rowProduct f h.val).val * q e.val / q t.val ≤ K := hr h hh
        -- Compare the retained row norm with the reduction cutoff.
        have hAK : A ≤ K := by
          refine hhA.trans (le_trans ?_ hr')
          apply (le_div_iff₀ (q_pos t)).2
          exact mul_le_mul_of_nonneg_left hte' (q_pos (rowProduct f h.val)).le
        simp only [dualErrorKernel, Bool.false_eq_true, ite_false]
        refine (hret hM hA hL (dyadic_ge_one k₁) (dyadic_ge_one k₂) e t f rows cols
          (bandDivisors hcard k₁) (bandDivisors hcard k₂) z (fun i => star (z i)) hZ).trans ?_
        have hc : C₁ ≤ C := by unfold C; linarith
        calc
          _ = C₁ * (2 * A * L) ^ δ * (dualEnvelope M L A e t * (L + A ^ β)) * m := by
            change C₁ * dualEnvelope M L A e t * (2 * A * L) ^ δ * (L + A ^ β) * m = _
            ring
          _ ≤ C * (2 * A * L) ^ δ * errorSize M A β * m := by gcongr
          _ = C * bandCost M L K β δ k * m := by simp [bandCost, A, hAK, mul_assoc]
      · have hraw (h : Band S A) (hh : h ∈ rows) :
            K / q e.val < q (rowProduct (rowProduct t f) h.val).val := by
          rw [rowProduct_assoc]
          exact hr h hh
        simp only [dualErrorKernel, ite_true]
        refine (htail hM hA hL (dyadic_ge_one k₁) (dyadic_ge_one k₂) hK0 e t f rows cols
          (bandDivisors hcard k₁) (bandDivisors hcard k₂) z (fun i => star (z i)) hZ hJ hraw).trans ?_
        have hc : C₂ ≤ C := by unfold C; linarith
        have hD : 0 ≤ tailDecay A K := tailDecay_nonneg hA0.le hK0
        have hd : tailDecay A K ≤ if A ≤ K then 1 else tailDecay A K := by
          split_ifs
          · exact tailDecay_le_one hA0.le hK0
          · rfl
        calc
          _ = C₂ * (2 * A * L) ^ δ * (dualEnvelope M L A e t * (L + A ^ β)) *
                tailDecay A K * m := by
            change C₂ * dualEnvelope M L A e t * tailDecay A K * (2 * A * L) ^ δ *
              (L + A ^ β) * m = _
            ring
          _ ≤ C * (2 * A * L) ^ δ * errorSize M A β *
                (if A ≤ K then 1 else tailDecay A K) * m := by
            have hErr := errorSize_nonneg (β := β) hM.le hA0.le
            gcongr
          _ = C * bandCost M L K β δ k * m := by unfold bandCost A; ring
    · have he : rows = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
      have hb := bandCost_nonneg (β := β) (δ := δ) hM hK0 hL0 k
      simp only [he, Finset.sum_empty, norm_zero]
      dsimp [B, m]
      positivity

private def dualRowForm {S : Set (Ideal Integer)} {L : ℝ}
    (cols : Finset (Band S L)) (z : Band S L → ℂ)
    (raw : Bool) (W : ℝ → ℝ) (M : ℝ) (e a : NonzeroIdeal) : ℂ :=
  fullDivisorForm cols z (rowProduct e a) (dualErrorKernel raw W M a e)

set_option maxHeartbeats 1000000 in
private theorem dual_finite_rows_le (hmem : mem_idealDivisorsStatement)
    (hcard : idealDivisors_cardStatement)
    (hsplit : rows_split_dualStatement)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} (hs : ValidExclusions moduli S)
    {M N L K β δ C : ℝ} {W : ℝ → ℝ} (cols : Finset (Band S L)) (z : Band S L → ℂ)
    {e : NonzeroIdeal} (he : IsSquarefree e)
    (raw : Bool) (as : Finset SieveStepExpansionSpec.SquarefreeIdeal)
    (has : ∀ a ∈ as, if raw then K < q a.val.val else q a.val.val ≤ K)
    (hB : ∀ t : NonzeroIdeal, t.val ∣ e.val →
      ∀ rs : Finset SieveStepExpansionSpec.SquarefreeIdeal,
      (∀ a₀ ∈ rs, dualRowCondition raw K e t a₀.val) →
      ‖∑ a₀ ∈ rs, fullDivisorForm cols z (rowProduct (rowProduct e t) a₀.val)
          (dualErrorKernel raw W M (rowProduct t a₀.val) e)‖ ≤
        (excludedProducts hs).card * (C * dividedErrorCost M N K β δ * divisorMass cols z)) :
    ‖∑ a ∈ as, dualRowForm cols z raw W M e (squarefreeTwist e a).val‖ ≤
      (idealDivisorCount e : ℝ) *
        ((excludedProducts hs).card * (C * dividedErrorCost M N K β δ * divisorMass cols z)) := by
  let a (x : SieveStepExpansionSpec.SquarefreeIdeal) := squarefreeTwist e x
  let t (x : SieveStepExpansionSpec.SquarefreeIdeal) := gcdIdeal (a x).val e
  let a₀ (x : SieveStepExpansionSpec.SquarefreeIdeal) := SieveStepExpansionSpec.residual (t x) (a x).val
  have ha (x : SieveStepExpansionSpec.SquarefreeIdeal) :
      rowProduct (t x) (a₀ x) = (a x).val :=
    Subtype.ext ((rowProduct_val _ _).trans (hsplit e he (a x)).1)
  have ht (x : SieveStepExpansionSpec.SquarefreeIdeal) : (t x).val ∣ e.val :=
    (hsplit e he (a x)).2.1
  let good (x : SieveStepExpansionSpec.SquarefreeIdeal) :
      SieveStepExpansionSpec.SquarefreeIdeal :=
    ⟨a₀ x, (hsplit e he (a x)).2.2.1⟩
  let F (x : SieveStepExpansionSpec.SquarefreeIdeal) := dualRowForm cols z raw W M e (a x).val
  let B : ℝ := (excludedProducts hs).card * (C * dividedErrorCost M N K β δ * divisorMass cols z)
  calc
    _ ≤ ∑ _v ∈ idealDivisors e, B := by
      refine sum_fibers_norm_le as (idealDivisors e) t ?_ F (fun _ => B) ?_
      · exact fun x _ => (hmem _ _).2 (Ideal.dvd_iff_le.mp (ht x))
      · intro v hv
        let sub := as.filter (fun x => t x = v)
        have hvd := Ideal.dvd_iff_le.mpr ((hmem _ _).1 hv)
        have hEq (x : SieveStepExpansionSpec.SquarefreeIdeal) (hx : x ∈ sub) :
            rowProduct v (good x).val = (a x).val := by
          rw [← (Finset.mem_filter.mp hx).2]
          exact ha x
        have hInj : Set.InjOn good (↑sub : Set SieveStepExpansionSpec.SquarefreeIdeal) := by
          intro x hx y hy hxy
          apply (ZSieveStepExpansion.squarefreeTwist_involutive e).injective
          apply Subtype.ext
          rw [← hEq x hx, ← hEq y hy, hxy]
        have hcond (x : SieveStepExpansionSpec.SquarefreeIdeal) (hx : x ∈ sub) :
            dualRowCondition raw K e v (good x).val := by
          have hCut := has x (Finset.mem_filter.mp hx).1
          have hNorm := ZSieveStepExpansion.squarefreeTwist_norm_quotient (a x) e he
          rw [show squarefreeTwist e (a x) = x from
            ZSieveStepExpansion.squarefreeTwist_involutive e x] at hNorm
          change q x.val.val = q (good x).val.val * q e.val / q (t x).val at hNorm
          rw [(Finset.mem_filter.mp hx).2] at hNorm
          cases raw
          · change q (good x).val.val * q e.val / q v.val ≤ K
            exact hNorm ▸ hCut
          · change K / q e.val < q (rowProduct v (good x).val).val
            rw [hEq x hx]
            have htv0 := q_pos v
            have he0 := q_pos e
            have hxq : K < q x.val.val := hCut
            apply (div_lt_iff₀ he0).2
            calc
              K < q x.val.val := hxq
              _ = q (good x).val.val * q e.val / q v.val := hNorm
              _ ≤ q v.val * q (good x).val.val * q e.val := by
                rw [mul_assoc]
                apply (div_le_iff₀ htv0).2
                have hv1 := q_ge_one v
                nlinarith [mul_nonneg (sub_nonneg.mpr hv1)
                  (mul_nonneg (q_pos (good x).val).le he0.le),
                  mul_nonneg (sub_nonneg.mpr hv1)
                    (mul_nonneg (mul_nonneg htv0.le (q_pos (good x).val).le) he0.le)]
              _ = q (a x).val.val * q e.val := by rw [← hEq x hx, q_rowProduct]
        let rows := sub.image good
        have hrows (y : SieveStepExpansionSpec.SquarefreeIdeal) (hy : y ∈ rows) :
            dualRowCondition raw K e v y.val := by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          exact hcond x hx
        calc
          _ = ‖∑ y ∈ rows, fullDivisorForm cols z (rowProduct (rowProduct e v) y.val)
                (dualErrorKernel raw W M (rowProduct v y.val) e)‖ := by
            apply congrArg (fun x : ℂ => ‖x‖)
            change ∑ x ∈ sub, F x = _
            rw [show rows = sub.image good from rfl, Finset.sum_image hInj]
            apply Finset.sum_congr rfl
            intro x hx
            rw [rowProduct_assoc, hEq x hx]
            rfl
          _ ≤ _ := hB v hvd rows hrows
    _ = _ := by simp [B, nsmul_eq_mul, hcard e]

private def factoredDualTerm (raw : Bool) (W : ℝ → ℝ) (M : ℝ)
    (b c e : NonzeroIdeal) (a : SieveStepExpansionSpec.SquarefreeIdeal) : ℂ :=
  dualWeightFactor M b c e *
    factoredDualRow W M b c e a (if raw then radialSum else SieveStepExpansionSpec.radialRemainder)

private theorem dualRowForm_eq (hmul : pairCharacter_mulStatement)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} (hs : ValidExclusions moduli S)
    {L : ℝ} (cols : Finset (Band S L)) (z : Band S L → ℂ)
    (raw : Bool) (W : ℝ → ℝ) (M : ℝ) (e : NonzeroIdeal)
    (a : SieveStepExpansionSpec.SquarefreeIdeal) :
    columnForm cols z (fun b c => factoredDualTerm raw W M b c e a) =
      (idealMobius e : ℂ) * dualRowForm cols z raw W M e a.val := by
  simp only [dualRowForm, fullDivisorForm_eq_columnForm, columnForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold factoredDualTerm dualWeightFactor factoredDualRow independentDivisors
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [hmul hs i.property.1 j.property.1 e a.val _ (rowProduct_val _ _)]
  have he : (q e.val : ℂ) ≠ 0 := by exact_mod_cast (q_pos e).ne'
  have hq : (Real.sqrt (q i.val.val * q j.val.val) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (mul_pos (q_pos _) (q_pos _))).ne'
  cases raw <;>
    simp only [dualErrorKernel, Bool.false_eq_true, ite_false, ite_true, rawTailKernel,
      retainedErrorKernel, SieveStepExpansionSpec.radialRemainder,
      SieveStepExpansionSpec.dualScale, SieveStepBandEstimateSpec.dualScale,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul] <;>
    field_simp

private theorem norm_mobius_mul_le (a : NonzeroIdeal) (x : ℂ) :
    ‖(idealMobius a : ℂ) * x‖ ≤ ‖x‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_mobius a)

private def directRowTerm (W : ℝ → ℝ) (M : ℝ) (a v b c : NonzeroIdeal) : ℂ :=
  pairCharacter b c a *
    independentDivisors b c (fun R =>
      SieveStepExpansionSpec.radialRemainder (fun x => (W x : ℂ))
        (Real.sqrt (M / q a.val) / (R * q v.val)))

private theorem directRowForm_eq {S : Set (Ideal Integer)} {L : ℝ}
    (cols : Finset (Band S L)) (z : Band S L → ℂ)
    (W : ℝ → ℝ) (M : ℝ) (a v : NonzeroIdeal) :
    columnForm cols z (directRowTerm W M a v) =
      fullDivisorForm cols z a (directErrorKernel W M a v) := by
  rw [fullDivisorForm_eq_columnForm]
  rfl

private theorem columnForm_const_mul {S : Set (Ideal Integer)} {L : ℝ}
    (cols : Finset (Band S L)) (z : Band S L → ℂ)
    (c : ℂ) (F : NonzeroIdeal → NonzeroIdeal → ℂ) :
    columnForm cols z (fun i j => c * F i j) = c * columnForm cols z F := by
  simp only [columnForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem factoredDirect_bound (hsmall : mem_smallSquarefreeStatement)
    {S : Set (Ideal Integer)} {L M K B : ℝ} {W : ℝ → ℝ}
    (cols : Finset (Band S L)) (z : Band S L → ℂ) (d : NonzeroIdeal)
    (hband : ∀ v ∈ idealDivisors d, ∀ as : Finset SieveStepExpansionSpec.SquarefreeIdeal,
      (∀ a ∈ as, q a.val.val ≤ K) →
      ‖∑ a ∈ as, fullDivisorForm cols z a.val (directErrorKernel W M a.val v)‖ ≤ B)
    (hcard : idealDivisors_cardStatement) :
    ‖columnForm cols z (factoredDirect W M K d)‖ ≤ (idealDivisorCount d : ℝ) * B := by
  let rows := (smallSquarefree K).filter (fun a => Coprime a.val.val d.val)
  have heq (b c : NonzeroIdeal) :
      factoredDirect W M K d b c = ∑ v ∈ idealDivisors d, (idealMobius v : ℂ) *
        ∑ a ∈ rows, directRowTerm W M a.val v b c := by
    unfold factoredDirect
    rw [← Finset.sum_filter]
    simp only [Finset.mul_sum, rows, directRowTerm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  have hrows (a : SieveStepExpansionSpec.SquarefreeIdeal) (ha : a ∈ rows) : q a.val.val ≤ K :=
    (hsmall K a).1 (Finset.mem_filter.mp ha).1
  rw [show factoredDirect W M K d = _ from funext fun b => funext (heq b)]
  simp only [columnForm_sum, columnForm_const_mul, directRowForm_eq]
  calc
    _ ≤ ∑ v ∈ idealDivisors d, B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv =>
        (norm_mobius_mul_le _ _).trans (hband v hv rows hrows))
    _ = _ := by simp [nsmul_eq_mul, hcard d]

private theorem factoredDualRetained_bound (hmul : pairCharacter_mulStatement)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} (hs : ValidExclusions moduli S)
    {L M K B : ℝ} {W : ℝ → ℝ} (cols : Finset (Band S L)) (z : Band S L → ℂ)
    (d : NonzeroIdeal)
    (hB : ∀ e ∈ idealDivisors d,
      ‖∑ a ∈ smallSquarefree K, dualRowForm cols z false W M e (squarefreeTwist e a).val‖ ≤ B)
    (hcard : idealDivisors_cardStatement) :
    ‖columnForm cols z (factoredRetained W M K d)‖ ≤ (idealDivisorCount d : ℝ) * B := by
  have heq (b c : NonzeroIdeal) :
      factoredRetained W M K d b c =
        ∑ e ∈ idealDivisors d, ∑ a ∈ smallSquarefree K,
          factoredDualTerm false W M b c e (squarefreeTwist e a) := by
    simp [factoredRetained, factoredDualTerm, Finset.mul_sum]
  rw [show factoredRetained W M K d = _ from funext fun b => funext (heq b)]
  simp_rw [columnForm_sum, dualRowForm_eq hmul hs, ← Finset.mul_sum]
  calc
    _ ≤ ∑ e ∈ idealDivisors d, B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun e he =>
        (norm_mobius_mul_le _ _).trans (hB e he))
    _ = _ := by simp [nsmul_eq_mul, hcard d]

private theorem factoredDualTail_bound (hmul : pairCharacter_mulStatement)
    (hsum : factoredTail_summableStatement)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} (hs : ValidExclusions moduli S)
    {L M K B : ℝ} {W : ℝ → ℝ} (hW : IsWeight W) (hM : 0 < M)
    (cols : Finset (Band S L)) (z : Band S L → ℂ) (d : NonzeroIdeal)
    (hB : ∀ e ∈ idealDivisors d,
      ∀ as : Finset {a : SieveStepExpansionSpec.SquarefreeIdeal // a ∉ smallSquarefree K},
        ‖∑ a ∈ as, dualRowForm cols z true W M e (squarefreeTwist e a.val).val‖ ≤ B)
    (hcard : idealDivisors_cardStatement) :
    ‖columnForm cols z (factoredTail W M K d)‖ ≤ (idealDivisorCount d : ℝ) * B := by
  let ρ := {a : SieveStepExpansionSpec.SquarefreeIdeal // a ∉ smallSquarefree K}
  let F (e : NonzeroIdeal) (a : ρ) (b c : NonzeroIdeal) :=
    factoredDualTerm true W M b c e (squarefreeTwist e a.val)
  have hsumm (e : NonzeroIdeal) (i j : Band S L) :
      Summable fun a : ρ =>
        factoredDualRow W M i.val j.val e (squarefreeTwist e a.val) radialSum :=
    (hsum hs W hW M hM K i.val j.val e i.property.1 j.property.1).of_norm
  have hF (e : NonzeroIdeal) (i j : Band S L) :
      Summable fun a : ρ => F e a i.val j.val :=
    (hsumm e i j).mul_left _
  have heq (i j : Band S L) :
      factoredTail W M K d i.val j.val =
        ∑ e ∈ idealDivisors d, ∑' a : ρ, F e a i.val j.val := by
    unfold factoredTail
    apply Finset.sum_congr rfl
    intro e _
    rw [← (hsumm e i j).tsum_mul_left]
    rfl
  have hcolumn :
      columnForm cols z (factoredTail W M K d) =
        columnForm cols z (fun b c => ∑ e ∈ idealDivisors d, ∑' a : ρ, F e a b c) := by
    unfold columnForm
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (fun x => z i * star (z j) * x) (heq i j)
  rw [hcolumn]
  simp_rw [columnForm_sum]
  calc
    _ ≤ ∑ e ∈ idealDivisors d, B := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro e he
      apply columnForm_norm_tsum_le cols z (F e) (fun i _ j _ => hF e i j)
      intro as
      simp_rw [F, dualRowForm_eq hmul hs, ← Finset.mul_sum]
      exact (norm_mobius_mul_le _ _).trans (hB e he as)
    _ = _ := by simp [nsmul_eq_mul, hcard d]

private theorem divisorCount_ge_one (hmem : mem_idealDivisorsStatement)
    (hcard : idealDivisors_cardStatement) (d : NonzeroIdeal) :
    1 ≤ (idealDivisorCount d : ℝ) := by
  have h : unitIdeal ∈ idealDivisors d := (hmem _ _).2 (by
    change d.val ≤ 1
    rw [Ideal.one_eq_top]
    exact le_top)
  rw [← hcard]
  exact_mod_cast Finset.card_pos.mpr ⟨unitIdeal, h⟩

private theorem columnForm_sub (S : Set (Ideal Integer)) {L : ℝ}
    (cols : Finset (Band S L)) (z : Band S L → ℂ)
    (F G : NonzeroIdeal → NonzeroIdeal → ℂ) :
    columnForm cols z (fun b c => F b c - G b c) =
      columnForm cols z F - columnForm cols z G := by
  simp only [columnForm, mul_sub, Finset.sum_sub_distrib]

private theorem columnForm_add (S : Set (Ideal Integer)) {L : ℝ}
    (cols : Finset (Band S L)) (z : Band S L → ℂ)
    (F G : NonzeroIdeal → NonzeroIdeal → ℂ) :
    columnForm cols z (fun b c => F b c + G b c) =
      columnForm cols z F + columnForm cols z G := by
  simp only [columnForm, mul_add, Finset.sum_add_distrib]

set_option maxHeartbeats 1100000 in
private theorem factored_form_bound
    (hmem : mem_idealDivisorsStatement) (hcard : idealDivisors_cardStatement)
    (hsmall : mem_smallSquarefreeStatement)
    (hsplit : rows_split_dualStatement) (hmul : pairCharacter_mulStatement)
    (hsum : factoredTail_summableStatement) (hgood : squarefree_good_partStatement)
    (hdir : directBandStatement) (hret : retainedDualBandStatement) (htail : rawTailBandStatement)
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)} (hs : ValidExclusions moduli S)
    {β δ : ℝ} (hβ : (1 / 2 : ℝ) ≤ β) (hβ' : β ≤ 2) (hInd : InductionBound S β)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (W : ℝ → ℝ) (hW : IsWeight W) :
    ∃ C > 0, ∀ {M N : ℝ}, 1 ≤ N → N ≤ M → 1 ≤ squarefreeCutoff M N →
      ∀ (d : NonzeroIdeal), IsSquarefree d → 1 ≤ N / q d.val →
      ∀ (cols : Finset (Band S (N / q d.val))) (z : Band S (N / q d.val) → ℂ),
        ‖columnForm cols z (fun b c => factoredRetained W M (squarefreeCutoff M N) d b c -
            factoredDirect W M (squarefreeCutoff M N) d b c +
            factoredTail W M (squarefreeCutoff M N) d b c)‖ ≤
          C * dividedErrorCost M N (squarefreeCutoff M N) β δ *
            ((idealDivisorCount d : ℝ) ^ 2 * divisorMass cols z) := by
  obtain ⟨C₁, hC₁, hdir'⟩ := direct_finite_rows_le hmem hcard hgood hdir hs hβ hβ' hInd hδ hδ' W hW
  obtain ⟨C₂, hC₂, hdual⟩ :=
    dual_finite_rows_fixed_t_le hmem hcard hgood hret htail hs hβ hβ' hInd hδ hδ' W hW
  let H : ℝ := (excludedProducts hs).card
  refine ⟨(1 + H) * (C₁ + 2 * C₂), by positivity, ?_⟩
  intro M N hN hNM hK d hd hL cols z
  let K := squarefreeCutoff M N
  let L := N / q d.val
  let U := dividedErrorCost M N K β δ
  let m := divisorMass cols z
  let τ : ℝ := idealDivisorCount d
  have hM : 0 < M := (zero_lt_one.trans_le hN).trans_le hNM
  have hL' : L ≤ N := div_le_self (zero_le_one.trans hN) (q_ge_one d)
  have hKM : K ≤ M := cutoff_le_row_length (zero_le_one.trans hN) hNM hM
  have hU : 0 ≤ U := by
    have hh : 0 ≤ errorSize M K β := errorSize_nonneg hM.le (zero_le_one.trans hK)
    unfold U dividedErrorCost
    positivity
  have hm : 0 ≤ m := divisorMass_nonneg cols z
  have hτ : 1 ≤ τ := divisorCount_ge_one hmem hcard d
  have hdirect := factoredDirect_bound hsmall cols z d
    (fun v _ as has => hdir' hM hNM hL hL' hK hKM cols z v as has) hcard
  have hdb (e : NonzeroIdeal) (he : e ∈ idealDivisors d)
      (raw : Bool) (rs : Finset SieveStepExpansionSpec.SquarefreeIdeal)
      (hrs : ∀ a ∈ rs, if raw then K < q a.val.val else q a.val.val ≤ K) :
      ‖∑ a ∈ rs, dualRowForm cols z raw W M e (squarefreeTwist e a).val‖ ≤
        τ * (H * (C₂ * U * m)) := by
    have hed := (hmem _ _).1 he
    have hJ := dual_J_le hM (zero_lt_one.trans_le hN) (q_pos e) (divides_norm_le hed)
    refine (dual_finite_rows_le hmem hcard hsplit hs
      (N := N) (β := β) (δ := δ) (C := C₂) cols z (squarefree_of_le hd hed) raw rs hrs ?_).trans ?_
    · intro t hte as has
      exact hdual hM hL hL' hK hKM cols z e t hte hJ raw as has
    · exact mul_le_mul_of_nonneg_right
        (by unfold τ; exact_mod_cast divisorCount_mono hmem hcard hed) (by positivity)
  have hret' := factoredDualRetained_bound hmul hs cols z d
    (fun e he => hdb e he false (smallSquarefree K) (fun a ha => (hsmall _ _).1 ha)) hcard
  have htail' := factoredDualTail_bound hmul hsum hs hW hM cols z d
    (fun e he as => by
      let em : {a : SieveStepExpansionSpec.SquarefreeIdeal // a ∉ smallSquarefree K} ↪
          SieveStepExpansionSpec.SquarefreeIdeal := Function.Embedding.subtype _
      have hcut (a : SieveStepExpansionSpec.SquarefreeIdeal) (ha : a ∈ as.map em) :
          K < q a.val.val := by
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
        exact lt_of_not_ge fun hx => x.property ((hsmall _ _).2 hx)
      have hb := hdb e he true (as.map em) hcut
      rwa [Finset.sum_map] at hb) hcard
  rw [columnForm_add S, columnForm_sub S]
  calc
    _ ≤ ‖columnForm cols z (factoredRetained W M K d)‖ +
        ‖columnForm cols z (factoredDirect W M K d)‖ +
        ‖columnForm cols z (factoredTail W M K d)‖ :=
      (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ τ * (τ * (H * (C₂ * U * m))) + τ * (H * (C₁ * U * m)) +
        τ * (τ * (H * (C₂ * U * m))) := add_le_add (add_le_add hret' hdirect) htail'
    _ ≤ (1 + H) * (C₁ + 2 * C₂) * U * (τ ^ 2 * m) := by
      have h : τ ≤ τ ^ 2 := by nlinarith
      calc
        _ ≤ τ * (τ * (H * (C₂ * U * m))) + τ ^ 2 * (H * (C₁ * U * m)) +
            τ * (τ * (H * (C₂ * U * m))) := by gcongr
        _ = H * (C₁ + 2 * C₂) * U * (τ ^ 2 * m) := by ring
        _ ≤ _ := by
          have : H ≤ 1 + H := by linarith
          gcongr

private theorem divisorMass_map {S : Set (Ideal Integer)} {N L : ℝ}
    {cs : Finset (Band S N)} (sub : Finset cs) (e : cs ↪ Band S L)
    (z : Band S N → ℂ) :
    divisorMass (sub.map e) (Function.extend e (fun i => z i.val) 0) =
      ∑ i ∈ sub, (‖z i.val‖ * (idealDivisorCount (e i).val : ℝ)) ^ 2 := by
  simp [divisorMass, Finset.sum_map, e.injective.extend_apply]

private theorem commonRestriction_transfer
    (hembed : columnsResidualEmbedding_valStatement) (hlen : residual_length_of_memStatement)
    {S : Set (Ideal Integer)} {N : ℝ} (cols : Finset (Band S N)) (z : Band S N → ℂ)
    (d u : NonzeroIdeal) (F : NonzeroIdeal → NonzeroIdeal → ℂ) (B : ℝ)
    (hB : 1 ≤ N / q d.val → ∀ cs : Finset (Band S (N / q d.val)),
      ∀ z' : Band S (N / q d.val) → ℂ, ‖columnForm cs z' F‖ ≤ B * divisorMass cs z') :
    let cs := (columnsWithResidual cols d).filter
      (fun i => (SieveStepExpansionSpec.residual d i.val).val ≤ u.val)
    let b (i : Band S N) := SieveStepExpansionSpec.residual d i.val
    ‖∑ i ∈ cs, ∑ j ∈ cs, z i * star (z j) * F (b i) (b j)‖ ≤
      B * ∑ i ∈ cs, (‖z i‖ * (idealDivisorCount (b i) : ℝ)) ^ 2 := by
  dsimp only
  let cb := columnsWithResidual cols d
  let b (i : Band S N) := SieveStepExpansionSpec.residual d i.val
  let cs := cb.filter (fun i => (b i).val ≤ u.val)
  by_cases hn : cs.Nonempty
  · obtain ⟨i, hi⟩ := hn
    have hi' : i ∈ columnsWithResidual cols d := (Finset.mem_filter.mp hi).1
    obtain ⟨e, he⟩ := hembed cols d
    let sub := cs.subtype (· ∈ cb)
    have hsub : ∀ j ∈ cs, j ∈ cb := Finset.filter_subset _ _
    have hsubsum {G : Type} [AddCommMonoid G] (g : Band S N → G) :
        (∑ j ∈ sub, g j.val) = ∑ j ∈ cs, g j :=
      Finset.sum_subtype_of_mem g hsub
    have heq :
        (∑ i ∈ cs, ∑ j ∈ cs, z i * star (z j) * F (b i) (b j)) =
          columnForm (sub.map e) (Function.extend e (fun i => z i.val) 0) F := by
      rw [← columnForm_map sub e z F]
      calc
        _ = ∑ i ∈ sub, ∑ j ∈ cs, z i.val * star (z j) * F (b i.val) (b j) :=
          (hsubsum (fun i => ∑ j ∈ cs, z i * star (z j) * F (b i) (b j))).symm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i hi
          simp only [he]
          exact (hsubsum (fun j => z i.val * star (z j) * F (b i.val) (b j))).symm
    calc
      _ = ‖columnForm (sub.map e) (Function.extend e (fun i => z i.val) 0) F‖ := congrArg norm heq
      _ ≤ _ := by
        have hb := hB (hlen hi') (sub.map e) (Function.extend e (fun i => z i.val) 0)
        rw [divisorMass_map] at hb
        simp_rw [he] at hb
        have hms := hsubsum (fun j => (‖z j‖ * (idealDivisorCount (b j) : ℝ)) ^ 2)
        exact hb.trans_eq (congrArg (fun x : ℝ => B * x) hms)
  · change ‖∑ i ∈ cs, ∑ j ∈ cs, z i * star (z j) * F (b i) (b j)‖ ≤
      B * ∑ i ∈ cs, (‖z i‖ * (idealDivisorCount (b i) : ℝ)) ^ 2
    simp [Finset.not_nonempty_iff_eq_empty.mp hn]

private theorem sum_residual_masses (hmem : mem_idealDivisorsStatement)
    (hcard : idealDivisors_cardStatement) (hcols : mem_columnsWithResidualStatement)
    {S : Set (Ideal Integer)} {N : ℝ} (cols : Finset (Band S N)) (z : Band S N → ℂ) :
    (∑ d ∈ columnGcdDivisors cols,
      let cs := columnsWithResidual cols d
      let b (i : Band S N) := SieveStepExpansionSpec.residual d i.val
      (idealDivisorCount d : ℝ) ^ 2 *
        ∑ u ∈ cs.biUnion (fun i => idealDivisors (b i)),
          ∑ i ∈ cs.filter (fun i => (b i).val ≤ u.val),
            (‖z i‖ * (idealDivisorCount (b i) : ℝ)) ^ 2) ≤
      ∑ i ∈ cols, (idealDivisorCount i.val : ℝ) ^ 6 * ‖z i‖ ^ 2 := by
  let Ds := columnGcdDivisors cols
  let b (d : NonzeroIdeal) (i : Band S N) := SieveStepExpansionSpec.residual d i.val
  let τ (i : NonzeroIdeal) : ℝ := idealDivisorCount i
  have hsub (d : NonzeroIdeal) :
      columnsWithResidual cols d ⊆ cols.filter (fun i => i.val.val ≤ d.val) := by
    intro i hi
    have h := (hcols _ _ _).1 hi
    exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
  calc
    _ = ∑ d ∈ Ds, τ d ^ 2 * ∑ i ∈ columnsWithResidual cols d,
        τ (b d i) * (‖z i‖ * τ (b d i)) ^ 2 := by
      refine Finset.sum_congr rfl fun d _ => congrArg (fun x => τ d ^ 2 * x) ?_
      exact sum_common_divisor_mass hmem hcard _ (b d) _
    _ ≤ ∑ d ∈ Ds, ∑ i ∈ cols.filter (fun i => i.val.val ≤ d.val),
        τ i.val ^ 5 * ‖z i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro d hd
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ i ∈ columnsWithResidual cols d, τ i.val ^ 5 * ‖z i‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          have hid := ((hcols _ _ _).1 hi).2.1
          have hip : i.val.val ≤ (b d i).val := by
            have h := congrArg Subtype.val (ZSieveStepExpansion.idealMul_residual hid)
            change d.val * (b d i).val = i.val.val at h
            rw [← h]
            exact Ideal.mul_le_right
          have hd' : τ d ≤ τ i.val := by unfold τ; exact_mod_cast divisorCount_mono hmem hcard hid
          have hb' : τ (b d i) ≤ τ i.val := by unfold τ; exact_mod_cast divisorCount_mono hmem hcard hip
          have hτ (a : NonzeroIdeal) : 0 ≤ τ a := by unfold τ; positivity
          calc
            _ ≤ τ i.val ^ 2 * (τ i.val * (‖z i‖ * τ i.val) ^ 2) := by gcongr
            _ = _ := by ring
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (hsub d) (by
          intro i _ _
          unfold τ
          positivity)
    _ = _ := by
      have h := sum_common_divisor_mass hmem hcard cols (fun i => i.val)
        (fun i => τ i.val ^ 5 * ‖z i‖ ^ 2)
      unfold Ds columnGcdDivisors
      rw [h]
      exact Finset.sum_congr rfl fun i _ => by unfold τ; ring

private theorem dividedErrorCost_le {M N K β δ H : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hK : 1 ≤ K) (hKM : K ≤ M)
    (hδ : 0 ≤ δ) (hH : 0 ≤ H)
    (hcount : ∀ Y ≥ (1 : ℝ), (dyadicIndex Y + 1 : ℝ) ≤ H * Y ^ δ) :
    dividedErrorCost M N K β δ ≤ 17 * H ^ 3 * (2 * M * N) ^ (4 * δ) * errorSize M K β := by
  let X := 2 * M * N
  have hX : 0 < X := by unfold X; positivity
  have h₂N : 2 * N ≤ X := by
    unfold X
    nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hN)]
  have hKX : K ≤ X := hKM.trans (by unfold X; nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hN)])
  have hc₁ : (dyadicIndex (2 * N) : ℝ) + 1 ≤ H * X ^ δ :=
    (hcount _ (by linarith)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h₂N hδ) hH)
  have hc₂ : (dyadicIndex K : ℝ) + 17 ≤ 17 * (H * X ^ δ) := by
    have hh := (hcount K hK).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hKX hδ) hH)
    linarith [show 0 ≤ (dyadicIndex K : ℝ) by positivity]
  have hE := errorSize_nonneg (β := β) (zero_le_one.trans hM) (zero_le_one.trans hK)
  calc
    _ ≤ (H * X ^ δ) ^ 2 * ((17 * (H * X ^ δ)) * X ^ δ * errorSize M K β) := by
      unfold dividedErrorCost
      gcongr
    _ = _ := by
      change _ = 17 * H ^ 3 * X ^ (4 * δ) * _
      rw [mul_comm (4 : ℝ) δ, Real.rpow_mul hX.le]
      rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
      ring

set_option maxHeartbeats 1500000 in
private theorem offDiagonal_bound_of_band_estimates
    (hOff : offDiagonal_common_divisorsStatement)
    (hmem : mem_idealDivisorsStatement) (hcard : idealDivisors_cardStatement)
    (hcols : mem_columnsWithResidualStatement) (hembed : columnsResidualEmbedding_valStatement)
    (hlen : residual_length_of_memStatement) (hsmall : mem_smallSquarefreeStatement)
    (hsplit : rows_split_dualStatement)
    (hmul : pairCharacter_mulStatement) (hsum : factoredTail_summableStatement)
    (hgood : squarefree_good_partStatement)
    (hdir : directBandStatement) (hret : retainedDualBandStatement) (htail : rawTailBandStatement) :
    SieveStepErrorSumSpec.offDiagonalBoundStatement := by
  intro W hW moduli S hs β hβ hβ' hInd ε hε
  let δ := min (ε / 5) 1
  have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
  have hδ' : δ ≤ 1 := min_le_right _ _
  have hδε : 5 * δ ≤ ε := by linarith [min_le_left (ε / 5) (1 : ℝ)]
  have hβ₀ : (1 / 2 : ℝ) ≤ β := by linarith
  obtain ⟨H, hH, hcount⟩ := dyadic_band_count δ hδ
  obtain ⟨J, hJ, hpower⟩ := ZCount.divisor_power_bound 6 δ (by norm_num) hδ
  obtain ⟨C, hC, hF⟩ := factored_form_bound hmem hcard hsmall hsplit hmul hsum hgood
    hdir hret htail
    hs hβ₀ hβ' hInd hδ hδ' W hW
  refine ⟨C * (17 * H ^ 3) * J, by positivity, ?_⟩
  intro M N hN hNM hK cols z hclass
  let K := squarefreeCutoff M N
  let X : ℝ := 2 * M * N
  let U := dividedErrorCost M N K β δ
  have hM := hN.trans hNM
  have hM0 := zero_lt_one.trans_le hM
  have hX : 1 ≤ X := by unfold X; nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hN)]
  have hX0 := zero_lt_one.trans_le hX
  have hKM : K ≤ M := cutoff_le_row_length (zero_le_one.trans hN) hNM hM0
  have hU : 0 ≤ U := by
    have := errorSize_nonneg (β := β) hM0.le (zero_le_one.trans hK)
    unfold U dividedErrorCost
    positivity
  rw [hOff hs hN hNM hW cols z hclass]
  let Ds := columnGcdDivisors cols
  let cs (d : NonzeroIdeal) := columnsWithResidual cols d
  let b (d : NonzeroIdeal) (i : Band S N) := SieveStepExpansionSpec.residual d i.val
  let sub (d u : NonzeroIdeal) := (cs d).filter (fun i => (b d i).val ≤ u.val)
  let V (d : NonzeroIdeal) := (cs d).biUnion (fun i => idealDivisors (b d i))
  let τ (a : NonzeroIdeal) : ℝ := idealDivisorCount a
  let kernel (d b c : NonzeroIdeal) := factoredRetained W M K d b c -
    factoredDirect W M K d b c + factoredTail W M K d b c
  let error (d u : NonzeroIdeal) : ℂ :=
    (idealMobius u : ℂ) * ∑ i ∈ sub d u, ∑ j ∈ sub d u, errorPairWeight W M z d i j
  let massAt (d u : NonzeroIdeal) : ℝ :=
    ∑ i ∈ sub d u, (‖z i‖ * τ (b d i)) ^ 2
  have hpiece (d : NonzeroIdeal) (hd : d ∈ Ds) (u : NonzeroIdeal) :
      ‖error d u‖ ≤ C * U * τ d ^ 2 * massAt d u := by
    obtain ⟨i, _, hdi⟩ := Finset.mem_biUnion.mp hd
    have hd' := squarefree_of_le i.property.2.1 ((hmem i.val d).1 hdi)
    have htransfer := commonRestriction_transfer hembed hlen cols z d u
      (kernel d) (C * U * τ d ^ 2)
      (fun hL cs' z' => (hF hN hNM hK d hd' hL cs' z').trans_eq (by ring))
    exact (norm_mobius_mul_le u _).trans htransfer
  have hsumD :
      ‖∑ d ∈ Ds, ∑ u ∈ V d, error d u‖ ≤
        C * U * ∑ d ∈ Ds, τ d ^ 2 * ∑ u ∈ V d, massAt d u := by
    calc
      _ ≤ ∑ d ∈ Ds, ∑ u ∈ V d, C * U * τ d ^ 2 * massAt d u := by
        refine (norm_sum_le Ds _).trans (Finset.sum_le_sum fun d hd => ?_)
        exact (norm_sum_le (V d) (error d)).trans
          (Finset.sum_le_sum fun u _ => hpiece d hd u)
      _ = _ := by simp only [Finset.mul_sum, mul_assoc]
  refine hsumD.trans ((mul_le_mul_of_nonneg_left (sum_residual_masses hmem hcard hcols cols z)
    (mul_nonneg hC.le hU)).trans ?_)
  have hp :
      (∑ i ∈ cols, τ i.val ^ 6 * ‖z i‖ ^ 2) ≤ J * X ^ δ * ∑ i ∈ cols, ‖z i‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hiN := (norm_lt_band_upper i).le
    have hNX : 2 * N ≤ X := by unfold X; nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hN)]
    calc
      _ ≤ J * q i.val.val ^ δ := by
        change (idealDivisorCount i.val : ℝ) ^ (6 : ℕ) ≤ J * (idealNorm i.val : ℝ) ^ δ
        have hp := hpower i.val
        rwa [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (q_pos _).le (hiN.trans hNX) hδ.le) hJ.le
  have hU' := dividedErrorCost_le (β := β) hM hN hK hKM hδ.le hH.le hcount
  have hE := errorSize_nonneg (β := β) hM0.le (zero_le_one.trans hK)
  have hMass : 0 ≤ ∑ i ∈ cols, ‖z i‖ ^ 2 := by positivity
  calc
    _ ≤ C * U * (J * X ^ δ * ∑ i ∈ cols, ‖z i‖ ^ 2) := by gcongr
    _ ≤ C * (17 * H ^ 3 * X ^ (4 * δ) * errorSize M K β) *
        (J * X ^ δ * ∑ i ∈ cols, ‖z i‖ ^ 2) := by gcongr
    _ = C * (17 * H ^ 3) * J * X ^ (5 * δ) * errorSize M K β *
          ∑ i ∈ cols, ‖z i‖ ^ 2 := by
      rw [show 5 * δ = 4 * δ + δ by ring, Real.rpow_add hX0]
      ring
    _ ≤ _ := by
      change _ ≤ C * (17 * H ^ 3) * J * X ^ ε * errorSize M K β * _
      have := Real.rpow_le_rpow_of_exponent_le hX hδε
      gcongr

/-- Bound the complete same-residue off-diagonal sum at the squarefree cutoff. -/
theorem offDiagonal_bound : SieveStepErrorSumSpec.offDiagonalBoundStatement :=
  offDiagonal_bound_of_band_estimates
    ZSieveStepExpansion.offDiagonal_common_divisors
    ZSieveStepExpansion.mem_idealDivisors ZSieveStepExpansion.idealDivisors_card
    ZSieveStepExpansion.mem_columnsWithResidual ZSieveStepExpansion.columnsResidualEmbedding_val
    ZSieveStepExpansion.residual_length_of_mem ZSieveStepExpansion.mem_smallSquarefree
    ZSieveStepExpansion.rows_split_dual
    ZSieveStepExpansion.pairCharacter_mul ZSieveStepExpansion.factoredTail_summable
    ZSieveStepExpansion.squarefree_good_part ZSieveStepBandEstimate.direct_band
    ZSieveStepBandEstimate.retained_dual_band ZSieveStepBandEstimate.raw_tail_band

end
end LocalUniformity.Eisenstein.ZSieveStepErrorSum
