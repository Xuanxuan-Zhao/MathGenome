import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingForceCost
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSlots
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingEnergy
open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace OrdinaryV89.CodingForceCost

open CodingModelSpec CodingObservableSpec CodingSeedSpec CodingScaleSpec
  CodingDrawsSpec CodingPairDataSpec CodingRiskSpec CodingVersionsSpec
  CodingSlotsSpec CodingSelectionsSpec CodingCenterEnergySpec CodingEnergySpec
  CodingForceCostSpec

open private primeMass primeMass_nonneg bin_fiber_sum
  primeMass_sum pair_factor residuePairMass
  residuePairMass_nonneg residuePairMass_sum binIndex_injective
  primeValue prime_valuation_pos average_matching_slot
  poolMultiplier poolMultiplier_last poolMultiplier_perm
  weightedSum_snoc BaseSample insertMultiplier
  exchangeWeight_measurable exchangeWeight_bounds
  integral_sampleLaw_atoms insertMultiplier_embedding
  weightedPrefix_le_one from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingSlots

open private measurable_from_finset measurable_from_pieces
  measurable_ordered from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingVersions

noncomputable section

universe v
variable {Ω : Type v} [MeasurableSpace Ω] {P : PrefixModel Ω} {H : ℕ} {C D : ℝ}

private theorem pair_divides_left (q : PrimePair H C) (z : ProfiniteInt)
    (h : PairDivides q z) : ProfiniteInt.Divides q.1.val.val z := by
  haveI : NeZero (pairProduct q) := ⟨(pairProduct_pos q).ne'⟩
  change ProfiniteInt.residue (pairProduct q) z = 0 at h
  have hh := ProfiniteInt.residue_compatible q.1.val.val (pairProduct q) (dvd_mul_right _ _) z
  rw [h, map_zero] at hh
  exact hh.symm

private theorem pair_divides_right (q : PrimePair H C) (z : ProfiniteInt)
    (h : PairDivides q z) : ProfiniteInt.Divides q.2.val.val z := by
  haveI : NeZero (pairProduct q) := ⟨(pairProduct_pos q).ne'⟩
  change ProfiniteInt.residue (pairProduct q) z = 0 at h
  have hh := ProfiniteInt.residue_compatible q.2.val.val (pairProduct q) (dvd_mul_left _ _) z
  rw [h, map_zero] at hh
  exact hh.symm

private theorem eligible_after_exchange {b : ℕ} {r q : PrimePair H C}
    (h : AdmissiblePairExchange b r q) : ¬ q.1.val.val ∣ b * pairProduct r := by
  intro hd
  rcases (q.1.val.property.dvd_mul.mp hd) with hd | hd
  · exact h.2.2.2.2.2.2.2.2.1 hd
  · rcases q.1.val.property.dvd_mul.mp hd with hl | hr
    · exact h.2.2.1 (Subtype.ext (Subtype.ext
        ((Nat.prime_dvd_prime_iff_eq q.1.val.property r.1.val.property).mp hl).symm))
    · exact h.2.2.2.2.1 (Subtype.ext (Subtype.ext
        ((Nat.prime_dvd_prime_iff_eq q.1.val.property r.2.val.property).mp hr).symm))

set_option maxHeartbeats 700000 in
/-- Marginalizing the second prime costs at most one factor of the valuation sum. -/
private theorem sum_pair_cost (z : ProfiniteInt) (hz : ∀ p, z p ≠ 0)
    (b : ℕ) (f : PoolPrime H C → ℝ) (hf : ∀ p, 0 ≤ f p) :
    (∑ q : PrimePair H C, residuePairMass z q *
      (if ¬ q.1.val.val ∣ b then f q.1 else 0)) ≤
      (1 / (totalValuationAtLeastOne H C z : ℝ)) *
        ∑ p ∈ lowerHits H C b z, f p := by
  classical
  let hits : Finset (PoolPrime H C) := Finset.univ.filter
    fun p => ProfiniteInt.Divides p.val.val z
  let N : ℝ := totalValuationAtLeastOne H C z
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Nat.zero_lt_one.trans_le (le_max_left 1 (totalValuation H C z)))
  have hhits : (hits.card : ℝ) ≤ N := by
    dsimp [N]
    exact_mod_cast (calc
      hits.card = ∑ p ∈ hits, (1 : ℕ) := by simp
      _ ≤ ∑ p ∈ hits, valuationNat p.val z :=
        Finset.sum_le_sum fun p hp => prime_valuation_pos p z (hz p.val) (Finset.mem_filter.mp hp).2
      _ ≤ totalValuation H C z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
      _ ≤ totalValuationAtLeastOne H C z := le_max_right _ _)
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  have he : (∑ p ∈ lowerHits H C b z, 1 / N * f p) =
      ∑ p : PoolPrime H C, if p ∈ lowerHits H C b z then 1 / N * f p else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  change _ ≤ ∑ p ∈ lowerHits H C b z, 1 / N * f p
  rw [he]
  apply Finset.sum_le_sum
  intro p _
  change (∑ r : PoolPrime H C, residuePairMass z (p,r) *
    (if ¬ p.val.val ∣ b then f p else 0)) ≤ _
  by_cases hp : p ∈ lowerHits H C b z
  · have hp' : ¬ p.val.val ∣ b := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    rw [ite_eq_left hp, ite_eq_left hp']
    calc
      _ ≤ ∑ r : PoolPrime H C, if r ∈ hits then (1 / N ^ 2) * f p else 0 := by
        apply Finset.sum_le_sum
        intro r _
        by_cases hd : p ≠ r ∧ PairDivides (p,r) z
        · have hr : r ∈ hits := by
            have hhdiv : ProfiniteInt.Divides r.val.val z :=
              pair_divides_right (H := H) (C := C) (p,r) z hd.2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hhdiv⟩
          have hh : (p,r).1 ≠ (p,r).2 ∧ PairDivides (p,r) z := hd
          rw [ite_eq_left hr, residuePairMass, ite_eq_left hh]
        · have hh : ¬ ((p,r).1 ≠ (p,r).2 ∧ PairDivides (p,r) z) := hd
          rw [residuePairMass, ite_eq_right hh, zero_mul]
          split
          · exact mul_nonneg (div_nonneg zero_le_one (sq_nonneg N)) (hf _)
          · exact le_rfl
      _ = (hits.card : ℝ) * ((1 / N ^ 2) * f p) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        calc
          _ ≤ N * ((1 / N ^ 2) * f p) :=
            mul_le_mul_of_nonneg_right hhits (mul_nonneg (div_nonneg zero_le_one (sq_nonneg N)) (hf p))
          _ = (1 / N) * f p := by field_simp
  · simp only [ite_eq_right hp]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro r _
    by_cases hd : p ≠ r ∧ PairDivides (p,r) z
    · have hp' : p.val.val ∣ b := by
        by_contra h
        have hhdiv : ProfiniteInt.Divides p.val.val z :=
          pair_divides_left (H := H) (C := C) (p,r) z hd.2
        have hpE : p ∈ CodingHitsSpec.eligiblePrimes H C b :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩
        exact hp (Finset.mem_filter.mpr ⟨hpE, hhdiv⟩)
      have hh : ¬ (¬ p.val.val ∣ b) := fun h => h hp'
      rw [ite_eq_right hh, mul_zero]
    · have hh : ¬ ((p,r).1 ≠ (p,r).2 ∧ PairDivides (p,r) z) := hd
      rw [residuePairMass, ite_eq_right hh, zero_mul]

private def exchangeCost (P : PrefixModel Ω) (x : Ω)
    (f : ℕ → PoolPrime H C → ℝ) (b : ℕ) : ℝ :=
  ∑ e ∈ admissiblePairExchanges H C b,
    exchangeWeight P e.1 e.2 x * f (b * pairProduct e.1) e.2.1

private def singleCost (z : ProfiniteInt) (f : ℕ → PoolPrime H C → ℝ) (b : ℕ) : ℝ :=
  (1 / (totalValuationAtLeastOne H C z : ℝ)) * ∑ p ∈ lowerHits H C b z, f b p

private theorem exchangeCost_pointwise (P : PrefixModel Ω) (x : Ω)
    (hz : ∀ p, P.z x p ≠ 0) (hb : (bins H C).Nonempty)
    (hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty)
    (f : ℕ → PoolPrime H C → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ b p, 0 ≤ f b p ∧ f b p ≤ M) (j : ℕ) :
    (∑ a : Fin j → PoolPrime H C, tupleMass primeMass a *
      exchangeCost P x f (poolMultiplier a)) ≤
      2 * (∑ a : Fin (j + 2) → PoolPrime H C, tupleMass primeMass a *
        singleCost (P.z x) f (poolMultiplier a)) +
      (binCount H C : ℝ) * M * slotTail (2 * Real.log 2 - 1) H C j := by
  classical
  haveI : Nonempty ↥(bins H C) := ⟨⟨hb.choose, hb.choose_spec⟩⟩
  let z := P.z x
  let E := (binCount H C : ℝ) * M * slotTail (2 * Real.log 2 - 1) H C j
  let g (a : Fin (j + 1) → PoolPrime H C) (r : PoolPrime H C) (q : PrimePair H C) :=
    if ¬ q.1.val.val ∣ poolMultiplier a * primeValue r then
      f (poolMultiplier a * primeValue r) q.1 else 0
  let U (r q : PrimePair H C) : ℝ :=
    if pairBinIndex r = pairBinIndex q then binCount H C else 0
  have hg a r q : 0 ≤ g a r q ∧ g a r q ≤ M := by
    unfold g
    split
    · exact hf _ _
    · exact ⟨le_rfl, hM⟩
  have ht (r : PoolPrime H C) (q : PrimePair H C) :
      (∑ a : Fin (j + 1) → PoolPrime H C,
        tupleMass primeMass a * g a r q * U (a (Fin.last j), r) q) ≤
        2 * (∑ a : Fin (j + 1) → PoolPrime H C, tupleMass primeMass a * g a r q) + E := by
    let idx (i : ↥(bins H C)) := (((bins H C).orderIsoOfFin rfl).symm i).val + 1
    let target (i : ↥(bins H C)) := idx i + binIndex r = pairBinIndex q
    have hu i l (hi : target i) (hl : target l) : i = l :=
      binIndex_injective (Nat.add_right_cancel (hi.trans hl.symm))
    have hU (a : Fin (j + 1) → PoolPrime H C) :
        U (a (Fin.last j), r) q =
          (if target (binExponent (a (Fin.last j))) then (binCount H C : ℝ) else 0) := by
      unfold U target pairBinIndex
      dsimp only [Prod.fst, Prod.snd]
      rfl
    simp_rw [hU]
    have h := average_matching_slot primeMass binExponent primeMass_nonneg (primeMass_sum hb hp)
      (by simpa only [Fintype.card_coe, binCount] using bin_fiber_sum hp)
      (Fin.last j) (fun a => g a r q) M (fun a => hg a r q)
      (fun a e => by simp [g, poolMultiplier_perm]) target hu
    dsimp only at h
    rw [Fintype.card_coe] at h
    exact h
  have htuple (n : ℕ) (a : Fin n → PoolPrime H C) : 0 ≤ tupleMass primeMass a :=
    Finset.prod_nonneg fun _ _ => primeMass_nonneg _
  have hJ := Finset.card_pos.mpr hb
  have hE : 0 ≤ E := by unfold E slotTail; positivity
  have hrew (b : ℕ) : exchangeCost P x f b ≤
      ∑ r₁ : PoolPrime H C, ∑ r₂ : PoolPrime H C, (primeMass r₁ * primeMass r₂) *
        ∑ q : PrimePair H C, residuePairMass z q * U (r₁,r₂) q *
          (if ¬ q.1.val.val ∣ b * pairProduct (r₁,r₂) then f (b * pairProduct (r₁,r₂)) q.1 else 0) := by
    unfold exchangeCost admissiblePairExchanges
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type (α₁ := PoolPrime H C) (α₂ := PoolPrime H C)]
    apply Finset.sum_le_sum
    intro r₁ _
    apply Finset.sum_le_sum
    intro r₂ _
    let r : PrimePair H C := (r₁,r₂)
    simp_rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q₁ _
    apply Finset.sum_le_sum
    intro q₂ _
    let q : PrimePair H C := (q₁,q₂)
    change (if AdmissiblePairExchange b r q then
      exchangeWeight P r q x * f (b * pairProduct r) q.1 else 0) ≤
      (primeMass r.1 * primeMass r.2) * (residuePairMass z q * U r q *
        (if ¬ q.1.val.val ∣ b * pairProduct r then f (b * pairProduct r) q.1 else 0))
    have hright : 0 ≤ (primeMass r.1 * primeMass r.2) *
        (residuePairMass z q * U r q *
          (if ¬ q.1.val.val ∣ b * pairProduct r then f (b * pairProduct r) q.1 else 0)) := by
      refine mul_nonneg (mul_nonneg (primeMass_nonneg _) (primeMass_nonneg _))
        (mul_nonneg (mul_nonneg (residuePairMass_nonneg _ _) ?_) ?_)
      · unfold U; split <;> positivity
      · split
        · exact (hf _ _).1
        · exact le_rfl
    by_cases he : AdmissiblePairExchange b r q
    · rw [ite_eq_left he, exchangeWeight]
      by_cases hc : PairDivides q (P.z x) ∧ P.u x * (pairProduct r : ℝ) ≤ (pairProduct q : ℝ)
      · have hpair : q.1 ≠ q.2 ∧ PairDivides q z := ⟨he.2.1, hc.1⟩
        simp only [ite_eq_left hc, residuePairMass, ite_eq_left hpair,
          ite_eq_left (eligible_after_exchange he)]
        have h := div_le_div_of_nonneg_right (pair_factor hJ r q)
          (sq_nonneg (totalValuationAtLeastOne H C z : ℝ))
        refine (mul_le_mul_of_nonneg_right h (hf _ _).1).trans_eq ?_
        change (primeMass r.1 * primeMass r.2 * U r q /
          (totalValuationAtLeastOne H C z : ℝ) ^ 2) * _ = _
        ring
      · simpa only [ite_eq_right hc, zero_mul] using hright
    · simpa only [ite_eq_right he] using hright
  refine (Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hrew _) (htuple _ a)).trans ?_
  -- Put the added labels in the final slots of the independent tuple.
  let L (b : ℕ) (r₁ r₂ : PoolPrime H C) :=
    ∑ q : PrimePair H C, residuePairMass z q * U (r₁, r₂) q *
      (if ¬ q.1.val.val ∣ b * pairProduct (r₁,r₂) then f (b * pairProduct (r₁,r₂)) q.1 else 0)
  have hL : (∑ a : Fin j → PoolPrime H C, tupleMass primeMass a *
      ∑ r₁ : PoolPrime H C, ∑ r₂ : PoolPrime H C, (primeMass r₁ * primeMass r₂) *
        L (poolMultiplier a) r₁ r₂) =
      ∑ r : PoolPrime H C, primeMass r * ∑ q : PrimePair H C, residuePairMass z q *
        ∑ a : Fin (j + 1) → PoolPrime H C, tupleMass primeMass a * g a r q *
          U (a (Fin.last j), r) q := by
    calc
      _ = ∑ r₂ : PoolPrime H C, primeMass r₂ *
          ∑ a : Fin (j + 1) → PoolPrime H C, tupleMass primeMass a *
            L (poolMultiplier (Fin.init a)) (a (Fin.last j)) r₂ := by
        simp_rw [weightedSum_snoc j, Fin.init_snoc, Fin.snoc_last, Finset.mul_sum]
        rw [Finset.sum_comm]
        conv_lhs =>
          enter [2, r₁]
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro r₂ _
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro r₁ _
        ring
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        congr 1
        unfold L
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro q _
        apply Finset.sum_congr rfl
        intro a _
        have he : poolMultiplier (Fin.init a) * pairProduct (a (Fin.last j), r) =
            poolMultiplier a * primeValue r := by rw [poolMultiplier_last]; exact (mul_assoc _ _ _).symm
        rw [he]
        dsimp only [g]
        ring
  change (∑ a : Fin j → PoolPrime H C, tupleMass primeMass a *
    ∑ r₁ : PoolPrime H C, ∑ r₂ : PoolPrime H C, (primeMass r₁ * primeMass r₂) *
      L (poolMultiplier a) r₁ r₂) ≤ _
  rw [hL]
  calc
    _ ≤ ∑ r : PoolPrime H C, primeMass r * ∑ q : PrimePair H C, residuePairMass z q *
        (2 * (∑ a : Fin (j + 1) → PoolPrime H C, tupleMass primeMass a * g a r q) + E) := by
      exact Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (ht r q)
          (residuePairMass_nonneg _ _)) (primeMass_nonneg _)
    _ = 2 * (∑ r : PoolPrime H C, primeMass r * ∑ a : Fin (j + 1) → PoolPrime H C,
        tupleMass primeMass a * ∑ q : PrimePair H C, residuePairMass z q * g a r q) +
        (∑ q : PrimePair H C, residuePairMass z q) * E := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        simp_rw [Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro q _
        apply Finset.sum_congr rfl
        intro a _
        ring
      · rw [← Finset.sum_mul, ← Finset.sum_mul, primeMass_sum hb hp, one_mul]
    _ ≤ _ := by
      rw [weightedSum_snoc (j+1)]
      have hs (a : Fin (j + 1) → PoolPrime H C) (r : PoolPrime H C) :
          poolMultiplier (Fin.snoc a r) = poolMultiplier a * primeValue r := by
        rw [poolMultiplier_last, Fin.init_snoc, Fin.snoc_last]
      simp_rw [hs]
      apply add_le_add _ (mul_le_of_le_one_left hE (residuePairMass_sum z hz))
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro r _
      apply mul_le_mul_of_nonneg_left _ (primeMass_nonneg _)
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_left _ (htuple _ _)
      exact sum_pair_cost z hz _ (f _) (fun p => (hf _ p).1)

/-- Each mark receives a sub-sum of the nonnegative drops of the common chain. -/
private theorem markCost_bounds (O : Observable P) (H : ℕ) :
    ∀ᵐ y ∂P.toPrefixData.reference, ∀ (C : ℝ) (w : Marks H C) ξ (p : PoolPrime H C),
      0 ≤ markCost O H C w p y ξ ∧ markCost O H C w p y ξ ≤ 1 := by
  classical
  filter_upwards [CodingVersions.groupDrops O H] with y hy C w ξ p
  unfold markCost
  exact ⟨Finset.sum_nonneg fun s _ => (hy C w ξ).1 0 s,
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun s _ _ => (hy C w ξ).1 0 s)).trans ((hy C w ξ).2.1 0)⟩

private abbrev MarkSample (Ω : Type v) (H : ℕ) (C : ℝ) := Ω × Marks H C × ℝ

/-- Compute the same charge with a Borel version of the risk for each fixed set
of previously revealed sites. -/
private def markCostVersion (P : PrefixModel Ω) (g : Finset ℤ → Ω → ℝ)
    (p : PoolPrime H C) (x : MarkSample Ω H C) : ℝ := by
  classical
  let A (s : ℝ) := revealedIndices P H C x.2.1 x.1 x.2.2 s
  let B (s : ℝ) := (window P H x.1 x.2.2).filter fun i => s < positionScore P H C x.2.1 x.1 i
  exact ∑ s ∈ (scoreLevels P H C x.2.1 x.1 x.2.2).filter
    (fun s => p ∈ groupPrimes P H C x.2.1 x.1 x.2.2 s),
      (g (B s) x.1 - g (A s) x.1)

private theorem measurable_mark_window (P : PrefixModel Ω) :
    Measurable (fun x : MarkSample Ω H C => window P H x.1 x.2.2) := by
  apply measurable_finset_iff.mpr
  intro i
  have hU : Measurable (fun x : MarkSample Ω H C => (H : ℝ) * P.u x.1) :=
    (P.measurable_u.comp measurable_fst).const_mul _
  have hξ : Measurable (fun x : MarkSample Ω H C => x.2.2) := measurable_snd.snd
  have he : (fun x : MarkSample Ω H C => i ∈ window P H x.1 x.2.2) =
      (fun x : MarkSample Ω H C => -((H : ℝ) * P.u x.1) * x.2.2 ≤ (i : ℝ) ∧
        (i : ℝ) < (H : ℝ) * P.u x.1 * (1 - x.2.2)) :=
    funext fun x => propext (CodingRisk.mem_window P H x.1 x.2.2 i)
  rw [he]
  exact ((hU.neg.mul hξ).le' measurable_const).and
    (measurable_const.lt (hU.mul (measurable_const.sub hξ)))

private theorem measurable_mark_score (P : PrefixModel Ω) (i : ℤ) :
    Measurable (fun x : MarkSample Ω H C => positionScore P H C x.2.1 x.1 i) := by
  have hw : Measurable (fun x : MarkSample Ω H C => x.2.1) := measurable_snd.fst
  have hz : Measurable (fun x : MarkSample Ω H C => P.z x.1 + (i : ProfiniteInt)) :=
    (P.measurable_z.comp measurable_fst).add_const _
  let k (x : MarkSample Ω H C) : Marks H C × ProfiniteInt := (x.2.1, P.z x.1 + (i : ProfiniteInt))
  have hk : Measurable k := hw.prodMk hz
  let f (x : Marks H C × ProfiniteInt) := CodingDrawsSpec.score H C x.1 x.2
  have hf : Measurable f := CodingDraws.measurable_score H C
  change Measurable (f ∘ k)
  exact hf.comp hk

private theorem measurable_group_tag (P : PrefixModel Ω) (p : PoolPrime H C)
    (s : MarkSample Ω H C → ℝ) (hs : Measurable s) :
    Measurable (fun x => p ∈ groupPrimes P H C x.2.1 x.1 x.2.2 (s x)) := by
  classical
  let X := MarkSample Ω H C
  let G (x : X) := (window P H x.1 x.2.2).filter
    fun i => positionScore P H C x.2.1 x.1 i = s x
  have hW : Measurable (fun x : X => window P H x.1 x.2.2) := measurable_mark_window P
  have hG : Measurable G := measurable_finset_iff.mpr fun i => by
    simp only [G, Finset.mem_filter]
    exact (measurable_finset_iff.mp hW i).and ((measurable_mark_score P i).eq hs)
  let tag (A : Finset ℤ) (x : X) : Prop :=
    if h : A.Nonempty then 0 < x.2.1 p ∧
      ProfiniteInt.Divides p.val.val (P.z x.1 + (A.min' h : ProfiniteInt)) else False
  have htag (A : Finset ℤ) : Measurable (tag A) := by
    unfold tag
    split_ifs with h
    · have hw : Measurable (fun x : X => x.2.1 p) :=
        (measurable_pi_apply p).comp measurable_snd.fst
      have hz : Measurable (fun x : X => P.z x.1 + (A.min' h : ProfiniteInt)) :=
        (P.measurable_z.comp measurable_fst).add_const _
      exact (measurable_const.lt hw).and (measurableSet_setOfPred.mp
        (((ProfiniteInt.continuous_residue p.val.val).measurable.comp hz)
          (measurableSet_singleton 0)))
    · exact measurable_const
  have he : (fun x => p ∈ groupPrimes P H C x.2.1 x.1 x.2.2 (s x)) =
      (fun x => tag (G x) x) := by
    funext x
    unfold tag groupPrimes
    change (p ∈ (if h : (G x).Nonempty then _ else ∅)) = (if h : (G x).Nonempty then _ else False)
    split_ifs with h
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    · simp
  rw [he]
  exact measurable_from_finset G hG tag htag

set_option maxHeartbeats 300000 in
private theorem markCostVersion_measurable (P : PrefixModel Ω) (g : Finset ℤ → Ω → ℝ)
    (hg : ∀ A, Measurable (g A)) (p : PoolPrime H C) :
    Measurable (markCostVersion P g p) := by
  classical
  let X := MarkSample Ω H C
  let W (x : X) := window P H x.1 x.2.2
  let f (i : ℤ) (x : X) := positionScore P H C x.2.1 x.1 i
  have hW : Measurable W := measurable_mark_window P
  have hf (i : ℤ) : Measurable (f i) := measurable_mark_score P i
  let L (x : X) := orderedScores P H C x.2.1 x.1 x.2.2
  have hL : Measurable (fun x => (L x).length) ∧
      ∀ n : ℕ, Measurable (fun x => (L x)[n]?.getD 0) :=
    measurable_ordered W f hW hf
  let F (x : X) (s : ℝ) :=
    if p ∈ groupPrimes P H C x.2.1 x.1 x.2.2 s then
      g ((W x).filter fun i => s < f i x) x.1 -
        g ((W x).filter fun i => s ≤ f i x) x.1 else 0
  have hF (s : X → ℝ) (hs : Measurable s) : Measurable (fun x => F x (s x)) := by
    have hp := measurable_group_tag P p s hs
    have hB : Measurable (fun x => (W x).filter fun i => s x < f i x) :=
      measurable_finset_iff.mpr fun i => by
        simp only [Finset.mem_filter]
        exact (measurable_finset_iff.mp hW i).and (hs.lt (hf i))
    have hA : Measurable (fun x => (W x).filter fun i => s x ≤ f i x) :=
      measurable_finset_iff.mpr fun i => by
        simp only [Finset.mem_filter]
        exact (measurable_finset_iff.mp hW i).and (hs.le' (hf i))
    exact Measurable.ite (measurableSet_setOfPred.mpr hp)
      ((measurable_from_finset _ hB _ (fun A => (hg A).comp measurable_fst)).sub
        (measurable_from_finset _ hA _ (fun A => (hg A).comp measurable_fst))) measurable_const
  have heq (x : X) : markCostVersion P g p x =
      ∑ n ∈ Finset.range (L x).length, F x ((L x)[n]?.getD 0) := by
    unfold markCostVersion
    rw [Finset.sum_filter]
    change ∑ s ∈ scoreLevels P H C x.2.1 x.1 x.2.2, F x s = _
    have hlist : (L x).toFinset = scoreLevels P H C x.2.1 x.1 x.2.2 := by
      unfold L orderedScores
      ext u
      simp
    have hnodup : (L x).Nodup := Finset.sort_nodup _ _
    rw [← hlist, List.sum_toFinset _ hnodup]
    have hsum (l : List ℝ) :
        (l.map (F x)).sum = ∑ n ∈ Finset.range l.length, F x (l[n]?.getD 0) := by
      induction l with
      | nil => simp
      | cons u l ih =>
        rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ih]
        simp [add_comm]
    exact hsum _
  refine (measurable_from_pieces _ (fun k x => ∑ n ∈ Finset.range k, F x ((L x)[n]?.getD 0))
    (fun k => {x : X | (L x).length = k})
    (fun k => Finset.measurable_sum _ fun i _ => hF _ (hL.2 i))
    (fun k => hL.1 (measurableSet_singleton k)) (fun x => ⟨(L x).length, rfl⟩) ?_)
  intro k x hx
  rw [heq, show (L x).length = k from hx]

open CodingPosteriorSpec (positiveScale)
open private CodingPairData.prefix_map_residue from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPairData
open private auxiliaryFactor_pos from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingDraws

private abbrev baseLaw (P : PrefixModel Ω) {primes : Finset Nat.Primes}
    (π : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes)
    (H : ℕ) (C D : ℝ) :=
  (weightedPrefix P π wIn).prod (((auxiliaryLaw H).prod (marksLaw H C D)).prod offsetLaw)

private def baseCost (O : Observable P) (s : BaseSample Ω H C) (b : ℕ)
    (p : PoolPrime H C) (D : ℝ) : ℝ :=
  markCost O H C s.2.1.2 p (P.D (positiveScale b * positiveScale s.2.1.1) s.1) s.2.2 /
    markProbability H D

private theorem measurable_costSample (P : PrefixModel Ω) (b : ℕ) :
    Measurable (fun s : BaseSample Ω H C =>
      (P.D (positiveScale b * positiveScale s.2.1.1) s.1, s.2.1.2, s.2.2)) := by
  apply measurable_from_pieces _ (fun d (s : BaseSample Ω H C) =>
    (P.D (positiveScale b * positiveScale d) s.1, s.2.1.2, s.2.2))
    (fun d => {s : BaseSample Ω H C | s.2.1.1 = d})
  · intro d
    exact ((P.measurable_D _).comp measurable_fst).prodMk
      (measurable_snd.fst.snd.prodMk measurable_snd.snd)
  · intro d
    exact measurable_snd.fst.fst (measurableSet_singleton d)
  · exact fun s => ⟨s.2.1.1, rfl⟩
  · intro d s hs
    rw [show s.2.1.1 = d from hs]

private theorem baseCost_aemeasurable {primes : Finset Nat.Primes}
    (π : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes)
    (O : Observable P) (b : ℕ) (p : PoolPrime H C) :
    AEMeasurable (fun s => baseCost O s b p D) (baseLaw P π wIn H C D) := by
  classical
  let μ := weightedPrefix P π wIn
  have hac : μ ≪ P.toPrefixData.reference :=
    (withDensity_absolutelyContinuous _ _).trans
      (CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff)
  have hfin A : Measurable[initial P H] (finiteRisk O H 0 A) := stronglyMeasurable_condExp.measurable
  choose g hg he using fun A => CodingModel.borel_version P.toPrefixData
    (CodingModel.information_le_completed P.toPrefixData (H : ℝ))
    (show P.toPrefixData.Readable (initial P H) (finiteRisk O H 0 A) from
      (hfin A).eventuallyMeasurable)
  have hae : ∀ᵐ y ∂P.toPrefixData.reference, ∀ A, finiteRisk O H 0 A y = g A y :=
    ae_all_iff.mpr he
  have had : ∀ a : ℕ+, ∀ᵐ x ∂μ, ∀ A, finiteRisk O H 0 A (P.D a x) = g A (P.D a x) :=
    fun a => hac.ae_le ((CodingObservable.dilation_nonsingular P a).ae hae)
  have hall : ∀ᵐ s ∂baseLaw P π wIn H C D, ∀ (a : ℕ+) A,
      finiteRisk O H 0 A (P.D a s.1) = g A (P.D a s.1) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.mpr had)
  refine ⟨fun s => markCostVersion P g p
    (P.D (positiveScale b * positiveScale s.2.1.1) s.1, s.2.1.2, s.2.2) /
      markProbability H D,
    ((markCostVersion_measurable P g hg p).comp (measurable_costSample P b)).div_const _, ?_⟩
  filter_upwards [hall] with s hs
  unfold baseCost markCost markCostVersion riskDrop
  simp only [hs]

private theorem auxiliary_positive : ∀ᵐ d ∂auxiliaryLaw H, 0 < d := by
  rw [ae_iff]
  have h0 : {d : ℕ | ¬ 0 < d} = {0} := by ext d; simp
  rw [h0, CodingDraws.auxiliaryLawSingleton]
  simp [show 0 ∉ auxiliaryFactors H from fun h => (Nat.lt_irrefl 0) (auxiliaryFactor_pos h)]

private theorem baseCost_property {primes : Finset Nat.Primes}
    (π : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes)
    (O : Observable P) (hθ : 0 < markProbability H D) :
    ∀ᵐ s ∂baseLaw P π wIn H C D, (∀ p, P.z s.1 p ≠ 0) ∧
      (∀ b p, 0 ≤ baseCost O s b p D ∧ baseCost O s b p D ≤ (markProbability H D)⁻¹) := by
  let μ := weightedPrefix P π wIn
  have hac₁ : μ ≪ P.M unitCutoff := withDensity_absolutelyContinuous _ _
  have hac := hac₁.trans (CodingModel.prefix_absolutelyContinuous P.toPrefixData unitCutoff)
  have hz : ∀ᵐ x ∂P.M unitCutoff, ∀ p, P.z x p ≠ 0 := by
    refine ae_of_ae_map (p := fun z : ProfiniteInt => ∀ p, z p ≠ 0) P.measurable_z.aemeasurable ?_
    rw [CodingPairData.prefix_map_residue]
    exact CodingDraws.translatedCoordinatesNonzero.mono fun z h p => by simpa using h 0 p
  have hgood := ae_all_iff.mpr (fun a : ℕ+ =>
    hac.ae_le ((CodingObservable.dilation_nonsingular P a).ae (markCost_bounds O H)))
  have hfst : QuasiMeasurePreserving (fun s : BaseSample Ω H C => s.1)
      (baseLaw P π wIn H C D) μ := Measure.quasiMeasurePreserving_fst
  filter_upwards [hfst.ae (hac₁.ae_le hz), hfst.ae hgood] with s hzs hgs
  refine ⟨hzs, fun b p => ?_⟩
  have hh := hgs (positiveScale b * positiveScale s.2.1.1) C s.2.1.2 s.2.2 p
  refine ⟨div_nonneg hh.1 hθ.le, ?_⟩
  simpa only [one_div, baseCost] using div_le_div_of_nonneg_right hh.2 hθ.le

private theorem integral_singleCost {primes : Finset Nat.Primes}
    (π : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes)
    (O : Observable P) (b : ℕ+)
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)]
    [IsProbabilityMeasure offsetLaw] :
    (∫ s, singleCost (P.z s.1) (fun n p => baseCost O s n p D) b.val
        ∂baseLaw P π wIn H C D) =
      chargedMean O (CodingWeightSpec.weight π wIn) H C D b := by
  let μ := P.M unitCutoff
  let ρ := CodingWeightSpec.weight π wIn
  let κ := (auxiliaryLaw H).prod ((marksLaw H C D).prod offsetLaw)
  let τ := μ.prod κ
  let τw := (weightedPrefix P π wIn).prod κ
  have hρ : Measurable (fun x => ENNReal.ofReal (ρ (P.z x))) :=
    ((CodingWeight.measurable_weight π wIn).comp P.measurable_z).ennreal_ofReal
  letI : IsFiniteMeasure (weightedPrefix P π wIn) :=
    ⟨(weightedPrefix_le_one (P := P) π wIn).trans_lt ENNReal.one_lt_top⟩
  let e : ((ℕ × Marks H C) × ℝ) ≃ᵐ (ℕ × Marks H C × ℝ) := MeasurableEquiv.prodAssoc
  have hp := measurePreserving_prodAssoc (auxiliaryLaw H) (marksLaw H C D) offsetLaw
  have hm : MeasurePreserving ((MeasurableEquiv.refl Ω).prodCongr e)
      (baseLaw P π wIn H C D) τw :=
    (MeasurePreserving.id (weightedPrefix P π wIn)).prod hp
  let f (s : Ω × ℕ × Marks H C × ℝ) : ℝ :=
    singleCost (P.z s.1) (fun n p => baseCost O (s.1, (s.2.1, s.2.2.1), s.2.2.2) n p D) b.val
  have hτ : τw = τ.withDensity (fun s => ENNReal.ofReal (ρ (P.z s.1))) :=
    prod_withDensity_left hρ
  calc
    _ = ∫ s, f s ∂τw := hm.integral_comp' f
    _ = ∫ s, ρ (P.z s.1) * f s ∂τ := by
      have hμ : Measurable (fun s : Ω × ℕ × Marks H C × ℝ =>
          ENNReal.ofReal (ρ (P.z s.1))) := hρ.comp measurable_fst
      rw [hτ, integral_withDensity_eq_integral_toReal_smul (μ := τ) hμ
        (ae_of_all τ fun _ => ENNReal.ofReal_lt_top) f]
      apply integral_congr_ae
      exact ae_of_all _ fun s => by
        have hr : 0 ≤ ρ (P.z s.1) := CodingBounds.nonnegative π wIn _
        exact congrArg (· * f s) (ENNReal.toReal_ofReal hr)
    _ = _ := by
      unfold chargedMean
      apply integral_congr_ae
      exact ae_of_all _ fun s => by
        simp only [f, chargedEnergy, singleCost, baseCost, upperSample]
        have h : positiveScale b.val = b :=
          Subtype.ext (max_eq_right (Nat.succ_le_of_lt b.property))
        rw [h]
        ring

private theorem poolMultiplier_pos {n : ℕ} (a : Fin n → PoolPrime H C) :
    0 < poolMultiplier a := Finset.prod_pos fun i _ => (a i).val.property.pos

private theorem measurable_lowerHit (P : PrefixModel Ω) (b : ℕ) (p : PoolPrime H C) :
    MeasurableSet {s : BaseSample Ω H C | p ∈ lowerHits H C b (P.z s.1)} := by
  classical
  simp only [lowerHits, Finset.mem_filter, CodingHitsSpec.eligiblePrimes, Finset.mem_univ, true_and]
  exact (MeasurableSet.const _).inter
    (((ProfiniteInt.continuous_residue p.val.val).measurable.comp
      (P.measurable_z.comp measurable_fst)) (measurableSet_singleton 0))

set_option maxHeartbeats 1000000 in
private theorem integral_exchange_bound {primes : Finset Nat.Primes}
    (π : CodingWeightSpec.DivisorLaw) (wIn : CodingWeightSpec.Cutoff primes)
    (O : Observable P) (hb : (bins H C).Nonempty)
    (hp : ∀ i ∈ bins H C, (binPrimes i).Nonempty)
    (hθ : 0 < markProbability H D)
    [IsProbabilityMeasure (auxiliaryLaw H)] [IsProbabilityMeasure (marksLaw H C D)]
    [IsProbabilityMeasure offsetLaw]
    (j : ℕ) (hj : j + 2 ≤ walkLength H C) (K : ℝ)
    (henergy : ∀ b : ℕ+, AdmissibleMultiplier H C b.val →
      chargedMean O (CodingWeightSpec.weight π wIn) H C D b ≤ K) :
    forcedMarkMean O π wIn H C D j ≤
      2 * K + (binCount H C : ℝ) * (markProbability H D)⁻¹ *
        slotTail (2 * Real.log 2 - 1) H C j := by
  classical
  have hw := weightedPrefix_le_one (P := P) π wIn
  letI : IsFiniteMeasure (weightedPrefix P π wIn) := ⟨hw.trans_lt ENNReal.one_lt_top⟩
  let ν := baseLaw P π wIn H C D
  have hν : ν.real Set.univ ≤ 1 := by
    rw [measureReal_def, ← ENNReal.toReal_one]
    apply ENNReal.toReal_mono ENNReal.one_ne_top
    simp only [ν, baseLaw, Measure.prod_apply MeasurableSet.univ, Set.preimage_univ,
      measure_univ, lintegral_const, one_mul]
    exact hw
  let M := (markProbability H D)⁻¹
  let E := (binCount H C : ℝ) * M * slotTail (2 * Real.log 2 - 1) H C j
  have hM : 0 ≤ M := inv_nonneg.mpr hθ.le
  have hE : 0 ≤ E := by unfold E slotTail; positivity
  have hprop := baseCost_property (C := C) π wIn O hθ
  let G (b : ℕ) (s : BaseSample Ω H C) :=
    exchangeCost P s.1 (fun n p => baseCost O s n p D) b
  let L (b : ℕ) (s : BaseSample Ω H C) :=
    singleCost (P.z s.1) (fun n p => baseCost O s n p D) b
  have hI (b : ℕ) (p : PoolPrime H C) :
      Integrable (fun s => baseCost O s b p D) ν :=
    (integrable_const M).mono' (baseCost_aemeasurable π wIn O b p).aestronglyMeasurable
      (hprop.mono fun s hs => by simpa [Real.norm_eq_abs, abs_of_nonneg (hs.2 b p).1] using
        (hs.2 b p).2)
  have iG (b : ℕ) : Integrable (G b) ν := by
    unfold G exchangeCost
    apply integrable_finsetSum
    intro e _
    refine (integrable_const M).mono'
      (((exchangeWeight_measurable P e.1 e.2).comp measurable_fst).aemeasurable.mul
        (baseCost_aemeasurable π wIn O _ _)).aestronglyMeasurable ?_
    filter_upwards [hprop] with s hs
    have he := exchangeWeight_bounds P e.1 e.2 s.1 (Finset.card_pos.mpr hb)
    have hf := hs.2 (b * pairProduct e.1) e.2.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg he.1, abs_of_nonneg hf.1]
    exact (mul_le_of_le_one_left hf.1 he.2).trans hf.2
  have iL (b : ℕ) : Integrable (L b) ν := by
    have hden : Measurable (fun s : BaseSample Ω H C => (1 : ℝ) /
        (totalValuationAtLeastOne H C (P.z s.1) : ℝ)) :=
      measurable_const.div ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
        ((CodingDraws.measurable_totalValuationAtLeastOne H C).comp
          (P.measurable_z.comp measurable_fst)))
    have hh (p : PoolPrime H C) :
        Integrable (fun s => if p ∈ lowerHits H C b (P.z s.1) then
          baseCost O s b p D else 0) ν := by
      have heq : (fun s : BaseSample Ω H C => if p ∈ lowerHits H C b (P.z s.1) then
          baseCost O s b p D else 0) =
          {s | p ∈ lowerHits H C b (P.z s.1)}.indicator (fun s => baseCost O s b p D) := by
        funext s
        rw [Set.indicator_apply]
        rfl
      rw [heq]
      exact (hI b p).indicator (measurable_lowerHit P b p)
    dsimp only [L, singleCost]
    have he (s : BaseSample Ω H C) :
        (∑ p ∈ lowerHits H C b (P.z s.1), baseCost O s b p D) =
        ∑ p : PoolPrime H C, if p ∈ lowerHits H C b (P.z s.1) then baseCost O s b p D else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp_rw [he]
    refine (integrable_finsetSum _ (fun p _ => hh p)).bdd_mul hden.aestronglyMeasurable
      (c := 1) (ae_of_all _ fun s => ?_)
    have hden1 : 1 ≤ (totalValuationAtLeastOne H C (P.z s.1) : ℝ) := by
      exact_mod_cast le_max_left 1 (totalValuation H C (P.z s.1))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact (div_le_one (by linarith)).mpr hden1
  let F (a : Ω × ((ℕ × ℕ × Marks H C) × ℝ)) : ℝ :=
    if hb' : 0 < a.2.1.1 then
      if hd : 0 < a.2.1.2.1 then
        ∑ e ∈ admissiblePairExchanges H C a.2.1.1,
          exchangeWeight P e.1 e.2 a.1 *
            (markCost O H C a.2.1.2.2 e.2.1
              (P.D ⟨a.2.1.1 * pairProduct e.1 * a.2.1.2.1,
                Nat.mul_pos (Nat.mul_pos hb' (pairProduct_pos e.1)) hd⟩ a.1) a.2.2 /
                markProbability H D)
      else 0
    else 0
  have hd : ∀ᵐ s ∂ν, 0 < s.2.1.1 := by
    exact (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae
        (Measure.quasiMeasurePreserving_fst.ae auxiliary_positive)))
  have hc (b : ℕ) (hb' : 0 < b) : F ∘ insertMultiplier b =ᵐ[ν] G b := by
    filter_upwards [hd] with s hs
    have hF : (F ∘ insertMultiplier b) s =
        (if hb₀ : 0 < b then
          if hd₀ : 0 < s.2.1.1 then
            ∑ e ∈ admissiblePairExchanges H C b, exchangeWeight P e.1 e.2 s.1 *
              (markCost O H C s.2.1.2 e.2.1
                (P.D ⟨b * pairProduct e.1 * s.2.1.1,
                  Nat.mul_pos (Nat.mul_pos hb₀ (pairProduct_pos e.1)) hd₀⟩ s.1) s.2.2 /
                    markProbability H D)
          else 0
        else 0) := rfl
    rw [hF, dite_eq_left hb', dite_eq_left hs]
    unfold G exchangeCost
    apply Finset.sum_congr rfl
    intro e _
    have hbd : (positiveScale (b * pairProduct e.1) * positiveScale s.2.1.1 : ℕ+) =
        ⟨b * pairProduct e.1 * s.2.1.1, Nat.mul_pos (Nat.mul_pos hb' (pairProduct_pos e.1)) hs⟩ := by
      apply Subtype.ext
      simp [positiveScale, max_eq_right (Nat.succ_le_of_lt hs),
        max_eq_right (Nat.succ_le_of_lt (Nat.mul_pos hb' (pairProduct_pos e.1)))]
      rfl
    exact (congrArg (fun a : ℕ+ => exchangeWeight P e.1 e.2 s.1 *
      (markCost O H C s.2.1.2 e.2.1 (P.D a s.1) s.2.2 / markProbability H D)) hbd).symm
  have hi (b : ℕ) : Integrable (F ∘ insertMultiplier b) ν := by
    by_cases hb' : 0 < b
    · exact (iG b).congr (hc b hb').symm
    · simpa [F, Function.comp_def, insertMultiplier, hb'] using
        (integrable_zero : Integrable (fun _ : BaseSample Ω H C => (0 : ℝ)) ν)
  let A (s : BaseSample Ω H C) := ∑ a : Fin j → PoolPrime H C, tupleMass primeMass a *
    G (poolMultiplier a) s
  let B (s : BaseSample Ω H C) := ∑ a : Fin (j + 2) → PoolPrime H C, tupleMass primeMass a *
    L (poolMultiplier a) s
  have iA : Integrable A ν := integrable_finsetSum _ fun a _ => (iG _).const_mul _
  have iB : Integrable B ν := integrable_finsetSum _ fun a _ => (iL _).const_mul _
  have he : forcedMarkMean O π wIn H C D j = ∫ s, A s ∂ν := by
    change (∫ a, F a ∂weightedSampleLaw P π wIn H C D j) = _
    rw [integral_sampleLaw_atoms π wIn hb hp j F
      (fun b => (insertMultiplier_embedding b).aestronglyMeasurable_map_iff.mpr
        (hi b).aestronglyMeasurable) hi]
    dsimp only [A]
    rw [integral_finsetSum _ (fun a _ => (iG _).const_mul _)]
    simp only [integral_const_mul]
    exact Finset.sum_congr rfl fun a _ => congrArg (_ * ·)
      (integral_congr_ae (hc _ (poolMultiplier_pos a)))
  have hB : (∫ s, B s ∂ν) ≤ K := by
    dsimp only [B]
    rw [integral_finsetSum _ (fun a _ => (iL _).const_mul _)]
    simp only [integral_const_mul]
    calc
      _ ≤ ∑ a : Fin (j + 2) → PoolPrime H C, tupleMass primeMass a * K := by
        apply Finset.sum_le_sum
        intro a _
        apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg fun _ _ => primeMass_nonneg _)
        change (∫ s, singleCost (P.z s.1) (fun n p => baseCost O s n p D)
          (poolMultiplier a) ∂baseLaw P π wIn H C D) ≤ K
        let b : ℕ+ := ⟨poolMultiplier a, poolMultiplier_pos a⟩
        exact (integral_singleCost (H := H) (C := C) (D := D) π wIn O b).trans_le
          (henergy b ⟨j + 2, hj, a, rfl⟩)
      _ = K := by
        rw [← Finset.sum_mul]
        change (∑ a : Fin (j + 2) → PoolPrime H C, ∏ i, primeMass (a i)) * K = K
        rw [← Fintype.sum_pow, primeMass_sum hb hp, one_pow, one_mul]
  have hpoint : ∀ᵐ s ∂ν, A s ≤ 2 * B s + E := by
    filter_upwards [hprop] with s hs
    exact exchangeCost_pointwise P s.1 hs.1 hb hp _ hM hs.2 j
  rw [he]
  calc
    _ ≤ ∫ s, 2 * B s + E ∂ν :=
      integral_mono_ae iA ((iB.const_mul 2).add (integrable_const E)) hpoint
    _ = 2 * (∫ s, B s ∂ν) + ν.real Set.univ * E := by
      rw [integral_add (iB.const_mul 2) (integrable_const E), integral_const_mul,
        integral_const, smul_eq_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hB (by norm_num))
      (mul_le_of_le_one_left hE hν)

/-- Conditional derivation of the forced-mark bound from the energy estimate. -/
theorem forcedMarkBound_conditional (energy : energyStatement.{v}) :
    forcedMarkBoundStatement.{v} := by
  intro Ω mΩ P O η s
  obtain ⟨Q, hQ, O', hV, hχ, hl, henergy⟩ := energy O s
  refine ⟨Q, hQ, O', hV, hχ, hl, ?_⟩
  intro C D hD hCD ε hε
  let c := 2 * Real.log 2 - 1
  have ht : Tendsto logHeight atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun H : ℕ =>
      (binCount H C : ℝ) * (walkLength H C + (markProbability H D)⁻¹) *
        slotTail c H C (walkLength H C / 2)) atTop (𝓝 0) :=
    CodingSlots.exceptionalDecay c C D CodingSlots.occupancyExponent_pos hD hCD
  have herr := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))
  filter_upwards [henergy C D hD hCD (ε / 4) (by positivity),
    CodingBins.validDraws C D hD hCD, ht.eventually_ge_atTop 1, herr] with H hH hdraw hlog he
  have hθ : 0 < markProbability H D := Real.rpow_pos_of_pos (zero_lt_one.trans_le hlog) _
  obtain ⟨hb, hp, _, _, _, hd, hw, _⟩ := hdraw
  letI := hd
  letI := hw
  letI : IsProbabilityMeasure (marksLaw H C D) := by unfold marksLaw; infer_instance
  letI := CodingRisk.offsetLaw_probability
  intro j hj hj'
  refine (integral_exchange_bound s.π₀ s.wIn O' hb hp hθ j hj' _ hH).trans ?_
  have htail := CodingSlots.slotTail_antitone (le_of_lt CodingSlots.occupancyExponent_pos) H C hj
  have hsmall : (binCount H C : ℝ) * (markProbability H D)⁻¹ * slotTail c H C j ≤ ε / 2 := by
    refine le_trans ?_ (le_of_lt he)
    have hmid : (markProbability H D)⁻¹ ≤
        (walkLength H C : ℝ) + (markProbability H D)⁻¹ :=
      le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hJ : (0 : ℝ) ≤ binCount H C := Nat.cast_nonneg _
    exact mul_le_mul (mul_le_mul_of_nonneg_left hmid hJ) htail
      (by unfold slotTail; positivity) (by positivity)
  change 2 * (6 * η + ε / 4) +
    (binCount H C : ℝ) * (markProbability H D)⁻¹ * slotTail c H C j ≤ _
  linarith

end
end OrdinaryV89.CodingForceCost

universe v8_closure_8f6e35108c4efefb_u0
theorem _root_.«OrdinaryV89».«CodingForceCost».«forcedMarkBound» : _root_.«OrdinaryV89».«CodingForceCostSpec».«forcedMarkBoundStatement».{v8_closure_8f6e35108c4efefb_u0} :=
  @_root_.«OrdinaryV89».«CodingForceCost».«forcedMarkBound_conditional».{v8_closure_8f6e35108c4efefb_u0} (@_root_.«OrdinaryV89».«CodingEnergy».«energy».{v8_closure_8f6e35108c4efefb_u0})
