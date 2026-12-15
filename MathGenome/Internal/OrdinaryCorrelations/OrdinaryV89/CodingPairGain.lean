import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingPairGain
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingPairData
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApResidueLaws
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators Topology ENNReal

namespace OrdinaryV89.CodingPairGain

open CodingPairGainSpec CodingPairDataSpec CodingDrawsSpec CodingBinsSpec
open private matched_prime_products from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins

noncomputable section

variable {H : ℕ} {C : ℝ}

theorem symmetry : symmetryStatement := by
  intro H C r q
  by_cases h : pairBinIndex r = pairBinIndex q
  · simp only [pairCoefficient, ite_eq_left h, ite_eq_left h.symm, max_comm]
  · simp [pairCoefficient, h, Ne.symm h]

private theorem bin_mem (p : PoolPrime H C) :
    p.val ∈ binPrimes (binExponent p).val :=
  (CodingPairData.binExponent_correct p _).mpr rfl

private theorem exponent_inj {p q : PoolPrime H C} (h : binIndex p = binIndex q) :
    binExponent p = binExponent q := by
  apply ((bins H C).orderIsoOfFin rfl).symm.injective
  apply Fin.ext
  change _ + 1 = _ + 1 at h
  exact Nat.add_right_cancel h

private theorem fiber_card (i : ↥(bins H C)) :
    ((Finset.univ : Finset (PoolPrime H C)).filter (fun p => binExponent p = i)).card =
      binSize i.val := by
  classical
  unfold binSize
  apply Finset.card_bij (fun p _ => p.val)
  · intro p hp
    exact (CodingPairData.binExponent_correct p i).mpr (Finset.mem_filter.mp hp).2
  · intro p _ q _ h
    exact Subtype.ext h
  · intro p hp
    let q : PoolPrime H C := ⟨p, Finset.mem_biUnion.mpr ⟨i, i.property, hp⟩⟩
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (CodingPairData.binExponent_correct q i).mp hp⟩, rfl⟩

private theorem binSize_pos (p : PoolPrime H C) : 0 < binSize (binExponent p).val :=
  Finset.card_pos.mpr ⟨p.val, bin_mem p⟩

private theorem coefficient_nonneg (r q : PrimePair H C) : 0 ≤ pairCoefficient r q := by
  unfold pairCoefficient
  split <;> positivity

theorem columnBound : columnBoundStatement := by
  classical
  intro H C q
  let J : ℝ := binCount H C
  have hJ : 0 < J := by
    change 0 < ((bins H C).card : ℝ)
    exact_mod_cast Finset.card_pos.mpr ⟨_, (binExponent q.1).property⟩
  let f (p : PoolPrime H C) : ℝ := (binSize (binExponent p).val : ℝ)⁻¹
  have hf (p : PoolPrime H C) : 0 ≤ f p := by dsimp [f]; positivity
  have hfiber (i : ↥(bins H C)) :
      ∑ p ∈ (Finset.univ : Finset (PoolPrime H C)).filter
        (fun p => binExponent p = i), f p ≤ 1 := by
    calc
      _ = ∑ _p ∈ (Finset.univ : Finset (PoolPrime H C)).filter
        (fun p => binExponent p = i), (binSize i.val : ℝ)⁻¹ := by
          apply Finset.sum_congr rfl
          intro p hp
          dsimp only [f]
          rw [(Finset.mem_filter.mp hp).2]
      _ ≤ 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, fiber_card]
        by_cases h : (binSize i.val : ℝ) = 0 <;> simp [h]
  have hall : ∑ p : PoolPrime H C, f p ≤ J := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (t := (Finset.univ : Finset ↥(bins H C))) (fun p _ => Finset.mem_univ (binExponent p))]
    exact (Finset.sum_le_sum fun i _ => hfiber i).trans_eq (by simp [J, binCount])
  have hinner (p : PoolPrime H C) :
      ∑ s : PoolPrime H C, pairCoefficient (p,s) q ≤ J⁻¹ * f p := by
    let t := (Finset.univ : Finset (PoolPrime H C)).filter
      (fun s => pairBinIndex (p,s) = pairBinIndex q)
    have ht : ∑ s : PoolPrime H C, pairCoefficient (p,s) q =
        ∑ s ∈ t, pairCoefficient (p,s) q := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro s _
      by_cases h : pairBinIndex (p,s) = pairBinIndex q <;> simp [h, pairCoefficient]
    have hterm (s : PoolPrime H C) (hs : s ∈ t) :
        pairCoefficient (p,s) q ≤ J⁻¹ * f p * f s := by
      rw [pairCoefficient, ite_eq_left (Finset.mem_filter.mp hs).2]
      have hp : 0 < (binSize (binExponent p).val : ℝ) := by exact_mod_cast binSize_pos p
      have hs' : 0 < (binSize (binExponent s).val : ℝ) := by exact_mod_cast binSize_pos s
      have he : J⁻¹ * f p * f s =
          1 / (J * (pairBinSize (p,s) : ℝ)) := by
        simp only [f, pairBinSize, Nat.cast_mul, one_div, mul_inv, mul_assoc]
      rw [he]
      apply one_div_le_one_div_of_le
      · simpa [pairBinSize, Nat.cast_mul] using mul_pos hJ (mul_pos hp hs')
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast
          (le_max_right (pairBinSize q) (pairBinSize (p,s)))) hJ.le
    rw [ht]
    apply (Finset.sum_le_sum hterm).trans
    rw [← Finset.mul_sum]
    apply mul_le_of_le_one_right (by positivity)
    by_cases hn : t.Nonempty
    · obtain ⟨s₀, hs₀⟩ := hn
      have hsub : t ⊆ Finset.univ.filter (fun s => binExponent s = binExponent s₀) := by
        intro s hs
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, exponent_inj ?_⟩
        have h := (Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp hs₀).2.symm
        change binIndex p + binIndex s = binIndex p + binIndex s₀ at h
        exact Nat.add_left_cancel h
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun s _ _ => hf s)).trans (hfiber _)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ p : PoolPrime H C, J⁻¹ * f p := Finset.sum_le_sum fun p _ => hinner p
    _ ≤ J⁻¹ * J := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hall (by positivity)
    _ = 1 := inv_mul_cancel₀ hJ.ne'

private theorem interval_ordinal (s : Finset ℕ) (a b : ℕ)
    (hs : s = Finset.Ico a b) (i : ↥s) :
    (((s.orderIsoOfFin rfl).symm i).val) = i.val - a := by
  have hcard : s.card = b - a := by rw [hs, Nat.card_Ico]
  have hi (j : ↥s) : a ≤ j.val ∧ j.val < b :=
    Finset.mem_Ico.mp (hs ▸ j.property)
  let e : ↥s ≃o Fin s.card :=
    { toFun := fun j => ⟨j.val - a, by rw [hcard]; have := hi j; omega⟩
      invFun := fun k => ⟨a + k.val, by
        have hk : k.val < b - a := hcard ▸ k.isLt
        have hm : a + k.val ∈ Finset.Ico a b := Finset.mem_Ico.mpr (by omega)
        exact hs.symm ▸ hm⟩
      left_inv := fun j => Subtype.ext (by dsimp; have := hi j; omega)
      right_inv := fun k => Fin.ext (by dsimp; omega)
      map_rel_iff' := by
        intro j k
        change j.val - a ≤ k.val - a ↔ j.val ≤ k.val
        have := hi j
        have := hi k
        omega }
  rw [Subsingleton.elim (s.orderIsoOfFin rfl).symm e]
  rfl

private theorem bins_interval (hn : (bins H C).Nonempty) :
    ∃ a b : ℕ, bins H C = Finset.Ico a b := by
  let a := (bins H C).min' hn
  let b := (bins H C).max' hn
  refine ⟨a, b + 1, ?_⟩
  ext i
  rw [Finset.mem_Ico]
  refine ⟨fun hi => ⟨Finset.min'_le _ _ hi, Nat.lt_succ_of_le (Finset.le_max' _ _ hi)⟩,
    fun ⟨ha, hb⟩ => ?_⟩
  obtain ⟨hal, _⟩ := CodingDraws.memBins H C a |>.mp (Finset.min'_mem _ hn)
  obtain ⟨_, hbu⟩ := CodingDraws.memBins H C b |>.mp (Finset.max'_mem _ hn)
  apply (CodingDraws.memBins H C i).mpr
  exact ⟨hal.trans (pow_le_pow_right₀ (by norm_num) ha),
    (pow_le_pow_right₀ (by norm_num) (show i + 1 ≤ b + 1 by omega)).trans hbu⟩

private theorem matched_exponents {r q : PrimePair H C}
    (h : pairBinIndex r = pairBinIndex q) :
    (binExponent r.1).val + (binExponent r.2).val =
      (binExponent q.1).val + (binExponent q.2).val := by
  obtain ⟨a, b, hab⟩ := bins_interval ⟨_, (binExponent r.1).property⟩
  have hi (p : PoolPrime H C) : a ≤ (binExponent p).val :=
    (Finset.mem_Ico.mp (show (binExponent p).val ∈ Finset.Ico a b from
      Eq.mp (congrArg (fun t : Finset ℕ => (binExponent p).val ∈ t) hab)
        (binExponent p).property)).1
  simp only [pairBinIndex, binIndex, interval_ordinal _ a b hab] at h
  have := hi r.1
  have := hi r.2
  have := hi q.1
  have := hi q.2
  omega

theorem productComparison : productComparisonStatement := by
  intro H C r q h
  simpa [pairProduct, Nat.cast_mul] using
    matched_prime_products (matched_exponents h.symm) (bin_mem q.1) (bin_mem q.2)
      (bin_mem r.1) (bin_mem r.2)

theorem sizeComparison : sizeComparisonStatement := by
  obtain ⟨K, hK, h⟩ := CodingBins.pairComparison
  refine ⟨K, hK, fun C D hD hCD => ?_⟩
  filter_upwards [h C D hD hCD] with H hH r q he
  have cmp (r q : PrimePair H C) (he : pairBinIndex r = pairBinIndex q) :=
    (hH _ (binExponent r.1).property _ (binExponent r.2).property
      _ (binExponent q.1).property _ (binExponent q.2).property (matched_exponents he)).1
  simpa [pairBinSize, Nat.cast_mul] using And.intro (cmp q r he.symm) (cmp r q he)

private theorem prime_divides_product {p s : Nat.Primes} {n : ℕ}
    (hp : p.val ∣ s.val * n) : p = s ∨ p.val ∣ n := by
  rcases p.property.dvd_mul.mp hp with h | h
  · exact Or.inl (Subtype.ext ((Nat.dvd_prime s.property).mp h |>.resolve_left
      p.property.ne_one))
  · exact Or.inr h

private theorem pair_divides_iff (q : PrimePair H C) (hq : q.1 ≠ q.2) (z : ProfiniteInt) :
    PairDivides q z ↔
      ProfiniteInt.Divides q.1.val.val z ∧ ProfiniteInt.Divides q.2.val.val z := by
  let a := q.1.val.val
  let b := q.2.val.val
  let : NeZero (a * b) := ⟨(pairProduct_pos q).ne'⟩
  let r := ProfiniteInt.residue (a * b) z
  have ha : a ∣ a * b := dvd_mul_right _ _
  have hb : b ∣ a * b := dvd_mul_left _ _
  have hca := ProfiniteInt.residue_compatible a (a*b) ha z
  have hcb := ProfiniteInt.residue_compatible b (a*b) hb z
  change r = 0 ↔ ProfiniteInt.residue a z = 0 ∧ ProfiniteInt.residue b z = 0
  rw [← hca, ← hcb]
  change r = 0 ↔ ZMod.castHom ha (ZMod a) r = 0 ∧ ZMod.castHom hb (ZMod b) r = 0
  have h : (r.val : ZMod (a*b)) = r := ZMod.natCast_zmod_val r
  rw [← h, map_natCast, map_natCast, ZMod.natCast_eq_zero_iff,
    ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  have hc : a.Coprime b := (Nat.coprime_primes q.1.val.property q.2.val.property).mpr
    (fun h => hq (Subtype.ext (Subtype.ext h)))
  exact ⟨fun hd => ⟨ha.trans hd, hb.trans hd⟩, fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩

private theorem residue_pow_eq_zero_iff (p : Nat.Primes) (z : ProfiniteInt)
    (hz : z p ≠ 0) (k : ℕ) :
    LocalUniformity.Compatible.residue p.val k (z p) = 0 ↔ k ≤ valuationNat p z := by
  rw [← LocalUniformity.Compatible.Results.valuationResidue p.val (z p) k,
    CodingDraws.valuationNatCorrect p z hz]
  norm_cast

private theorem prime_residue_zero_iff (p : Nat.Primes) (z : ProfiniteInt) :
    ProfiniteInt.Divides p.val z ↔ LocalUniformity.Compatible.residue p.val 1 (z p) = 0 := by
  let n := p.val ^ 1
  have hn : n = p.val := pow_one _
  let r := ProfiniteInt.residue n z
  let hdiv : p.val ∣ n := hn.symm ▸ dvd_rfl
  have he : r = 0 ↔ ProfiniteInt.Divides p.val z := by
    unfold ProfiniteInt.Divides
    rw [← ProfiniteInt.residue_compatible p.val n hdiv z]
    change r = 0 ↔ ZMod.castHom hdiv (ZMod p.val) r = 0
    rw [← ZMod.natCast_zmod_val r, map_natCast, ZMod.natCast_eq_zero_iff,
      ZMod.natCast_eq_zero_iff]
    exact Iff.of_eq (congrArg (fun k : ℕ => k ∣ r.val) hn)
  rw [← he]
  change ProfiniteInt.residue (p.val ^ 1) z = 0 ↔ _
  rw [ProfiniteInt.residue_at_prime_power]

private theorem prime_divides_iff (p : Nat.Primes) (z : ProfiniteInt) (hz : z p ≠ 0) :
    ProfiniteInt.Divides p.val z ↔ 1 ≤ valuationNat p z :=
  (prime_residue_zero_iff p z).trans (residue_pow_eq_zero_iff p z hz 1)

private def increasingExchanges (H : ℕ) (C : ℝ) (b : ℕ) :
    Finset (PrimePair H C × PrimePair H C) := by
  classical
  exact (admissiblePairExchanges H C b).filter fun a => pairProduct a.1 < pairProduct a.2

private theorem mem_increasingExchanges {b : ℕ} {a : PrimePair H C × PrimePair H C} :
    a ∈ increasingExchanges H C b ↔
      AdmissiblePairExchange b a.1 a.2 ∧ pairProduct a.1 < pairProduct a.2 := by
  classical
  simp [increasingExchanges, admissiblePairExchanges]

private theorem gain_nonneg (H : ℕ) (C : ℝ) (b : ℕ) (z : ProfiniteInt) :
    0 ≤ gainWeight H C b z := by
  classical
  unfold gainWeight
  apply div_nonneg _ (sq_nonneg _)
  apply Finset.sum_nonneg
  intro a _
  split
  · exact coefficient_nonneg _ _
  · exact le_rfl

theorem gainBounds : gainBoundsStatement := by
  classical
  intro H C b z hz
  refine ⟨gain_nonneg _ _ _ _, ?_⟩
  let hits := (Finset.univ : Finset (PoolPrime H C)).filter fun p => 1 ≤ valuationNat p.val z
  let t := (increasingExchanges H C b).filter fun a => PairDivides a.2 z
  have hs : ∑ a ∈ t, pairCoefficient a.1 a.2 ≤ ((hits.card : ℝ) ^ 2) := by
    have ht : ∀ a ∈ t, a.2 ∈ hits ×ˢ hits := by
      intro a ha
      have hm := (Finset.mem_filter.mp ha).1
      have had := (mem_increasingExchanges.mp hm).1
      obtain ⟨h₁, h₂⟩ := (pair_divides_iff a.2 had.2.1 z).mp (Finset.mem_filter.mp ha).2
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (prime_divides_iff _ _ (hz _ a.2.1.property)).mp h₁⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (prime_divides_iff _ _ (hz _ a.2.2.property)).mp h₂⟩⟩
    rw [← Finset.sum_fiberwise_of_maps_to ht]
    calc
      _ ≤ ∑ _q ∈ hits ×ˢ hits, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro q _
        let u := t.filter (fun a => a.2 = q)
        calc
          ∑ a ∈ u, pairCoefficient a.1 a.2 = ∑ a ∈ u, pairCoefficient a.1 q := by
            apply Finset.sum_congr rfl
            intro a ha
            rw [(Finset.mem_filter.mp ha).2]
          _ ≤ ∑ r : PrimePair H C, pairCoefficient r q := by
            rw [← Finset.sum_image (f := fun r => pairCoefficient r q)
              (g := Prod.fst) (s := u) (by
                intro a ha a' ha' he
                exact Prod.ext he ((Finset.mem_filter.mp ha).2.trans
                  (Finset.mem_filter.mp ha').2.symm))]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun r _ _ => coefficient_nonneg r q)
          _ ≤ 1 := columnBound q
      _ = _ := by simp [Finset.card_product, pow_two]
  have hcard : hits.card ≤ totalValuationAtLeastOne H C z := by
    calc
      hits.card = ∑ _p ∈ hits, 1 := by simp
      _ ≤ ∑ p ∈ hits, valuationNat p.val z :=
        Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2
      _ ≤ totalValuation H C z := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ _ := le_max_right _ _
  have hpos : 0 < (totalValuationAtLeastOne H C z : ℝ) := by
    exact_mod_cast (show 0 < max 1 (totalValuation H C z) from
      lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  change (∑ a ∈ increasingExchanges H C b,
    if PairDivides a.2 z then pairCoefficient a.1 a.2 else 0) / _ ≤ 1
  rw [← Finset.sum_filter, div_le_iff₀ (sq_pos_of_pos hpos), one_mul]
  exact hs.trans (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hcard) _)

theorem gain_bounds_ae (H : ℕ) (C : ℝ) (b : ℕ) :
    ∀ᵐ z ∂ProfiniteInt.haar, 0 ≤ gainWeight H C b z ∧ gainWeight H C b z ≤ 1 := by
  filter_upwards [CodingDraws.translatedCoordinatesNonzero] with z hz
  exact gainBounds H C b z (fun p _ => by simpa using hz 0 p)

private theorem measurable_pairDivides (q : PrimePair H C) :
    MeasurableSet {z | PairDivides q z} := by
  let : NeZero (pairProduct q) := ⟨(pairProduct_pos q).ne'⟩
  exact (ProfiniteInt.continuous_residue (pairProduct q)).measurable
    (measurableSet_singleton 0)

theorem measurable_gainWeight (H : ℕ) (C : ℝ) (b : ℕ) :
    Measurable (gainWeight H C b) := by
  classical
  change Measurable (fun z => (∑ a ∈ increasingExchanges H C b,
    if PairDivides a.2 z then pairCoefficient a.1 a.2 else 0) / _)
  exact (Finset.measurable_sum _ fun a _ =>
    Measurable.ite (measurable_pairDivides a.2) measurable_const measurable_const).div
      (((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
        (CodingDraws.measurable_totalValuationAtLeastOne H C)).pow_const 2)

open LocalUniformity.Compatible in
private def localGainEvent (q : PrimePair H C) (p : Nat.Primes) :
    Set (PrimeIntegers p) := by
  classical
  exact if p = q.1.val ∨ p = q.2.val then
    {x | residue p.val 1 x = 0} \ {x | residue p.val 2 x = 0}
  else {x | residue p.val 1 x ≠ 0}

open LocalUniformity.Compatible in
private theorem localGainEvent_measurable (q : PrimePair H C) (p : Nat.Primes) :
    MeasurableSet (localGainEvent q p) := by
  have h (k : ℕ) : MeasurableSet {x : PrimeIntegers p | residue p.val k x = 0} :=
    (Results.residue_continuous p.val k).measurable (measurableSet_singleton 0)
  classical
  unfold localGainEvent
  split
  · exact (h 1).diff (h 2)
  · exact (h 1).compl

private def gainEvent (q : PrimePair H C) : Set ProfiniteInt :=
  ⋂ p ∈ pool H C, (fun z : ProfiniteInt => z p) ⁻¹' localGainEvent q p

private theorem gainEvent_measurable (q : PrimePair H C) : MeasurableSet (gainEvent q) :=
  MeasurableSet.biInter (pool H C).countable_toSet fun p _ =>
    (measurable_pi_apply p) (localGainEvent_measurable q p)

private theorem gainEvent_spec (q : PrimePair H C) (hq : q.1 ≠ q.2) {z : ProfiniteInt}
    (hz : z ∈ gainEvent q) :
    PairDivides q z ∧ totalValuationAtLeastOne H C z = 2 := by
  classical
  simp only [gainEvent, Set.mem_iInter, Set.mem_preimage] at hz
  have hv (p : PoolPrime H C) :
      valuationNat p.val z = if p = q.1 ∨ p = q.2 then 1 else 0 := by
    have hp := hz p.val p.property
    have his : (p.val = q.1.val ∨ p.val = q.2.val) ↔ (p = q.1 ∨ p = q.2) :=
      or_congr Subtype.val_injective.eq_iff Subtype.val_injective.eq_iff
    by_cases h : p = q.1 ∨ p = q.2
    · rw [localGainEvent, ite_eq_left (his.mpr h)] at hp
      obtain ⟨hp₁, hp₂⟩ := hp
      have hne : z p.val ≠ 0 := fun hzero => hp₂ (by
        change LocalUniformity.Compatible.residue p.val.val 2 (z p.val) = 0
        simp [hzero])
      have h₁ := (residue_pow_eq_zero_iff p.val z hne 1).mp hp₁
      have h₂ := mt (residue_pow_eq_zero_iff p.val z hne 2).mpr hp₂
      rw [ite_eq_left h]
      omega
    · rw [localGainEvent, ite_eq_right (mt his.mp h)] at hp
      have hne : z p.val ≠ 0 := fun hzero => hp (by
        simp [hzero])
      have h₁ := mt (residue_pow_eq_zero_iff p.val z hne 1).mpr hp
      rw [ite_eq_right h]
      omega
  constructor
  · apply (pair_divides_iff q hq z).mpr
    constructor
    · apply (prime_residue_zero_iff q.1.val z).mpr
      have hp := hz q.1.val q.1.property
      rw [localGainEvent, ite_eq_left (Or.inl rfl)] at hp
      exact hp.1
    · apply (prime_residue_zero_iff q.2.val z).mpr
      have hp := hz q.2.val q.2.property
      rw [localGainEvent, ite_eq_left (Or.inr rfl)] at hp
      exact hp.1
  · unfold totalValuationAtLeastOne totalValuation
    simp only [hv]
    rw [show (∑ p : PoolPrime H C, if p = q.1 ∨ p = q.2 then (1 : ℕ) else 0) = 2 by
      have h (p : PoolPrime H C) : (if p = q.1 ∨ p = q.2 then (1 : ℕ) else 0) =
          (if p = q.1 then 1 else 0) + (if p = q.2 then 1 else 0) := by
        by_cases h₁ : p = q.1 <;> by_cases h₂ : p = q.2
        · exact (hq (h₁.symm.trans h₂)).elim
        · simp [h₁, hq]
        · simp [h₂, Ne.symm hq]
        · simp [h₁, h₂]
      simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]]
    decide

open LocalUniformity.Compatible in
private theorem localGainEvent_mass (q : PrimePair H C) (p : Nat.Primes) :
    (haar p.val).real (localGainEvent q p) =
      (1 - (p.val : ℝ)⁻¹) * (if p = q.1.val ∨ p = q.2.val then (p.val : ℝ)⁻¹ else 1) := by
  classical
  let s (k : ℕ) : Set (PrimeIntegers p) := {x | residue p.val k x = 0}
  have hs (k : ℕ) : MeasurableSet (s k) :=
    (Results.residue_continuous p.val k).measurable (measurableSet_singleton 0)
  have hm (k : ℕ) : (haar p.val).real (s k) = ((p.val : ℝ) ^ k)⁻¹ := by
    change ((haar p.val) ((residue p.val k) ⁻¹' {0})).toReal = _
    rw [Results.cylinderMass p.val k 0]
    simp [ENNReal.toReal_inv, ENNReal.toReal_pow]
  by_cases hp : p = q.1.val ∨ p = q.2.val
  · rw [localGainEvent, ite_eq_left hp, ite_eq_left hp]
    change (haar p.val).real (s 1 \ s 2) = _
    have hsub : s 2 ⊆ s 1 := by
      intro x hx
      change PadicInt.toZModPow 2 x = 0 at hx
      change PadicInt.toZModPow 1 x = 0
      rw [← PadicInt.cast_toZModPow 1 2 (by decide) x, hx, ZMod.cast_zero]
    rw [measureReal_sdiff hsub (hs 2), hm, hm, pow_one, pow_two, mul_inv]
    ring
  · rw [localGainEvent, ite_eq_right hp, ite_eq_right hp, mul_one]
    change (haar p.val).real (s 1)ᶜ = _
    rw [measureReal_compl (hs 1), hm, pow_one]
    simp

/-- Independence gives one factor $1-1/p$ at every pool prime and one extra
factor $1/p$ at each of the two prescribed primes. -/
private theorem gainEvent_mass (q : PrimePair H C) (hq : q.1 ≠ q.2) :
    ProfiniteInt.haar.real (gainEvent q) =
      (∏ p ∈ pool H C, (1 - (p.val : ℝ)⁻¹)) / (pairProduct q : ℝ) := by
  classical
  have h := ApResidueLaws.coordinateLaws
  rw [gainEvent, measureReal_def,
    h.1.measure_inter_preimage_eq_mul _ (fun p _ => localGainEvent_measurable q p),
    ENNReal.toReal_prod]
  have hm (p : Nat.Primes) :
      (ProfiniteInt.haar ((fun z : ProfiniteInt => z p) ⁻¹' localGainEvent q p)).toReal =
        (LocalUniformity.Compatible.haar p.val).real (localGainEvent q p) := by
    rw [← Measure.map_apply (measurable_pi_apply p) (localGainEvent_measurable q p),
      h.2 p, measureReal_def]
  simp_rw [hm, localGainEvent_mass]
  rw [Finset.prod_mul_distrib]
  have ht : ∏ p ∈ pool H C, (if p = q.1.val ∨ p = q.2.val then (p.val : ℝ)⁻¹ else 1) =
      ((q.1.val.val : ℝ) * q.2.val.val)⁻¹ := by
    have he (p : Nat.Primes) :
        (if p = q.1.val ∨ p = q.2.val then (p.val : ℝ)⁻¹ else 1) =
          (if p = q.1.val then (p.val : ℝ)⁻¹ else 1) *
          (if p = q.2.val then (p.val : ℝ)⁻¹ else 1) := by
      by_cases h₁ : p = q.1.val <;> by_cases h₂ : p = q.2.val
      · exact (hq (Subtype.ext (h₁.symm.trans h₂))).elim
      · simp [h₁, show q.1.val ≠ q.2.val from fun h => hq (Subtype.ext h)]
      · simp [h₂, show q.2.val ≠ q.1.val from fun h => hq (Subtype.ext h.symm)]
      · simp [h₁, h₂]
    simp_rw [he]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq',
      ite_eq_left q.1.property, ite_eq_left q.2.property, mul_inv]
  rw [ht, pairProduct, Nat.cast_mul, div_eq_mul_inv]

private theorem integral_gain_ge_exchange_sum (H : ℕ) (C : ℝ) (b : ℕ) :
    (∏ p ∈ pool H C, (1 - (p.val : ℝ)⁻¹)) / 4 *
      (∑ a ∈ increasingExchanges H C b, pairCoefficient a.1 a.2 / (pairProduct a.2 : ℝ)) ≤
      ∫ z, gainWeight H C b z ∂ProfiniteInt.haar := by
  classical
  let f (a : PrimePair H C × PrimePair H C) : ProfiniteInt → ℝ :=
    (gainEvent a.2).indicator (fun _ => pairCoefficient a.1 a.2 / 4)
  have hf (a : PrimePair H C × PrimePair H C) : Integrable (f a) ProfiniteInt.haar :=
    (integrable_const _).indicator (gainEvent_measurable _)
  have hg : Integrable (gainWeight H C b) ProfiniteInt.haar := by
    apply (integrable_const (1 : ℝ)).mono' (measurable_gainWeight H C b).aestronglyMeasurable
    filter_upwards [gain_bounds_ae H C b] with z hz
    simpa only [Real.norm_eq_abs, abs_of_nonneg hz.1] using hz.2
  calc
    _ = ∑ a ∈ increasingExchanges H C b, ∫ z, f a z ∂ProfiniteInt.haar := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      dsimp only [f]
      rw [integral_indicator (gainEvent_measurable _), setIntegral_const,
        gainEvent_mass a.2 (mem_increasingExchanges.mp ha).1.2.1, smul_eq_mul]
      ring
    _ = ∫ z, (∑ a ∈ increasingExchanges H C b, f a z) ∂ProfiniteInt.haar := by
      rw [integral_finsetSum _ (fun a _ => hf a)]
    _ ≤ _ := by
      apply integral_mono (integrable_finsetSum _ (fun a _ => hf a)) hg
      intro z
      change _ ≤ (∑ a ∈ increasingExchanges H C b,
        if PairDivides a.2 z then pairCoefficient a.1 a.2 else 0) / _
      rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro a ha
      by_cases hz : z ∈ gainEvent a.2
      · obtain ⟨hd, hv⟩ := gainEvent_spec a.2 (mem_increasingExchanges.mp ha).1.2.1 hz
        norm_num [f, Set.indicator_of_mem hz, hd, hv]
      · dsimp only [f]
        rw [Set.indicator_of_notMem hz]
        apply div_nonneg _ (sq_nonneg _)
        split
        · exact coefficient_nonneg _ _
        · exact le_rfl

private theorem admissible_swap {b : ℕ} {r q : PrimePair H C} :
    AdmissiblePairExchange b r q ↔ AdmissiblePairExchange b q r := by
  constructor <;>
    rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ <;>
    exact ⟨h₂, h₁, Ne.symm h₃, Ne.symm h₅, Ne.symm h₄, Ne.symm h₆, h₉, h₁₀, h₇, h₈⟩

private theorem admissible_products_ne {b : ℕ} {r q : PrimePair H C}
    (h : AdmissiblePairExchange b r q) : pairProduct r ≠ pairProduct q := by
  intro he
  have hd : r.1.val.val ∣ q.1.val.val * q.2.val.val :=
    by
      change r.1.val.val ∣ pairProduct q
      rw [← he]
      exact dvd_mul_right _ _
  rcases prime_divides_product hd with e | hd
  · exact h.2.2.1 (Subtype.ext e)
  · exact h.2.2.2.1 (Subtype.ext (Subtype.ext
      ((Nat.dvd_prime q.2.val.property).mp hd |>.resolve_left r.1.val.property.ne_one)))

private def exchangeMass (a : PrimePair H C × PrimePair H C) : ℝ :=
  pairCoefficient a.1 a.2 / (pairProduct a.2 : ℝ)

private theorem exchangeMass_nonneg (a : PrimePair H C × PrimePair H C) :
    0 ≤ exchangeMass a :=
  div_nonneg (coefficient_nonneg _ _) (Nat.cast_nonneg _)

private theorem exchangeMass_swap_le (a : PrimePair H C × PrimePair H C) :
    exchangeMass a.swap ≤ 4 * exchangeMass a := by
  by_cases he : pairBinIndex a.1 = pairBinIndex a.2
  · have hr : 0 < (pairProduct a.1 : ℝ) := by exact_mod_cast pairProduct_pos a.1
    have hq : 0 < (pairProduct a.2 : ℝ) := by exact_mod_cast pairProduct_pos a.2
    have hratio := (productComparison a.1 a.2 he).2
    have hle := (div_le_iff₀ hr).mp hratio
    have hinv : 1 / (pairProduct a.1 : ℝ) ≤ 4 / (pairProduct a.2 : ℝ) := by
      apply (div_le_div_iff₀ hr hq).mpr
      simpa using hle
    change pairCoefficient a.2 a.1 / (pairProduct a.1 : ℝ) ≤
      4 * (pairCoefficient a.1 a.2 / (pairProduct a.2 : ℝ))
    rw [symmetry a.2 a.1]
    calc
      _ = pairCoefficient a.1 a.2 * (1 / (pairProduct a.1 : ℝ)) := by ring
      _ ≤ pairCoefficient a.1 a.2 * (4 / (pairProduct a.2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv (coefficient_nonneg a.1 a.2)
      _ = _ := by ring
  · simp [exchangeMass, pairCoefficient, he, Ne.symm he]

/-- Swapping an exchange reverses the product inequality and changes its mass by
a factor of at most four. -/
private theorem one_fifth_exchangeMass (H : ℕ) (C : ℝ) (b : ℕ) :
    (∑ a ∈ admissiblePairExchanges H C b, exchangeMass a) ≤
      5 * ∑ a ∈ increasingExchanges H C b, exchangeMass a := by
  classical
  let s := admissiblePairExchanges H C b
  let t := increasingExchanges H C b
  let u := s.filter fun a => ¬ pairProduct a.1 < pairProduct a.2
  have hu : ∑ a ∈ u, exchangeMass a = ∑ a ∈ t, exchangeMass a.swap := by
    apply Finset.sum_equiv (Equiv.prodComm _ _)
    · intro a
      change a ∈ u ↔ a.swap ∈ increasingExchanges H C b
      simp only [u, s, admissiblePairExchanges, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_increasingExchanges, Prod.fst_swap, Prod.snd_swap]
      rw [← admissible_swap (b := b) (r := a.1) (q := a.2)]
      exact and_congr_right fun ha => ⟨fun hn => lt_of_le_of_ne (le_of_not_gt hn)
        (Ne.symm (admissible_products_ne ha)), fun hl => not_lt_of_ge hl.le⟩
    · simp
  change s.sum exchangeMass ≤ 5 * t.sum exchangeMass
  rw [← Finset.sum_filter_add_sum_filter_not s
    (fun a => pairProduct a.1 < pairProduct a.2) exchangeMass]
  change t.sum exchangeMass + u.sum exchangeMass ≤ _
  rw [hu]
  have h := Finset.sum_le_sum (s := t) (fun a _ => exchangeMass_swap_le a)
  rw [← Finset.mul_sum] at h
  linarith

private def blockedPrimes (H : ℕ) (C : ℝ) (b : ℕ) : Finset (PoolPrime H C) := by
  classical
  exact Finset.univ.filter fun p => p.val.val ∣ b

private theorem mem_blockedPrimes {b : ℕ} {p : PoolPrime H C} :
    p ∈ blockedPrimes H C b ↔ p.val.val ∣ b := by
  classical
  simp [blockedPrimes]

private theorem card_blockedPrimes {b : ℕ} (hb : AdmissibleMultiplier H C b) :
    (blockedPrimes H C b).card ≤ walkLength H C := by
  classical
  obtain ⟨j, hj, steps, rfl⟩ := hb
  have hsub : blockedPrimes H C (∏ t, (steps t).val.val) ⊆ Finset.univ.image steps := by
    intro p hp
    obtain ⟨t, ht, hd⟩ := (p.val.property.prime.dvd_finsetProd_iff _).mp
      (mem_blockedPrimes.mp hp)
    have he := (Nat.dvd_prime (steps t).val.property).mp hd |>.resolve_left p.val.property.ne_one
    exact Finset.mem_image.mpr ⟨t, ht, Subtype.ext (Subtype.ext he.symm)⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simpa using hj))

private theorem binSize_le_prime (p : PoolPrime H C) : binSize (binExponent p).val ≤ p.val.val := by
  let i := (binExponent p).val
  have h := (CodingDraws.memBinPrimes i p.val).mp (bin_mem p)
  have hc : (binPrimes i).card ≤ (Finset.Ioc (2^i : ℕ) (2^(i+1))).card := by
    apply Finset.card_le_card_of_injOn (fun q : Nat.Primes => q.val)
    · intro q hq
      exact Finset.mem_Ioc.mpr ((CodingDraws.memBinPrimes i q).mp hq)
    · exact Subtype.val_injective.injOn
  change (binPrimes i).card ≤ p.val.val
  rw [Nat.card_Ioc, pow_succ] at hc
  have hh : 2 ^ i * 2 - 2 ^ i = (2 : ℕ) ^ i := by omega
  rw [hh] at hc
  exact hc.trans h.1.le

private def allowedInBin (i : ↥(bins H C)) (F : Finset (PoolPrime H C)) :
    Finset (PoolPrime H C) := by
  classical
  exact (Finset.univ.filter (fun p => binExponent p = i)) \ F

private theorem mem_allowedInBin {i : ↥(bins H C)} {F : Finset (PoolPrime H C)}
    {p : PoolPrime H C} : p ∈ allowedInBin i F ↔ binExponent p = i ∧ p ∉ F := by
  classical
  simp [allowedInBin]

private theorem allowedInBin_card {i : ↥(bins H C)} {F : Finset (PoolPrime H C)}
    (hF : 2 * F.card ≤ binSize i.val) :
    (binSize i.val : ℝ) / 2 ≤ (allowedInBin i F).card := by
  classical
  have hcard := Finset.card_le_card (s := F ∩ (Finset.univ.filter
    (fun p : PoolPrime H C => binExponent p = i))) (Finset.inter_subset_left)
  have h : binSize i.val ≤ 2 * (allowedInBin i F).card := by
    unfold allowedInBin
    rw [Finset.card_sdiff, fiber_card]
    omega
  have h' : (binSize i.val : ℝ) ≤ 2 * ((allowedInBin i F).card : ℝ) := by exact_mod_cast h
  linarith

open private bins_eq_Ico count_eq lastBoundary logHeight_atTop
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CodingBins

private theorem exponent_match {r q : PrimePair H C}
    (h : (binExponent r.1).val + (binExponent r.2).val =
      (binExponent q.1).val + (binExponent q.2).val) :
    pairBinIndex r = pairBinIndex q := by
  obtain ⟨a, b, hab⟩ := bins_interval ⟨_, (binExponent r.1).property⟩
  have hi (p : PoolPrime H C) : a ≤ (binExponent p).val :=
    (Finset.mem_Ico.mp (show (binExponent p).val ∈ Finset.Ico a b from
      Eq.mp (congrArg (fun t : Finset ℕ => (binExponent p).val ∈ t) hab)
        (binExponent p).property)).1
  simp only [pairBinIndex, binIndex, interval_ordinal _ a b hab]
  have := hi r.1
  have := hi r.2
  have := hi q.1
  have := hi q.2
  omega

private def matchedFirstBins (q : PrimePair H C) : Finset ℕ :=
  let s := (binExponent q.1).val + (binExponent q.2).val
  (bins H C).filter fun i => i ≤ s ∧ s - i ∈ bins H C

private theorem matchedFirstBins_card (q : PrimePair H C) (hL : 0 < logHeight H)
    (h₁ : (binExponent q.1).val ∈ middleBins H C)
    (h₂ : (binExponent q.2).val ∈ middleBins H C) :
    binCount H C ≤ 3 * (matchedFirstBins q).card := by
  let a := firstBin H C
  let J := binCount H C
  let s := (binExponent q.1).val + (binExponent q.2).val
  have hb_eq : bins H C = Finset.Ico a (lastBoundary H C) := bins_eq_Ico hL
  have hba : a ≤ lastBoundary H C := by
    have hm := (binExponent q.1).property
    have hm' := Finset.mem_Ico.mp (Eq.mp
      (congrArg (fun t : Finset ℕ => (binExponent q.1).val ∈ t) hb_eq) hm)
    omega
  have he : bins H C = Finset.Ico a (a + J) := by
    rw [hb_eq]
    congr 1
    have hj : J = lastBoundary H C - a := count_eq hL
    omega
  have hu := (Finset.mem_filter.mp h₁).2
  have hv := (Finset.mem_filter.mp h₂).2
  change a + J / 3 ≤ (binExponent q.1).val ∧
    (binExponent q.1).val < a + 2 * J / 3 at hu
  change a + J / 3 ≤ (binExponent q.2).val ∧
    (binExponent q.2).val < a + 2 * J / 3 at hv
  let R := Finset.Ico (max a (s + 1 - (a + J))) (min (a + J) (s + 1 - a))
  have hsub : R ⊆ matchedFirstBins q := by
    intro i hi
    obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hi
    change max a (s + 1 - (a + J)) ≤ i at hl
    change i < min (a + J) (s + 1 - a) at hr
    unfold matchedFirstBins
    simp only [Finset.mem_filter, he, Finset.mem_Ico]
    have := le_max_left a (s + 1 - (a + J))
    have := le_max_right a (s + 1 - (a + J))
    have := min_le_left (a + J) (s + 1 - a)
    have := min_le_right (a + J) (s + 1 - a)
    omega
  have hR : J ≤ 3 * R.card := by
    change J ≤ 3 * (Finset.Ico _ _).card
    rw [Nat.card_Ico]
    dsimp [s]
    omega
  exact hR.trans (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))

private def columnSummand (b : ℕ) (q r : PrimePair H C) : ℝ := by
  classical
  exact if AdmissiblePairExchange b r q then pairCoefficient r q else 0

private theorem columnSummand_nonneg (b : ℕ) (q r : PrimePair H C) :
    0 ≤ columnSummand b q r := by
  classical
  unfold columnSummand
  split
  · exact coefficient_nonneg _ _
  · exact le_rfl

/-- For each first label, exclude that label as well before drawing the second.
The two bin cardinality bounds each contribute a factor of one half. -/
private theorem matching_bin_sum_lower {b : ℕ} {q : PrimePair H C} {K : ℝ}
    (hK : 1 ≤ K)
    (hcmp : ∀ r : PrimePair H C, pairBinIndex r = pairBinIndex q →
      (pairBinSize q : ℝ) ≤ K * (pairBinSize r : ℝ))
    (hsize : ∀ i ∈ bins H C, 2 * ((blockedPrimes H C b).card + 3) ≤ binSize i)
    (hq : q.1 ≠ q.2) (hq₁ : q.1 ∉ blockedPrimes H C b) (hq₂ : q.2 ∉ blockedPrimes H C b)
    (i j : ↥(bins H C))
    (he : i.val + j.val = (binExponent q.1).val + (binExponent q.2).val) :
    1 / (4 * (binCount H C : ℝ) * K) ≤
      ∑ p ∈ (Finset.univ : Finset (PoolPrime H C)).filter (fun p => binExponent p = i),
        ∑ p' : PoolPrime H C, columnSummand b q (p,p') := by
  classical
  let J : ℝ := binCount H C
  let n : ℝ := binSize i.val
  let m : ℝ := binSize j.val
  have hJ : 0 < J := by
    change 0 < ((bins H C).card : ℝ)
    exact_mod_cast (Finset.card_pos.mpr ⟨i.val, i.property⟩ : 0 < (bins H C).card)
  have hn : 0 < n := by
    have hi := hsize i i.property
    change 0 < (binSize i.val : ℝ)
    exact_mod_cast (show 0 < binSize i.val by omega)
  have hm : 0 < m := by
    have hj := hsize j j.property
    change 0 < (binSize j.val : ℝ)
    exact_mod_cast (show 0 < binSize j.val by omega)
  have hK0 : 0 < K := by linarith
  let B := blockedPrimes H C b
  let F := insert q.1 (insert q.2 B)
  let A := allowedInBin i F
  let c : ℝ := 1 / (J * K * n * m)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hF : F.card ≤ B.card + 2 := by
    have ha := Finset.card_insert_le q.1 (insert q.2 B)
    have hb := Finset.card_insert_le q.2 B
    change F.card ≤ B.card + 2
    dsimp only [F]
    omega
  have hA : n / 2 ≤ (A.card : ℝ) := allowedInBin_card (by
    have hi := hsize i i.property
    change 2 * (B.card + 3) ≤ _ at hi
    omega)
  have hrow (p : PoolPrime H C) (hp : p ∈ A) :
      (m / 2) * c ≤ ∑ p' : PoolPrime H C, columnSummand b q (p,p') := by
    let A' := allowedInBin j (insert p F)
    have hA' : m / 2 ≤ (A'.card : ℝ) := allowedInBin_card (by
      have hj := hsize j j.property
      have hh := Finset.card_insert_le p F
      change 2 * (B.card + 3) ≤ _ at hj
      omega)
    have hp' := mem_allowedInBin.mp hp
    have hterm (p' : PoolPrime H C) (hp'₂ : p' ∈ A') :
        c ≤ columnSummand b q (p,p') := by
      have hp'' := mem_allowedInBin.mp hp'₂
      have hmem₁ : p ≠ q.1 ∧ p ≠ q.2 ∧ p ∉ B := by simpa [F] using hp'.2
      have hmem₂ : p' ≠ p ∧ p' ≠ q.1 ∧ p' ≠ q.2 ∧ p' ∉ B := by
        simpa [F] using hp''.2
      have had : AdmissiblePairExchange b (p,p') q :=
        ⟨Ne.symm hmem₂.1, hq, hmem₁.1, hmem₁.2.1, hmem₂.2.1, hmem₂.2.2.1,
          mt mem_blockedPrimes.mpr hmem₁.2.2, mt mem_blockedPrimes.mpr hmem₂.2.2.2,
          mt mem_blockedPrimes.mpr hq₁, mt mem_blockedPrimes.mpr hq₂⟩
      have heq : pairBinIndex (p,p') = pairBinIndex q := by
        apply exponent_match
        simpa only [hp'.1, hp''.1] using he
      have hsz : (pairBinSize (p,p') : ℝ) = n * m := by
        simp only [pairBinSize, Nat.cast_mul, hp'.1, hp''.1, n, m]
      have hmax : max (pairBinSize q : ℝ) (pairBinSize (p,p') : ℝ) ≤ K * (n*m) := by
        rw [max_le_iff, hsz]
        exact ⟨by simpa only [hsz] using hcmp (p,p') heq,
          le_mul_of_one_le_left (by positivity) hK⟩
      rw [columnSummand, ite_eq_left had, pairCoefficient, ite_eq_left heq]
      apply one_div_le_one_div_of_le
      · have hh : 0 < (pairBinSize (p,p') : ℝ) := hsz.symm ▸ mul_pos hn hm
        exact mul_pos hJ (hh.trans_le (le_max_right _ _))
      · calc
          _ ≤ J * (K * (n*m)) := mul_le_mul_of_nonneg_left hmax hJ.le
          _ = J * K * n * m := by ring
    calc
      _ ≤ (A'.card : ℝ) * c := mul_le_mul_of_nonneg_right hA' hc
      _ = ∑ _p' ∈ A', c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p' ∈ A', columnSummand b q (p,p') := Finset.sum_le_sum hterm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun p' _ _ => columnSummand_nonneg b q (p,p'))
  calc
    _ = (n / 2) * ((m / 2) * c) := by
      change 1 / (4 * J * K) = _
      dsimp [c]
      field_simp
      ring
    _ ≤ (A.card : ℝ) * ((m / 2) * c) := mul_le_mul_of_nonneg_right hA (by positivity)
    _ = ∑ _p ∈ A, (m / 2) * c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ A, ∑ p' : PoolPrime H C, columnSummand b q (p,p') := Finset.sum_le_sum hrow
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_allowedInBin.mp hp).1⟩)
      (fun p _ _ => Finset.sum_nonneg fun p' _ => columnSummand_nonneg b q (p,p'))

private theorem column_gain_lower {b : ℕ} {q : PrimePair H C} {K : ℝ}
    (hL : 0 < logHeight H) (hK : 1 ≤ K)
    (hcmp : ∀ r : PrimePair H C, pairBinIndex r = pairBinIndex q →
      (pairBinSize q : ℝ) ≤ K * (pairBinSize r : ℝ))
    (hsize : ∀ i ∈ bins H C, 2 * ((blockedPrimes H C b).card + 3) ≤ binSize i)
    (hq : q.1 ≠ q.2) (hq₁ : q.1 ∉ blockedPrimes H C b) (hq₂ : q.2 ∉ blockedPrimes H C b)
    (hm₁ : (binExponent q.1).val ∈ middleBins H C)
    (hm₂ : (binExponent q.2).val ∈ middleBins H C) :
    1 / (12 * K) ≤ ∑ r : PrimePair H C, columnSummand b q r := by
  classical
  let J : ℝ := binCount H C
  have hJ : 0 < J := by
    change 0 < ((bins H C).card : ℝ)
    exact_mod_cast Finset.card_pos.mpr ⟨_, (binExponent q.1).property⟩
  let d : ℝ := 1 / (4 * J * K)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  let g (i : ℕ) : ℝ :=
    ∑ p ∈ (Finset.univ : Finset (PoolPrime H C)).filter (fun p => (binExponent p).val = i),
      ∑ p' : PoolPrime H C, columnSummand b q (p,p')
  have hind (i : ℕ) (hi : i ∈ matchedFirstBins q) : d ≤ g i := by
    have hi' := Finset.mem_filter.mp hi
    let ii : ↥(bins H C) := ⟨i, hi'.1⟩
    let jj : ↥(bins H C) := ⟨_, hi'.2.2⟩
    have he : ii.val + jj.val = (binExponent q.1).val + (binExponent q.2).val :=
      Nat.add_sub_of_le hi'.2.1
    have ht := matching_bin_sum_lower hK hcmp hsize hq hq₁ hq₂ ii jj he
    change d ≤ g i
    dsimp only [g]
    convert ht using 2
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => Subtype.ext (show (binExponent p).val = ii.val from h),
      fun h => congrArg (fun j : ↥(bins H C) => j.val) h⟩
  have hcard : J / 3 ≤ ((matchedFirstBins q).card : ℝ) := by
    have h := matchedFirstBins_card q hL hm₁ hm₂
    have h' : J ≤ 3 * ((matchedFirstBins q).card : ℝ) := by
      dsimp [J]
      exact_mod_cast h
    linarith
  rw [Fintype.sum_prod_type]
  rw [← Finset.sum_fiberwise_of_maps_to
    (t := bins H C) (fun p _ => (binExponent p).property)]
  calc
    _ = (J / 3) * d := by
      dsimp [d]
      field_simp
      ring
    _ ≤ ((matchedFirstBins q).card : ℝ) * d := mul_le_mul_of_nonneg_right hcard hd
    _ = ∑ _i ∈ matchedFirstBins q, d := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ matchedFirstBins q, g i := Finset.sum_le_sum hind
    _ ≤ ∑ i ∈ bins H C, g i := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => columnSummand_nonneg b q _)
    _ = _ := rfl

private theorem walkLength_pos_eventually {C : ℝ} (hC : 0 < C) :
    ∀ᶠ H : ℕ in atTop, 0 < walkLength H C := by
  have he := Real.isLittleO_log_id_atTop.def (show 0 < (1 / 100000 : ℝ) / (4*C) by positivity)
  filter_upwards [logHeight_atTop.eventually_gt_atTop 1, logHeight_atTop.eventually he] with H hL hh
  have hℓ : 0 < logLogHeight H := Real.log_pos hL
  change ‖logLogHeight H‖ ≤ (1 / 100000 : ℝ) / (4*C) * ‖logHeight H‖ at hh
  rw [Real.norm_of_nonneg hℓ.le, Real.norm_of_nonneg (by linarith : 0 ≤ logHeight H)] at hh
  have hden : 0 < 4 * C * logLogHeight H := by positivity
  have hle : 1 ≤ (1 / 100000 : ℝ) * logHeight H / (4*C*logLogHeight H) := by
    apply (le_div_iff₀ hden).mpr
    rw [one_mul]
    rw [div_mul_eq_mul_div] at hh
    have h := (le_div_iff₀ (show 0 < 4*C by positivity)).mp hh
    linarith
  have hf : 1 ≤ ⌊(1 / 100000 : ℝ) * logHeight H / (4*C*logLogHeight H)⌋₊ :=
    (Nat.le_floor_iff' (by decide : (1 : ℕ) ≠ 0)).mpr (by exact_mod_cast hle)
  unfold walkLength
  omega

private def middlePrimes (H : ℕ) (C : ℝ) : Finset (PoolPrime H C) := by
  classical
  exact Finset.univ.filter fun p => (binExponent p).val ∈ middleBins H C

private theorem mem_middlePrimes {p : PoolPrime H C} :
    p ∈ middlePrimes H C ↔ (binExponent p).val ∈ middleBins H C := by
  classical
  simp [middlePrimes]

private theorem middlePrimes_mass (H : ℕ) (C : ℝ) :
    ∑ p ∈ middlePrimes H C, (p.val.val : ℝ)⁻¹ = reciprocalMass (middlePool H C) := by
  classical
  unfold reciprocalMass
  apply Finset.sum_bij (fun p _ => p.val)
  · intro p hp
    exact Finset.mem_biUnion.mpr ⟨_, mem_middlePrimes.mp hp, bin_mem p⟩
  · intro p _ q _ h
    exact Subtype.ext h
  · intro p hp
    obtain ⟨i, hi, hp'⟩ := Finset.mem_biUnion.mp hp
    let ii : ↥(bins H C) := ⟨i, (Finset.mem_filter.mp hi).1⟩
    let pp : PoolPrime H C := ⟨p, Finset.mem_biUnion.mpr ⟨i, ii.property, hp'⟩⟩
    have h := (CodingPairData.binExponent_correct pp ii).mp hp'
    exact ⟨pp, mem_middlePrimes.mpr (by simpa only [h] using hi), rfl⟩
  · intros
    rfl

private theorem exchangeMass_column_sum (H : ℕ) (C : ℝ) (b : ℕ) :
    (∑ a ∈ admissiblePairExchanges H C b, exchangeMass a) =
      ∑ q : PrimePair H C, (∑ r : PrimePair H C, columnSummand b q r) / (pairProduct q : ℝ) := by
  classical
  rw [admissiblePairExchanges, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : AdmissiblePairExchange b r q <;> simp [h, columnSummand, exchangeMass]

/-- Delete the multiplier primes before forming ordered pairs. Erasing the first
label from the second draw handles the diagonal. -/
private theorem exchangeMass_middle_lower {b : ℕ} {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 < δ)
    (hL : 0 < logHeight H)
    (hcmp : ∀ r q : PrimePair H C, pairBinIndex r = pairBinIndex q →
      (pairBinSize q : ℝ) ≤ K * (pairBinSize r : ℝ))
    (hsize : ∀ i ∈ bins H C, 2 * ((blockedPrimes H C b).card + 3) ≤ binSize i)
    (hpool : 3 * δ ≤ reciprocalMass (middlePool H C))
    (hr : ∀ p : PoolPrime H C, (p.val.val : ℝ)⁻¹ ≤ δ / (walkLength H C : ℝ))
    (hm : 0 < walkLength H C)
    (hb : AdmissibleMultiplier H C b) :
    δ ^ 2 / (12 * K) ≤ ∑ a ∈ admissiblePairExchanges H C b, exchangeMass a := by
  classical
  let M := middlePrimes H C
  let B := blockedPrimes H C b
  let A := M \ B
  let w (p : PoolPrime H C) : ℝ := (p.val.val : ℝ)⁻¹
  have hw (p : PoolPrime H C) : 0 ≤ w p := by dsimp [w]; positivity
  have hm0 : 0 < (walkLength H C : ℝ) := by exact_mod_cast hm
  have hm1 : 1 ≤ (walkLength H C : ℝ) := by exact_mod_cast hm
  have hpoint (p : PoolPrime H C) : w p ≤ δ :=
    (hr p).trans (div_le_self hδ.le hm1)
  have hB : ∑ p ∈ B, w p ≤ δ := by
    have hcard : (B.card : ℝ) ≤ walkLength H C := by exact_mod_cast card_blockedPrimes hb
    calc
      _ ≤ ∑ _p ∈ B, δ / (walkLength H C : ℝ) := Finset.sum_le_sum fun p _ => hr p
      _ = (B.card : ℝ) * (δ / (walkLength H C : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (walkLength H C : ℝ) * (δ / (walkLength H C : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by field_simp
  have hA : 2 * δ ≤ ∑ p ∈ A, w p := by
    have hsub : ∑ p ∈ M ∩ B, w p ≤ ∑ p ∈ B, w p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun p _ _ => hw p)
    have heq : ∑ p ∈ A, w p + ∑ p ∈ M ∩ B, w p = ∑ p ∈ M, w p := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
    have hh := middlePrimes_mass H C
    change ∑ p ∈ M, w p = _ at hh
    linarith
  have hrow (p : PoolPrime H C) (hp : p ∈ A) : δ ≤ ∑ q ∈ A.erase p, w q := by
    have hh := Finset.sum_erase_add A w hp
    linarith [hpoint p]
  let d : ℝ := 1 / (12 * K)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  let g (q : PrimePair H C) : ℝ :=
    (∑ r : PrimePair H C, columnSummand b q r) / (pairProduct q : ℝ)
  have hg (q : PrimePair H C) : 0 ≤ g q :=
    div_nonneg (Finset.sum_nonneg fun r _ => columnSummand_nonneg b q r) (Nat.cast_nonneg _)
  have hterm (p : PoolPrime H C) (hp : p ∈ A) (p' : PoolPrime H C) (hp' : p' ∈ A.erase p) :
      w p * w p' * d ≤ g (p,p') := by
    have h₁ := Finset.mem_sdiff.mp hp
    have h₂ := Finset.mem_sdiff.mp (Finset.mem_erase.mp hp').2
    have hl := column_gain_lower hL hK (fun r hr' => hcmp r (p,p') hr') hsize
      (Ne.symm (Finset.mem_erase.mp hp').1) h₁.2 h₂.2
      (mem_middlePrimes.mp h₁.1) (mem_middlePrimes.mp h₂.1)
    have he : w p * w p' * d = d / (pairProduct (p,p') : ℝ) := by
      simp only [w, pairProduct, Nat.cast_mul, mul_inv, div_eq_mul_inv]
      ring
    rw [he]
    exact div_le_div_of_nonneg_right hl (Nat.cast_nonneg _)
  have hlrow (p : PoolPrime H C) (hp : p ∈ A) : w p * (δ * d) ≤ ∑ p', g (p,p') := by
    calc
      _ ≤ w p * ((∑ p' ∈ A.erase p, w p') * d) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hrow p hp) hd) (hw p)
      _ = ∑ p' ∈ A.erase p, w p * w p' * d := by
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p' _
        ring
      _ ≤ ∑ p' ∈ A.erase p, g (p,p') := Finset.sum_le_sum (hterm p hp)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hg _)
  rw [exchangeMass_column_sum, Fintype.sum_prod_type]
  calc
    _ = δ * (δ * d) := by dsimp [d]; ring
    _ ≤ (∑ p ∈ A, w p) * (δ * d) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ∑ p ∈ A, w p * (δ * d) := Finset.sum_mul ..
    _ ≤ ∑ p ∈ A, ∑ p', g (p,p') := Finset.sum_le_sum hlrow
    _ ≤ ∑ p : PoolPrime H C, ∑ p', g (p,p') :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => hg _)
    _ = _ := rfl

theorem gainLower : gainLowerStatement := by
  classical
  obtain ⟨K₀, hK₀, hcmp⟩ := sizeComparison
  let K : ℝ := max 1 K₀
  let δ : ℝ := Real.log (5 / 4) / 4
  have hδ : 0 < δ := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := by linarith
  let c : ℝ := δ ^ 2 / (960 * K)
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  intro C D hD hCD
  have hC : 0 < C := by linarith
  have hpool := (CodingBins.middleMassLimit C D hD hCD).eventually
    (Ioi_mem_nhds (show 3 * δ < Real.log (5/4) by dsimp [δ] at *; linarith))
  have hprod := (CodingBins.poolProductLimit C D hD hCD).eventually
    (Ioi_mem_nhds (show (1/4 : ℝ) < 1/2 by norm_num))
  filter_upwards [logHeight_atTop.eventually_gt_atTop 0,
    walkLength_pos_eventually hC, hcmp C D hD hCD, hpool, hprod,
    CodingBins.binsOutgrowWalk C D hD hCD 8,
    CodingBins.binsOutgrowWalk C D hD hCD (1 / δ)] with H hL hm hcm hp hprod hlarge hsmall
  intro b hb
  have hc₁ (r q : PrimePair H C) (he : pairBinIndex r = pairBinIndex q) :
      (pairBinSize q : ℝ) ≤ K * (pairBinSize r : ℝ) :=
    (hcm r q he).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  have hsize (i : ℕ) (hi : i ∈ bins H C) :
      2 * ((blockedPrimes H C b).card + 3) ≤ binSize i := by
    have hh : 8 * walkLength H C < binSize i := by exact_mod_cast hlarge i hi
    have hk := card_blockedPrimes hb
    omega
  have hr (p : PoolPrime H C) : (p.val.val : ℝ)⁻¹ ≤ δ / (walkLength H C : ℝ) := by
    have hsz : (binSize (binExponent p).val : ℝ) ≤ p.val.val := by exact_mod_cast binSize_le_prime p
    have hlt := (hsmall _ (binExponent p).property).trans_le hsz
    have hp0 : 0 < (p.val.val : ℝ) := by exact_mod_cast p.val.property.pos
    have hm0 : 0 < (walkLength H C : ℝ) := by exact_mod_cast hm
    rw [← one_div]
    apply (div_le_div_iff₀ hp0 hm0).mpr
    have hlt' := (div_lt_iff₀ hδ).mp (by rwa [div_mul_eq_mul_div] at hlt)
    linarith
  have hall := exchangeMass_middle_lower hK hδ hL hc₁ hsize (le_of_lt hp) hr hm hb
  have hpart := one_fifth_exchangeMass H C b
  have hrhs : δ ^ 2 / (60 * K) ≤ ∑ a ∈ increasingExchanges H C b, exchangeMass a := by
    have h := hall.trans hpart
    have he : δ ^ 2 / (12 * K) = 5 * (δ ^ 2 / (60 * K)) := by ring
    linarith [he]
  calc
    c = (1 / 4 / 4) * (δ ^ 2 / (60 * K)) := by dsimp [c]; ring
    _ ≤ (∏ p ∈ pool H C, (1 - (p.val : ℝ)⁻¹)) / 4 *
        (∑ a ∈ increasingExchanges H C b, exchangeMass a) :=
      mul_le_mul (by linarith [show (1/4 : ℝ) < _ from hprod]) hrhs
        (by positivity) (by linarith [show (1/4 : ℝ) < _ from hprod])
    _ ≤ _ := integral_gain_ge_exchange_sum H C b

abbrev boundedGainWeight : CodingPairDataSpec.gainWeightType :=
  CodingPairGainSpec.boundedGainWeight

theorem gainPointwise : gainPointwiseStatement := by
  classical
  intro H C b
  let good : Set ProfiniteInt := {z | ∀ p ∈ pool H C, z p ≠ 0}
  have hgood : MeasurableSet good := by
    have he : good = ⋂ p ∈ pool H C, {z : ProfiniteInt | z p ≠ 0} := by
      ext z
      simp [good]
    rw [he]
    exact MeasurableSet.biInter (pool H C).countable_toSet fun p _ =>
      (measurable_pi_apply p) (measurableSet_singleton 0).compl
  refine ⟨Measurable.ite hgood (measurable_gainWeight H C b) measurable_const, ?_, ?_⟩
  · intro z
    by_cases hz : ∀ p ∈ pool H C, z p ≠ 0
    · simpa only [CodingPairGainSpec.boundedGainWeight, ite_eq_left hz] using
        gainBounds H C b z hz
    · simp [CodingPairGainSpec.boundedGainWeight, show ¬ (∀ p ∈ pool H C, z p ≠ 0) from hz]
  · filter_upwards [CodingDraws.translatedCoordinatesNonzero] with z hz
    have hz' : ∀ p ∈ pool H C, z p ≠ 0 := fun p _ => by simpa using hz 0 p
    simp only [CodingPairGainSpec.boundedGainWeight, ite_eq_left hz']

theorem boundedGainWeight_integral (H : ℕ) (C : ℝ) (b : ℕ) :
    (∫ z, boundedGainWeight H C b z ∂ProfiniteInt.haar) =
      ∫ z, gainWeight H C b z ∂ProfiniteInt.haar :=
  integral_congr_ae (gainPointwise H C b).2.2


/-- The bounded gain can be used in a test that reads only pool valuations. -/
theorem boundedGainWeight_eq_of_valuation (H : ℕ) (C : ℝ) (b : ℕ) {z y : ProfiniteInt}
    (h : ∀ p ∈ pool H C, LocalUniformity.Compatible.valuation p.val (z p) =
      LocalUniformity.Compatible.valuation p.val (y p)) :
    boundedGainWeight H C b z = boundedGainWeight H C b y := by
  classical
  have hzero {z' y' : ProfiniteInt} {p : Nat.Primes}
      (he : LocalUniformity.Compatible.valuation p.val (z' p) =
        LocalUniformity.Compatible.valuation p.val (y' p)) (hz : z' p = 0) : y' p = 0 := by
    by_contra hy
    rw [hz, LocalUniformity.Compatible.Results.valuationZero p.val,
      CodingDraws.valuationNatCorrect p y' hy] at he
    exact WithTop.top_ne_coe he
  have hgood : (∀ p ∈ pool H C, z p ≠ 0) ↔ (∀ p ∈ pool H C, y p ≠ 0) :=
    ⟨fun hz p hp hy => hz p hp (hzero (h p hp).symm hy),
      fun hy p hp hz => hy p hp (hzero (h p hp) hz)⟩
  by_cases hz : ∀ p ∈ pool H C, z p ≠ 0
  · have hy := hgood.mp hz
    have hv (p : PoolPrime H C) : valuationNat p.val z = valuationNat p.val y := by
      have he := h p.val p.property
      rw [CodingDraws.valuationNatCorrect p.val z (hz p.val p.property),
        CodingDraws.valuationNatCorrect p.val y (hy p.val p.property)] at he
      exact_mod_cast he
    have hd (p : PoolPrime H C) :
        ProfiniteInt.Divides p.val.val z ↔ ProfiniteInt.Divides p.val.val y := by
      rw [prime_divides_iff _ _ (hz p.val p.property), prime_divides_iff _ _ (hy p.val p.property),
        hv p]
    simp only [boundedGainWeight, CodingPairGainSpec.boundedGainWeight, ite_eq_left hz, ite_eq_left hy]
    change (∑ a ∈ increasingExchanges H C b,
      if PairDivides a.2 z then pairCoefficient a.1 a.2 else 0) /
        (totalValuationAtLeastOne H C z : ℝ)^2 =
      (∑ a ∈ increasingExchanges H C b,
      if PairDivides a.2 y then pairCoefficient a.1 a.2 else 0) /
        (totalValuationAtLeastOne H C y : ℝ)^2
    have hN : totalValuationAtLeastOne H C z = totalValuationAtLeastOne H C y := by
      unfold totalValuationAtLeastOne totalValuation
      simp only [hv]
    rw [hN]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    have hq := (mem_increasingExchanges.mp ha).1.2.1
    have hh : PairDivides a.2 z ↔ PairDivides a.2 y :=
      (pair_divides_iff a.2 hq z).trans
        ((and_congr (hd a.2.1) (hd a.2.2)).trans (pair_divides_iff a.2 hq y).symm)
    exact ite_congr (propext hh) (fun _ => rfl) (fun _ => rfl)
  · simp only [boundedGainWeight, CodingPairGainSpec.boundedGainWeight, ite_eq_right hz,
      ite_eq_right (mt hgood.mpr hz)]

theorem boundedGainWeight_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ C D : ℝ, 1 < D → D + 20 < C →
      ∀ᶠ H : ℕ in atTop, ∀ b : ℕ, AdmissibleMultiplier H C b →
        c ≤ ∫ z, boundedGainWeight H C b z ∂ProfiniteInt.haar := by
  obtain ⟨c, hc, h⟩ := gainLower
  refine ⟨c, hc, fun C D hD hCD => ?_⟩
  filter_upwards [h C D hD hCD] with H hH b hb
  rw [boundedGainWeight_integral]
  exact hH b hb


end

end OrdinaryV89.CodingPairGain
