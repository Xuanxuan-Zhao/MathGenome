import MathGenome.Internal.ShiftLimits.ShiftLimits.Counts.Marks
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.CountTightness
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Choose.Sum

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology ENNReal

namespace ShiftLimits

open CountTightnessSpec

noncomputable section

private theorem prefixMean_sum {ι : Type*} (N : ℕ+) (s : Finset ι) (f : ι → ℕ → ℝ) :
    prefixMean N (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, prefixMean N (f i) := by
  unfold prefixMean
  rw [Finset.sum_comm, Finset.sum_div]

private theorem prefixMean_const_mul (N : ℕ+) (c : ℝ) (f : ℕ → ℝ) :
    prefixMean N (fun n => c * f n) = c * prefixMean N f := by
  rw [prefixMean, prefixMean, ← Finset.mul_sum, mul_div_assoc]

private theorem prefixMean_indicator_dvd (N : ℕ+) (p : ℕ) :
    prefixMean N (fun n => if p ∣ n then 1 else 0) = (((N : ℕ) / p : ℕ) : ℝ) / (N : ℕ) := by
  have h : (Finset.Icc 1 (N : ℕ)).filter (p ∣ ·) =
      (Finset.range ((N : ℕ) + 1)).filter (fun k => k ≠ 0 ∧ p ∣ k) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    omega
  rw [prefixMean, ← Finset.natCast_card_filter, h, Nat.card_multiples']

private theorem primeCount_eq_card (B : Finset ℕ) (n : ℕ) :
    primeCount B n = (B.filter (· ∣ n)).card := by
  exact (Finset.card_filter _ _).symm

private theorem descFactorial_eq_sum_embeddings (B : Finset ℕ) (n l : ℕ) :
    ((primeCount B n).descFactorial l : ℝ) =
      ∑ q : Fin l ↪ ↥B, if ∀ i, (q i : ℕ) ∣ n then 1 else 0 := by
  classical
  let G := B.filter (· ∣ n)
  let Good := {q : Fin l ↪ ↥B // ∀ i, (q i : ℕ) ∣ n}
  let e : (Fin l ↪ ↥G) ≃ Good :=
    { toFun := fun q => ⟨
        ⟨fun i => ⟨q i, (Finset.mem_filter.mp (q i).property).1⟩,
          fun i j h => by
            have hv := congrArg (fun x : ↥B => (x : ℕ)) h
            exact q.injective (Subtype.ext hv)⟩,
        fun i => (Finset.mem_filter.mp (q i).property).2⟩
      invFun := fun q => ⟨fun i => ⟨q.val i, Finset.mem_filter.mpr ⟨(q.val i).property, q.property i⟩⟩,
        fun i j h => q.val.injective (Subtype.ext (congrArg (fun x : ↥G => (x : ℕ)) h))⟩
      left_inv := fun q => by ext; rfl
      right_inv := fun q => by apply Subtype.ext; ext; rfl }
  have hc := Fintype.card_congr e
  rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin] at hc
  rw [primeCount_eq_card, ← Finset.natCast_card_filter]
  have hGood : Fintype.card Good =
      (Finset.univ.filter (fun q : Fin l ↪ ↥B => ∀ i, (q i : ℕ) ∣ n)).card :=
    Fintype.card_of_subtype _ (fun q => by simp)
  exact congrArg (fun k : ℕ => (k : ℝ)) (hc.trans hGood)

private theorem prod_dvd_iff_forall {ι : Type*} {s : Finset ι} {p : ι → ℕ} {n : ℕ}
    (hp : ∀ i ∈ s, (p i).Prime) (hinj : Set.InjOn p s) :
    (∏ i ∈ s, p i) ∣ n ↔ ∀ i ∈ s, p i ∣ n := by
  constructor
  · exact fun h i hi => (Finset.dvd_prod_of_mem p hi).trans h
  · classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      intro h
      have hsub : s ⊆ insert i s := Finset.subset_insert _ _
      rw [Finset.prod_insert hi]
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (h i (Finset.mem_insert_self _ _))
        (ih (fun j hj => hp j (hsub hj)) (hinj.mono hsub) (fun j hj => h j (hsub hj)))
      apply Nat.Coprime.prod_right
      intro j hj
      exact (Nat.coprime_primes (hp i (Finset.mem_insert_self _ _)) (hp j (hsub hj))).mpr
        (fun he => hi (hinj (Finset.mem_insert_self _ _) (hsub hj) he ▸ hj))

private theorem mean_ordered_divisors {ι : Type*} [Fintype ι] (N : ℕ+) (p : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    prefixMean N (fun n => if ∀ i, p i ∣ n then 1 else 0) =
      (((N : ℕ) / (∏ i, p i) : ℕ) : ℝ) / (N : ℕ) := by
  have hd (n : ℕ) : (∏ i, p i) ∣ n ↔ ∀ i, p i ∣ n := by
    simpa using prod_dvd_iff_forall (s := Finset.univ) (n := n)
      (fun i _ => hp i) hinj.injOn
  simp only [← hd, prefixMean_indicator_dvd]

theorem mixedCountFactorial : mixedCountFactorialStatement := by
  classical
  unfold mixedCountFactorialStatement
  intro r N B l hdis hp
  have hm (n : ℕ) :
      (∏ a, ((primeCount (B a) n).descFactorial (l a) : ℝ)) =
        ∑ q : (∀ a, Fin (l a) ↪ ↥(B a)), if ∀ a i, (q a i : ℕ) ∣ n then 1 else 0 := by
    simp_rw [descFactorial_eq_sum_embeddings, Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : ∀ a i, (q a i : ℕ) ∣ n
    · simp [h]
    · rw [ite_eq_right h]
      obtain ⟨a, ha⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)
  simp_rw [hm]
  rw [prefixMean_sum]
  apply Finset.sum_congr rfl
  intro q _
  let p : (Σ a, Fin (l a)) → ℕ := fun i => q i.1 i.2
  have hpinj : Function.Injective p := by
    rintro ⟨a, i⟩ ⟨b, j⟩ h
    change (q a i : ℕ) = (q b j : ℕ) at h
    have hab : a = b := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdis hne) (q a i).property
        (h ▸ (q b j).property)
    subst b
    cases (q a).injective (Subtype.ext h)
    rfl
  have hpred (n : ℕ) : (∀ i, p i ∣ n) ↔ ∀ a i, (q a i : ℕ) ∣ n :=
    ⟨fun h a i => h ⟨a, i⟩, fun h i => h i.1 i.2⟩
  convert mean_ordered_divisors N p (fun i => hp i.1 _ (q i.1 i.2).property) hpinj using 1
  · apply congrArg (prefixMean N)
    funext n
    by_cases h : ∀ i, p i ∣ n
    · simp [h, (hpred n).mp h]
    · simp [h, mt (hpred n).mpr h]
  · simp [selectedPrimeProduct, Fintype.prod_sigma, p]

private theorem totalCount_eq_count_union {r : ℕ} {B : Fin r → Finset ℕ}
    (hd : Pairwise (fun a b => Disjoint (B a) (B b))) (n : ℕ) :
    totalPrimeCount (countVector B n) = primeCount (countBinsUnion B) n := by
  unfold totalPrimeCount countVector primeCount countBinsUnion
  unfold MarksSpec.totalPrimeCount MarksSpec.countVector MarksSpec.primeCount MarksSpec.countBinsUnion
  rw [Finset.sum_biUnion]
  exact fun a _ b _ hab => hd hab

private theorem cast_div_div_le_inv (N : ℕ+) {p : ℕ} (hp : 0 < p) :
    (((N : ℕ) / p : ℕ) : ℝ) / (N : ℕ) ≤ (1 : ℝ) / p := by
  have hn : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.property
  have hp' : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  rw [div_le_div_iff₀ hn hp', one_mul]
  exact_mod_cast Nat.div_mul_le_self (N : ℕ) p

private theorem primeCountFactorialBound (N : ℕ+) (B : Finset ℕ)
    (hp : ∀ p ∈ B, Nat.Prime p) (j : ℕ) :
    prefixMean N (fun n => ((primeCount B n).descFactorial j : ℝ)) ≤ reciprocalPrimeMass B ^ j := by
  classical
  simp_rw [descFactorial_eq_sum_embeddings]
  rw [prefixMean_sum]
  calc
    _ ≤ ∑ q : Fin j ↪ ↥B, ∏ i, (1 : ℝ) / (q i : ℕ) := by
      apply Finset.sum_le_sum
      intro q _
      have hmean := mean_ordered_divisors N (fun i : Fin j => (q i : ℕ))
        (fun i => hp _ (q i).property) (Subtype.val_injective.comp q.injective)
      convert_to (((N : ℕ) / (∏ i, (q i : ℕ)) : ℕ) : ℝ) / (N : ℕ) ≤ _ using 1
      · refine (congrArg (prefixMean N) ?_).trans hmean
        funext n
        by_cases h : ∀ i, (q i : ℕ) ∣ n <;> simp [h]
      simpa only [Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one] using
        cast_div_div_le_inv N (Finset.prod_pos fun i _ => (hp _ (q i).property).pos)
    _ ≤ ∑ q : Fin j → ↥B, ∏ i, (1 : ℝ) / (q i : ℕ) := by
      let e : (Fin j ↪ ↥B) ↪ (Fin j → ↥B) :=
        ⟨fun q => q, DFunLike.coe_injective⟩
      calc
        _ = ∑ q ∈ Finset.univ.map e, ∏ i, (1 : ℝ) / (q i : ℕ) :=
          (Finset.sum_map Finset.univ e
            (fun q : Fin j → ↥B => ∏ i, (1 : ℝ) / (q i : ℕ))).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun q _ _ => by positivity)
    _ = reciprocalPrimeMass B ^ j := by
      calc
        _ = (∑ p : ↥B, (1 : ℝ) / (p : ℕ)) ^ j :=
          (Fintype.sum_pow (fun p : ↥B => (1 : ℝ) / (p : ℕ)) j).symm
        _ = _ := by
          congr 1
          exact B.sum_attach (fun p : ℕ => (1 : ℝ) / p)

theorem totalCountFactorialBound : totalCountFactorialBoundStatement := by
  intro r N B C hdis hp hC j
  simp_rw [totalCount_eq_count_union hdis]
  have hprime : ∀ p ∈ countBinsUnion B, Nat.Prime p := by
    intro p h
    obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp h
    exact hp a p ha
  exact (primeCountFactorialBound N _ hprime j).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun p _ => by positivity) hC j)

private theorem pow_add_one_eq_sum_descFactorial (s : ℝ) {d M : ℕ} (hd : d ≤ M) :
    (1 + s) ^ d = ∑ j ∈ Finset.range (M + 1),
      (s ^ j / (j.factorial : ℝ)) * (d.descFactorial j : ℝ) := by
  rw [add_comm 1, add_pow]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hd))]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, one_pow, mul_one]
    field_simp
  · intro j _ hj
    have hj' : d < j := by simpa using hj
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hj']

theorem totalCountExponentialBound : totalCountExponentialBoundStatement := by
  intro r N B C hdis hp hC s hs
  have hC0 : 0 ≤ C := (Finset.sum_nonneg fun p _ => by positivity).trans hC
  let M := (countBinsUnion B).card
  have hpoint (n : ℕ) : totalPrimeCount (countVector B n) ≤ M := by
    rw [totalCount_eq_count_union hdis, primeCount_eq_card]
    exact Finset.card_filter_le _ _
  simp_rw [pow_add_one_eq_sum_descFactorial s (hpoint _)]
  rw [prefixMean_sum]
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (Real.sum_le_exp_of_nonneg (mul_nonneg hC0 hs) _)
  rw [prefixMean_const_mul, mul_pow]
  calc
    _ ≤ (s ^ j / (j.factorial : ℝ)) * C ^ j :=
      mul_le_mul_of_nonneg_left (totalCountFactorialBound N B C hdis hp hC j) (by positivity)
    _ = _ := by ring

private theorem countLaw_apply {r : ℕ} (N : ℕ+) (B : Fin r → Finset ℕ)
    (A : Set (PrimeCountVector r)) [DecidablePred (· ∈ A)] :
    (countLaw N B : Measure _) A =
      ENNReal.ofReal (prefixMean N (fun n => if countVector B n ∈ A then 1 else 0)) := by
  classical
  let I := Finset.Icc 1 (N : ℕ)
  let T := I.filter (fun n => countVector B n ∈ A)
  have hT : (T : Set ℕ) = (I : Set ℕ) ∩ (countVector B ⁻¹' A) := by
    ext n
    simp [T]
  have hI : I.card = (N : ℕ) := by simp [I, Nat.card_Icc]
  rw [countLaw, ProbabilityMeasure.map_apply' _ .of_discrete .of_discrete]
  change uniformOn (Set.Icc 1 (N : ℕ)) (countVector B ⁻¹' A) = _
  rw [← Finset.coe_Icc]
  rw [uniformOn, cond_apply I.measurableSet, ← hT, Measure.count_apply_finset,
    Measure.count_apply_finset, hI, prefixMean, ← Finset.natCast_card_filter]
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast N.property), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]

private theorem prefixMean_mono (N : ℕ+) {f g : ℕ → ℝ} (h : ∀ n, f n ≤ g n) :
    prefixMean N f ≤ prefixMean N g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ => h n) (by positivity)

theorem countLawsTight : countLawsTightStatement := by
  classical
  intro r N data
  obtain ⟨C, hC⟩ := data.mass_bounded
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  by_cases htop : ε = ⊤
  · exact ⟨∅, isCompact_empty, fun μ _ => htop ▸ le_top⟩
  have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  obtain ⟨M, hM⟩ := exists_nat_gt (max 0 (C / ε.toReal))
  have hMpos : (0 : ℝ) < M := (le_max_left _ _).trans_lt hM
  have hCε : C ≤ ε.toReal * M := by
    have := ((le_max_right 0 (C / ε.toReal)).trans_lt hM).le
    simpa [mul_comm] using (div_le_iff₀ hε').mp this
  let K : Set (PrimeCountVector r) := {x | ∀ a, x a ≤ M}
  have hK : K.Finite := Set.Finite.pi' (fun _ => Set.finite_le_nat M)
  refine ⟨K, hK.isCompact, ?_⟩
  rintro _ ⟨j, rfl⟩
  let B := data.bins j
  have hmoment := totalCountFactorialBound (N j) B C (data.disjoint_bins j)
    (fun a p h => (data.prime_mem j a p h).1) (hC j) 1
  simp only [Nat.descFactorial_one, pow_one] at hmoment
  have hind (n : ℕ) :
      (M : ℝ) * (if countVector B n ∈ Kᶜ then 1 else 0) ≤
        (totalPrimeCount (countVector B n) : ℝ) := by
    by_cases h : countVector B n ∈ K
    · simp [h]
    · have hh : ∃ a, M < countVector B n a := by simpa [K, not_forall] using h
      obtain ⟨a, ha⟩ := hh
      have hle : countVector B n a ≤ totalPrimeCount (countVector B n) :=
        Finset.single_le_sum (fun i _ => Nat.zero_le (countVector B n i)) (Finset.mem_univ a)
      simpa [h] using (show (M : ℝ) ≤ (totalPrimeCount (countVector B n) : ℝ) by
        exact_mod_cast ha.le.trans hle)
  have htail : prefixMean (N j) (fun n => if countVector B n ∈ Kᶜ then 1 else 0) ≤ ε.toReal := by
    have h := (prefixMean_mono (N j) hind).trans hmoment
    rw [prefixMean_const_mul] at h
    exact le_of_mul_le_mul_left (h.trans (by simpa [mul_comm] using hCε)) hMpos
  rw [countLaw_apply]
  exact (ENNReal.ofReal_le_ofReal htail).trans_eq (ENNReal.ofReal_toReal htop)

theorem countLawSubsequence : countLawSubsequenceStatement := by
  intro r N data
  let μ := fun j => countLaw (N j) (data.bins j)
  have hT : IsTightMeasureSet {ν : Measure (PrimeCountVector r) |
      ∃ ρ ∈ Set.range μ, (ρ : Measure (PrimeCountVector r)) = ν} := by
    convert countLawsTight data using 1
    ext ν
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨μ j, ⟨j, rfl⟩, rfl⟩
  obtain ⟨ρ, _, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet hT).tendsto_subseq
    (x := μ) (fun j => subset_closure (Set.mem_range_self j))
  exact ⟨φ, ρ, hφ, hlim⟩

end

end ShiftLimits
