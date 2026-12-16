import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.SmallPrimeModel
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PrimeCounts
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.GCD.BigOperators

open Filter
open scoped Topology BigOperators

namespace ShiftLimits.SmallPrimeModel

noncomputable section

private theorem mem_primes {R : ℝ} (hR : 0 ≤ R) {p : ℕ} :
    p ∈ LocalUniformity.primesUpTo R ↔ p.Prime ∧ (p : ℝ) ≤ R := by
  simp only [LocalUniformity.primesUpTo, Finset.mem_filter, Finset.mem_Icc,
    Nat.le_floor_iff hR]
  exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨h.1.pos, h.2⟩, h.1⟩⟩

theorem cappedValuation_natCast {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (l : ℕ) :
    cappedValuation p l (n : ℤ) = min (n.factorization p) l := by
  classical
  unfold cappedValuation
  have hset : ((Finset.Icc 1 l).filter fun k ↦ (p : ℤ) ^ k ∣ (n : ℤ)) =
      Finset.Icc 1 (min (n.factorization p) l) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, ← Nat.cast_pow,
      Int.natCast_dvd_natCast, hp.pow_dvd_iff_le_factorization hn, le_min_iff]
    tauto
  rw [hset, Nat.card_Icc]
  omega

theorem cappedValuation_eq_of_dvd_sub {p l : ℕ} {m n : ℤ}
    (h : (p : ℤ) ^ l ∣ m - n) :
    cappedValuation p l m = cappedValuation p l n := by
  classical
  unfold cappedValuation
  congr 1
  apply Finset.filter_congr
  intro k hk
  have h' := dvd_trans (pow_dvd_pow (p : ℤ) (Finset.mem_Icc.mp hk).2) h
  constructor
  · intro hm
    convert dvd_sub hm h' using 1
    ring
  · intro hn
    convert dvd_add h' hn using 1
    ring

theorem cappedValuation_eq_zero_of_not_dvd {p l : ℕ} {n : ℤ} (h : ¬ (p : ℤ) ∣ n) :
    cappedValuation p l n = 0 := by
  classical
  unfold cappedValuation
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨hk, hdvd⟩ := Finset.mem_filter.mp hk
  exact h (dvd_trans (dvd_pow_self _ (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1)) hdvd)

theorem localFactor_norm {r : ℕ} (p l : ℕ) (b : Fin r → ℤ)
    (w : Fin r → Phase) (n : ℤ) : ‖localFactor p l b w n‖ = 1 := by
  simp [localFactor, norm_prod, norm_pow]

theorem localFactor_eq_of_dvd_sub {r : ℕ} (p l : ℕ) (b : Fin r → ℤ)
    (w : Fin r → Phase) {m n : ℤ} (h : (p : ℤ) ^ l ∣ m - n) :
    localFactor p l b w m = localFactor p l b w n := by
  apply Finset.prod_congr rfl
  intro i _
  have h' : (p : ℤ) ^ l ∣ (m + b i) - (n + b i) := by
    convert h using 1
    ring
  rw [cappedValuation_eq_of_dvd_sub h']

theorem localFactor_eq_one_of_not_dvd {r : ℕ} (p l : ℕ) (b : Fin r → ℤ)
    (w : Fin r → Phase) (n : ℤ) (h : ∀ i, ¬ (p : ℤ) ∣ n + b i) :
    localFactor p l b w n = 1 := by
  simp [localFactor, cappedValuation_eq_zero_of_not_dvd (h _)]

private theorem phase_eq_prod_retained (R : ℝ) (hR : 0 ≤ R) (w : Phase)
    (hw : ∀ p, Nat.Prime p → R < (p : ℝ) → w p = 1) (n : ℕ) :
    (w n : ℂ) = ∏ p ∈ LocalUniformity.primesUpTo R, (w p : ℂ) ^ n.factorization p := by
  classical
  have heq : Phase.ofPrimeValues (fun p ↦ w p) = w :=
    Phase.ext_on_primes fun p hp ↦ Phase.ofPrimeValues_apply_prime _ p hp
  conv_lhs => rw [← heq]
  change Circle.coeHom (n.factorization.prod fun p k ↦ w p ^ k) = _
  rw [n.factorization.prod_of_support_subset Finset.subset_union_left
    (fun p k ↦ w p ^ k) (by simp), map_prod]
  simp only [map_pow]
  symm
  apply Finset.prod_subset Finset.subset_union_right
  intro p hp hp'
  have hps : p ∈ n.factorization.support := (Finset.mem_union.mp hp).resolve_right hp'
  have hprime := Nat.prime_of_mem_primeFactors (Nat.support_factorization n ▸ hps)
  have hlarge : R < (p : ℝ) :=
    lt_of_not_ge (fun h ↦ hp' ((mem_primes hR).2 ⟨hprime, h⟩))
  simp [hw p hprime hlarge]

/-- The pointwise truncation changes only values at which a discarded prime
power divides one of the shifted inputs. -/
theorem norm_sub_truncated_le {r : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (b : Fin r → ℤ) (w : Fin r → Phase)
    (hw : ∀ i p, Nat.Prime p → R < (p : ℝ) → w i p = 1)
    (n : ℕ) (hn : ∀ i, 0 < (n : ℤ) + b i) :
    ‖(∏ i, (w i).zeroExtend ((n : ℤ) + b i)) -
        ∏ p ∈ LocalUniformity.primesUpTo R, localFactor p (exponent R p) b w (n : ℤ)‖ ≤
      2 * (∑ p ∈ LocalUniformity.primesUpTo R, ∑ i : Fin r,
        if (p : ℤ) ^ (exponent R p + 1) ∣ (n : ℤ) + b i then (1 : ℝ) else 0) := by
  classical
  let P := LocalUniformity.primesUpTo R
  change ‖(∏ i, (w i).zeroExtend ((n : ℤ) + b i)) -
      ∏ p ∈ P, localFactor p (exponent R p) b w (n : ℤ)‖ ≤ _
  simp_rw [Phase.zeroExtend_of_pos _ (hn _)]
  let bad (q : ℕ) (j : Fin r) : ℝ :=
    if (q : ℤ) ^ (exponent R q + 1) ∣ (n : ℤ) + b j then 1 else 0
  have hnonneg (q : ℕ) (j : Fin r) : 0 ≤ bad q j := by
    dsimp [bad]
    split <;> norm_num
  by_cases hbad : ∃ p ∈ P, ∃ i : Fin r,
    (p : ℤ) ^ (exponent R p + 1) ∣ (n : ℤ) + b i
  · obtain ⟨p, hp, i, hi⟩ := hbad
    have hsum : (1 : ℝ) ≤ ∑ q ∈ P, ∑ j : Fin r, bad q j := by
      calc
        1 = bad p i := by simp [bad, hi]
        _ ≤ ∑ j : Fin r, bad p j :=
          Finset.single_le_sum (f := bad p) (fun j _ ↦ hnonneg p j) (Finset.mem_univ i)
        _ ≤ _ := Finset.single_le_sum (f := fun q ↦ ∑ j : Fin r, bad q j)
          (fun q _ ↦ Finset.sum_nonneg (fun j _ ↦ hnonneg q j)) hp
    refine (norm_sub_le _ _).trans ?_
    simp only [norm_prod, Circle.norm_coe, localFactor_norm, Finset.prod_const_one]
    linarith
  · have heq : (∏ i, (w i ((n : ℤ) + b i).toNat : ℂ)) =
        ∏ p ∈ P, localFactor p (exponent R p) b w (n : ℤ) := by
      have hsite (i : Fin r) : (w i ((n : ℤ) + b i).toNat : ℂ) =
          ∏ p ∈ P, (w i p : ℂ) ^ (((n : ℤ) + b i).toNat.factorization p) :=
        phase_eq_prod_retained R hR _ (hw i) _
      simp only [hsite, localFactor]
      rw [Finset.prod_comm]
      apply Finset.prod_congr rfl
      intro p hp
      apply Finset.prod_congr rfl
      intro i _
      have hncast : (↑((n : ℤ) + b i).toNat : ℤ) = (n : ℤ) + b i :=
        Int.toNat_of_nonneg (hn i).le
      have hnpos : ((n : ℤ) + b i).toNat ≠ 0 := by
        have hh := hn i
        omega
      have hprime := ((mem_primes hR).mp hp).1
      have hfactor : (((n : ℤ) + b i).toNat).factorization p ≤ exponent R p := by
        by_contra! h
        have hdvd := (hprime.pow_dvd_iff_le_factorization hnpos).mpr h
        apply hbad
        refine ⟨p, hp, i, ?_⟩
        rw [← hncast, ← Nat.cast_pow, Int.natCast_dvd_natCast]
        exact hdvd
      rw [← hncast, cappedValuation_natCast hprime hnpos, min_eq_left hfactor, Int.toNat_natCast]
    rw [heq, sub_self, norm_zero]
    positivity


private def elementary {α K : Type*} [CommSemiring K]
    (s : Finset α) (a : α → K) (d : ℕ) : K :=
  ∑ t ∈ s.powersetCard d, ∏ i ∈ t, a i

private theorem elementary_zero {α K : Type*} [CommSemiring K]
    (s : Finset α) (a : α → K) : elementary s a 0 = 1 := by
  simp [elementary, Finset.powersetCard_zero]

private theorem elementary_insert {α K : Type*} [DecidableEq α] [CommSemiring K]
    {i : α} {s : Finset α} (hi : i ∉ s) (a : α → K) (d : ℕ) :
    elementary (insert i s) a (d + 1) =
      elementary s a (d + 1) + a i * elementary s a d := by
  classical
  unfold elementary
  rw [Finset.powersetCard_succ_insert hi, Finset.sum_union, Finset.sum_image,
    Finset.mul_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro t ht
    exact Finset.prod_insert (fun hit ↦ hi ((Finset.mem_powersetCard.mp ht).1 hit))
  · intro t ht u hu h
    have hit : i ∉ t := fun h ↦ hi ((Finset.mem_powersetCard.mp ht).1 h)
    have hiu : i ∉ u := fun h ↦ hi ((Finset.mem_powersetCard.mp hu).1 h)
    simpa [hit, hiu] using congrArg (fun t : Finset α ↦ t.erase i) h
  · apply Finset.disjoint_left.mpr
    intro t ht ht'
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht'
    exact hi ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self _ _))

private theorem partial_insert {α K : Type*} [DecidableEq α] [CommSemiring K]
    {i : α} {s : Finset α} (hi : i ∉ s) (a : α → K) (d : ℕ) :
    (∑ k ∈ Finset.range (d + 1), elementary (insert i s) a k) =
      (∑ k ∈ Finset.range (d + 1), elementary s a k) +
        a i * (∑ k ∈ Finset.range d, elementary s a k) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (f := elementary s a)]
  simp only [elementary_zero, elementary_insert hi, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ac_rfl

/-- In the expansion of a product of unit-bounded factors around 1, the
remainder after degrees below d is controlled by degree d in absolute
differences. This uses the unexpanded factors in each remainder term. -/
private theorem stopped_expansion {α : Type*} (s : Finset α) (A : α → ℂ)
    (hA : ∀ i ∈ s, ‖A i‖ ≤ 1) (d : ℕ) :
    ‖(∏ i ∈ s, A i) -
        ∑ k ∈ Finset.range d, elementary s (fun i ↦ A i - 1) k‖ ≤
      elementary s (fun i ↦ ‖A i - 1‖) d := by
  classical
  induction s using Finset.induction_on generalizing d with
  | empty =>
    cases d with
    | zero => simp [elementary]
    | succ d =>
      rw [Finset.sum_range_succ']
      have he (k : ℕ) : Finset.powersetCard (k + 1) (∅ : Finset α) = ∅ :=
        Finset.powersetCard_eq_empty.mpr (by simp)
      simp [elementary, he, Finset.powersetCard_zero]
  | @insert i s hi ih =>
    let a := fun j ↦ A j - 1
    have hs j (hj : j ∈ s) := hA j (Finset.mem_insert_of_mem hj)
    cases d with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, elementary_zero]
      exact (norm_prod _ _).le.trans (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) hA)
    | succ d =>
      rw [Finset.prod_insert hi, partial_insert hi, elementary_insert hi]
      change ‖A i * (∏ j ∈ s, A j) -
          ((∑ k ∈ Finset.range (d + 1), elementary s a k) +
            a i * (∑ k ∈ Finset.range d, elementary s a k))‖ ≤ _
      have heq : A i * (∏ j ∈ s, A j) -
          ((∑ k ∈ Finset.range (d + 1), elementary s a k) +
            a i * (∑ k ∈ Finset.range d, elementary s a k)) =
          ((∏ j ∈ s, A j) - (∑ k ∈ Finset.range (d + 1), elementary s a k)) +
            a i * ((∏ j ∈ s, A j) - (∑ k ∈ Finset.range d, elementary s a k)) := by
        dsimp [a]
        ring
      rw [heq]
      refine (norm_add_le _ _).trans (add_le_add (ih hs (d + 1)) ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ih hs d) (norm_nonneg _)


/-- For a real dyadic interval, the count in any residue differs from X/q
by at most two. The estimate is uniform in the residue and the modulus. -/
private theorem residue_count_error (X : ℝ) (hX : 0 < X) (q a : ℕ) (hq : 0 < q) :
    |((((Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter fun n ↦ n ≡ a [MOD q]).card : ℕ) : ℝ) -
      X / (q : ℝ)| ≤ 2 := by
  let L := ⌊X⌋₊
  let U := ⌊2 * X⌋₊
  let v : ℚ := ((U : ℚ) - a) / q
  let u : ℚ := ((L : ℚ) - a) / q
  have hLU : L ≤ U := Nat.floor_mono (by linarith)
  have huv : u ≤ v := by
    dsimp [u, v]
    gcongr
  have hc : ((((Finset.Ioc L U).filter fun n ↦ n ≡ a [MOD q]).card : ℕ) : ℝ) =
      (⌊v⌋ : ℝ) - (⌊u⌋ : ℝ) := by
    have hcard := Nat.Ioc_filter_modEq_card L U hq a
    change ((Finset.filter (fun n ↦ n ≡ a [MOD q]) (Finset.Ioc L U)).card : ℤ) =
      max (⌊v⌋ - ⌊u⌋) 0 at hcard
    rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono huv))] at hcard
    exact_mod_cast hcard
  change |((((Finset.Ioc L U).filter fun n ↦ n ≡ a [MOD q]).card : ℕ) : ℝ) -
      X / (q : ℝ)| ≤ _
  rw [hc]
  have hu₁ : (⌊u⌋ : ℝ) ≤ (u : ℝ) := by exact_mod_cast Int.floor_le u
  have hu₂ : (u : ℝ) < (⌊u⌋ : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one u
  have hv₁ : (⌊v⌋ : ℝ) ≤ (v : ℝ) := by exact_mod_cast Int.floor_le v
  have hv₂ : (v : ℝ) < (⌊v⌋ : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one v
  have hL₁ : (L : ℝ) ≤ X := Nat.floor_le hX.le
  have hL₂ : X < (L : ℝ) + 1 := Nat.lt_floor_add_one X
  have hU₁ : (U : ℝ) ≤ 2 * X := Nat.floor_le (by positivity)
  have hU₂ : 2 * X < (U : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hdiff : (v : ℝ) - (u : ℝ) = ((U : ℝ) - L) / q := by
    push_cast [u, v]
    rw [← sub_div]
    ring
  have hd₁ : (-1 : ℝ) ≤ ((U : ℝ) - L - X) / q := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < q)]
    linarith
  have hd₂ : ((U : ℝ) - L - X) / q ≤ (1 : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < q)]
    linarith
  rw [sub_div] at hd₁ hd₂
  rw [abs_le]
  constructor <;> linarith

private def residueMean (q : ℕ) (f : ℕ → ℂ) : ℂ :=
  (∑ a ∈ Finset.range q, f a) / (q : ℂ)

/-- Endpoint discrepancy for any bounded periodic term. -/
private theorem intervalMean_sub_residueMean_le (X : ℝ) (hX : 0 < X)
    (q : ℕ) (hq : 0 < q) (f : ℕ → ℂ)
    (hper : ∀ {m n}, m ≡ n [MOD q] → f m = f n)
    (B : ℝ) (hf : ∀ n, ‖f n‖ ≤ B) :
    ‖intervalMean X f - residueMean q f‖ ≤ 2 * q * B / X := by
  classical
  let s := Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊
  let c (a : ℕ) := (s.filter fun n ↦ n ≡ a [MOD q]).card
  have hsum : (∑ n ∈ s, f n) = ∑ a ∈ Finset.range q, (c a : ℂ) * f a := by
    calc
      _ = ∑ n ∈ s, ∑ a ∈ Finset.range q, if n ≡ a [MOD q] then f a else 0 := by
        apply Finset.sum_congr rfl
        intro n _
        rw [Finset.sum_eq_single (n % q)]
        · rw [ite_eq_left (Nat.mod_modEq n q).symm, hper (Nat.mod_modEq n q).symm]
        · intro a ha hne
          rw [ite_eq_right]
          intro he
          exact hne ((Nat.mod_eq_of_lt (Finset.mem_range.mp ha)).symm.trans he.symm)
        · intro h
          exact (h (Finset.mem_range.mpr (Nat.mod_lt n hq))).elim
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        simp [c, ← Finset.sum_filter]
  have hx' : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have heq : intervalMean X f - residueMean q f =
      (∑ a ∈ Finset.range q, ((c a : ℂ) - (X : ℂ) / q) * f a) / (X : ℂ) := by
    unfold intervalMean residueMean
    change (∑ n ∈ s, f n) / (X : ℂ) - _ = _
    rw [hsum]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp
  rw [heq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hX]
  apply div_le_div_of_nonneg_right _ hX.le
  calc
    _ ≤ ∑ a ∈ Finset.range q, ‖((c a : ℂ) - (X : ℂ) / q) * f a‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _a ∈ Finset.range q, 2 * B := by
      apply Finset.sum_le_sum
      intro a _
      rw [norm_mul]
      have hc : ‖((c a : ℂ) - (X : ℂ) / q)‖ ≤ 2 := by
        exact_mod_cast residue_count_error X hX q a hq
      exact mul_le_mul hc (hf a) (norm_nonneg _) (by norm_num)
    _ = _ := by simp; ring

private theorem residueMean_eq_zmod (q : ℕ) [NeZero q] (f : ℕ → ℂ) :
    residueMean q f = (∑ x : ZMod q, f x.val) / (q : ℂ) := by
  unfold residueMean
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (ZMod.finEquiv q).toEquiv
  intro x
  obtain _ | q := q
  · exact (NeZero.ne 0 rfl).elim
  · rfl

private theorem modEq_val_zmod (q : ℕ) [NeZero q] (n : ℕ) :
    (n : ZMod q).val ≡ n [MOD q] := by
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]

/-- CRT interchanges the period mean of a product and the product of
the two period means. -/
private theorem residueMean_mul_of_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : m.Coprime n) (f g : ℕ → ℂ)
    (hf : ∀ {a b}, a ≡ b [MOD m] → f a = f b)
    (hg : ∀ {a b}, a ≡ b [MOD n] → g a = g b) :
    residueMean (m * n) (fun a ↦ f a * g a) = residueMean m f * residueMean n g := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (m * n) := ⟨Nat.mul_ne_zero hm.ne' hn.ne'⟩
  simp only [residueMean_eq_zmod, Nat.cast_mul]
  rw [div_mul_div_comm]
  congr 1
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  apply Fintype.sum_equiv (ZMod.chineseRemainder h).toEquiv
  intro x
  have hc : (ZMod.chineseRemainder h) (x.val : ZMod (m * n)) =
      ((x.val : ZMod m), (x.val : ZMod n)) := by
    rw [map_natCast]
    rfl
  rw [ZMod.natCast_zmod_val] at hc
  change f x.val * g x.val =
    f ((ZMod.chineseRemainder h x).1.val) * g ((ZMod.chineseRemainder h x).2.val)
  rw [hc, hf (modEq_val_zmod m x.val).symm, hg (modEq_val_zmod n x.val).symm]

private theorem residueMean_prod_of_coprime {α : Type*} (s : Finset α)
    (q : α → ℕ) (f : α → ℕ → ℂ) (hq : ∀ i ∈ s, 0 < q i)
    (hcop : (↑s : Set α).Pairwise (fun i j ↦ (q i).Coprime (q j)))
    (hf : ∀ i ∈ s, ∀ {a b}, a ≡ b [MOD q i] → f i a = f i b) :
    residueMean (∏ i ∈ s, q i) (fun a ↦ ∏ i ∈ s, f i a) =
      ∏ i ∈ s, residueMean (q i) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residueMean, Finset.range_one]
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    have hs : s ⊆ insert i s := Finset.subset_insert i s
    have hqi := hq i (Finset.mem_insert_self _ _)
    have hqs j (hj : j ∈ s) := hq j (hs hj)
    rw [residueMean_mul_of_coprime hqi (Finset.prod_pos hqs)
      (Nat.Coprime.prod_right (fun j hj ↦ hcop (Finset.mem_insert_self _ _)
        (hs hj) (fun e ↦ hi (e ▸ hj)))) _ _ (hf i (Finset.mem_insert_self _ _)) ?_]
    · rw [ih hqs (hcop.mono (fun _ hj ↦ hs hj)) (fun j hj ↦ hf j (hs hj))]
    · intro a b hab
      apply Finset.prod_congr rfl
      intro j hj
      exact hf j (hs hj) (hab.of_dvd (Finset.dvd_prod_of_mem q hj))

private theorem dvd_shift_iff_modEq (q : ℕ) (hq : 0 < q) (b : ℤ) (n : ℕ) :
    (q : ℤ) ∣ (n : ℤ) + b ↔ n ≡ ((-b) % (q : ℤ)).toNat [MOD q] := by
  rw [← Int.natCast_modEq_iff, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hq.ne'))]
  have h₁ : (-b) % (q : ℤ) ≡ -b [ZMOD (q : ℤ)] :=
    Int.mod_modEq _ _
  rw [show ((n : ℤ) ≡ (-b) % (q : ℤ) [ZMOD (q : ℤ)]) ↔
      ((-b) ≡ (n : ℤ) [ZMOD (q : ℤ)]) from
    ⟨fun h ↦ (h.trans h₁).symm, fun h ↦ h.symm.trans h₁.symm⟩, Int.modEq_iff_dvd]
  rw [sub_neg_eq_add]

private theorem sum_shift_indicator_le (X : ℝ) (hX : 0 < X) (q : ℕ)
    (hq : 0 < q) (b : ℤ) :
    (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊,
      if (q : ℤ) ∣ (n : ℤ) + b then (1 : ℝ) else 0) ≤ X / q + 2 := by
  simp_rw [dvd_shift_iff_modEq q hq b, ← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have h := (abs_le.mp (residue_count_error X hX q ((-b) % (q : ℤ)).toNat hq)).2
  linarith

private theorem sum_range_shift_indicator (q m : ℕ) (hq : 0 < q) (hm : q ∣ m)
    (b : ℤ) :
    (∑ n ∈ Finset.range m, if (q : ℤ) ∣ (n : ℤ) + b then (1 : ℝ) else 0) =
      (m / q : ℕ) := by
  simp_rw [dvd_shift_iff_modEq q hq b, ← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.count_eq_card_filter_range,
    Nat.count_modEq_card _ hq, Nat.mod_eq_zero_of_dvd hm]
  simp

private theorem norm_localFactor_sub_one_le {r : ℕ} (p l : ℕ) (b : Fin r → ℤ)
    (w : Fin r → Phase) (n : ℤ) :
    ‖localFactor p l b w n - 1‖ ≤
      2 * ∑ i : Fin r, if (p : ℤ) ∣ n + b i then (1 : ℝ) else 0 := by
  classical
  let hit (i : Fin r) : ℝ := if (p : ℤ) ∣ n + b i then 1 else 0
  by_cases h : ∃ i : Fin r, (p : ℤ) ∣ n + b i
  · obtain ⟨i, hi⟩ := h
    have hs : (1 : ℝ) ≤ ∑ j, hit j :=
      (show (1 : ℝ) = hit i by simp [hit, hi]).le.trans
        (Finset.single_le_sum (f := hit) (fun j _ ↦ by dsimp [hit]; positivity)
          (Finset.mem_univ i))
    refine (norm_sub_le _ _).trans ?_
    rw [localFactor_norm, norm_one]
    change (1 : ℝ) + 1 ≤ 2 * ∑ j, hit j
    linarith
  · have h' i : ¬ (p : ℤ) ∣ n + b i := fun hi ↦ h ⟨i, hi⟩
    rw [localFactor_eq_one_of_not_dvd _ _ _ _ _ h', sub_self, norm_zero]
    positivity

private theorem mean_norm_difference_le {r : ℕ} (p l : ℕ) (hp : 0 < p)
    (hl : 0 < l) (b : Fin r → ℤ) (w : Fin r → Phase) :
    (∑ a ∈ Finset.range (p ^ l), ‖localFactor p l b w (a : ℤ) - 1‖) /
        (p ^ l : ℝ) ≤ 2 * r / p := by
  classical
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  apply (div_le_iff₀ (pow_pos hp' _)).mpr
  calc
    _ ≤ ∑ a ∈ Finset.range (p ^ l),
        2 * ∑ i : Fin r, if (p : ℤ) ∣ (a : ℤ) + b i then (1 : ℝ) else 0 :=
      Finset.sum_le_sum (fun a _ ↦ norm_localFactor_sub_one_le p l b w a)
    _ = (2 : ℝ) * r * (p ^ l / p : ℕ) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [sum_range_shift_indicator p _ hp (dvd_pow_self p hl.ne')]
      simp [mul_assoc]
    _ = _ := by
      have hd : (p ^ l / p : ℝ) = ((p ^ l / p : ℕ) : ℝ) := by
        simp only [Nat.cast_div (dvd_pow_self p hl.ne') hp'.ne', Nat.cast_pow]
      rw [← hd]
      ring

private theorem elementary_le_pow_div_factorial {α : Type*} (s : Finset α)
    (a : α → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) (d : ℕ) :
    elementary s a d ≤ (∑ i ∈ s, a i) ^ d / (d.factorial : ℝ) := by
  classical
  have hbin (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
      x ^ (k + 1) + ((k : ℝ) + 1) * y * x ^ k ≤ (x + y) ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ (x + y) (k + 1)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (add_nonneg hx hy))
      push_cast
      rw [pow_succ x (k + 1), pow_succ x k]
      nlinarith [show 0 ≤ ((k : ℝ) + 1) * y ^ 2 * x ^ k by positivity]
  induction s using Finset.induction_on generalizing d with
  | empty =>
    cases d with
    | zero => simp [elementary_zero]
    | succ d =>
      rw [elementary, Finset.powersetCard_eq_empty.mpr (by simp)]
      positivity
  | @insert i s hi ih =>
    have hs j (hj : j ∈ s) := ha j (Finset.mem_insert_of_mem hj)
    have hai := ha i (Finset.mem_insert_self i s)
    cases d with
    | zero => simp [elementary_zero]
    | succ d =>
      rw [elementary_insert hi, Finset.sum_insert hi]
      apply (le_div_iff₀ (by positivity)).mpr
      calc
        _ ≤ (((∑ j ∈ s, a j) ^ (d + 1)) / ((d + 1).factorial : ℝ) +
            a i * ((∑ j ∈ s, a j) ^ d / (d.factorial : ℝ))) *
            ((d + 1).factorial : ℝ) :=
          mul_le_mul_of_nonneg_right
            (add_le_add (ih hs (d + 1)) (mul_le_mul_of_nonneg_left (ih hs d) hai))
            (by positivity)
        _ = (∑ j ∈ s, a j) ^ (d + 1) +
            ((d : ℝ) + 1) * a i * (∑ j ∈ s, a j) ^ d := by
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
          have h₁ : (d.factorial : ℝ) ≠ 0 := by positivity
          have h₂ : (d : ℝ) + 1 ≠ 0 := by positivity
          field_simp
        _ ≤ _ := by
          rw [add_comm (a i)]
          exact hbin _ _ (Finset.sum_nonneg hs) hai d

private theorem intervalMean_sub (X : ℝ) (f g : ℕ → ℂ) :
    intervalMean X f - intervalMean X g = intervalMean X (fun n ↦ f n - g n) := by
  simp [intervalMean, sub_div, Finset.sum_sub_distrib]

private theorem intervalMean_sum {α : Type*} (X : ℝ) (s : Finset α) (f : α → ℕ → ℂ) :
    intervalMean X (fun n ↦ ∑ i ∈ s, f i n) = ∑ i ∈ s, intervalMean X (f i) := by
  simp only [intervalMean, Finset.sum_div]
  rw [Finset.sum_comm]

private theorem intervalMean_re (X : ℝ) (f : ℕ → ℝ) :
    (intervalMean X (fun n ↦ (f n : ℂ))).re =
      (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, f n) / X := by
  unfold intervalMean
  rw [← Complex.ofReal_sum, ← Complex.ofReal_div, Complex.ofReal_re]

private theorem norm_intervalMean_le (X : ℝ) (hX : 0 < X)
    (f : ℕ → ℂ) (g : ℕ → ℝ)
    (h : ∀ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, ‖f n‖ ≤ g n) :
    ‖intervalMean X f‖ ≤ (intervalMean X (fun n ↦ (g n : ℂ))).re := by
  rw [intervalMean_re, intervalMean, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hX]
  exact div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum h)) hX.le

private theorem norm_residueMean_le_one (q : ℕ) (hq : 0 < q) (f : ℕ → ℂ)
    (h : ∀ n, ‖f n‖ ≤ 1) : ‖residueMean q f‖ ≤ 1 := by
  rw [residueMean, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Finset.range q, (1 : ℝ) := Finset.sum_le_sum (fun n _ ↦ h n)
    _ = _ := by simp

/-- Sampling a product of bounded factors with pairwise coprime periods.
Only terms with at most D factors require an endpoint estimate. -/
private theorem comparison_of_periodic_factors (X R : ℝ) (hX : 0 < X) (hR : 1 ≤ R)
    (P : Finset ℕ) (hP : (P.card : ℝ) ≤ R) (q : ℕ → ℕ)
    (hq : ∀ p ∈ P, 0 < q p) (hqr : ∀ p ∈ P, (q p : ℝ) ≤ R)
    (hcop : (↑P : Set ℕ).Pairwise (fun p t ↦ (q p).Coprime (q t)))
    (A : ℕ → ℕ → ℂ) (hA : ∀ p ∈ P, ∀ n, ‖A p n‖ ≤ 1)
    (hper : ∀ p ∈ P, ∀ {m n}, m ≡ n [MOD q p] → A p m = A p n)
    (B : ℕ → ℝ)
    (hB : ∀ p ∈ P, (∑ a ∈ Finset.range (q p), ‖A p a - 1‖) / q p ≤ B p)
    (D : ℕ) :
    ‖intervalMean X (fun n ↦ ∏ p ∈ P, A p n) -
      ∏ p ∈ P, residueMean (q p) (A p)‖ ≤
      2 * (((D : ℝ) + 1) * 2 ^ D * R ^ (2 * D) / X) +
        2 * (∑ p ∈ P, B p) ^ D / (D.factorial : ℝ) := by
  classical
  let a p n := A p n - 1
  let μ p := residueMean (q p) (A p)
  let β p := (∑ n ∈ Finset.range (q p), ‖a p n‖) / (q p : ℝ)
  let Q (S : Finset ℕ) := ∏ p ∈ S, q p
  let I := Finset.range D
  let M (S : Finset ℕ) := intervalMean X (fun n ↦ ∏ p ∈ S, a p n)
  let N (S : Finset ℕ) := ∏ p ∈ S, (μ p - 1)
  let U (S : Finset ℕ) :=
    intervalMean X (fun n ↦ ∏ p ∈ S, (‖a p n‖ : ℂ))
  let V (S : Finset ℕ) := ∏ p ∈ S, (β p : ℂ)
  let E := 2 * 2 ^ D * R ^ D / X
  have ha p (hp : p ∈ P) n : ‖a p n‖ ≤ 2 := by
    have h := (norm_sub_le (A p n) 1).trans (add_le_add_left (hA p hp n) ‖(1 : ℂ)‖)
    norm_num [a] at h ⊢
    exact h
  have hβ p : 0 ≤ β p := by dsimp [β]; positivity
  have hμ p (hp : p ∈ P) : ‖μ p‖ ≤ 1 :=
    norm_residueMean_le_one _ (hq _ hp) _ (hA _ hp)
  have hshift p (hp : p ∈ P) : residueMean (q p) (a p) = μ p - 1 := by
    simp [a, μ, residueMean, Finset.sum_sub_distrib, sub_div,
      div_self (show (q p : ℂ) ≠ 0 by exact_mod_cast (hq p hp).ne')]
  have hβcast p : residueMean (q p) (fun n ↦ (‖a p n‖ : ℂ)) = (β p : ℂ) := by
    dsimp [β, residueMean]
    push_cast
    rfl
  have hμsub p (hp : p ∈ P) : ‖μ p - 1‖ ≤ β p := by
    rw [← hshift p hp, residueMean, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
  have hterm (f : ℕ → ℕ → ℂ) (hb : ∀ p ∈ P, ∀ n, ‖f p n‖ ≤ 2)
      (hf : ∀ p ∈ P, ∀ {m n}, m ≡ n [MOD q p] → f p m = f p n)
      (S : Finset ℕ) (hS : S ⊆ P) (hd : S.card ≤ D) :
      ‖intervalMean X (fun n ↦ ∏ p ∈ S, f p n) -
        ∏ p ∈ S, residueMean (q p) (f p)‖ ≤ E := by
    have hqS p (hp : p ∈ S) := hq p (hS hp)
    have hcopS := hcop.mono (show (↑S : Set ℕ) ⊆ ↑P from fun _ h ↦ hS h)
    rw [← residueMean_prod_of_coprime S q f hqS hcopS (fun p hp ↦ hf p (hS hp))]
    have hprod (n : ℕ) : ‖∏ p ∈ S, f p n‖ ≤ (2 : ℝ) ^ D := by
      rw [norm_prod]
      calc
        _ ≤ ∏ _ ∈ S, (2 : ℝ) := Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun p hp ↦ hb p (hS hp) n)
        _ ≤ _ := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
    have hend := intervalMean_sub_residueMean_le X hX (Q S) (Finset.prod_pos hqS)
      (fun n ↦ ∏ p ∈ S, f p n)
      (fun {m n} h ↦ Finset.prod_congr rfl (fun p hp ↦ hf p (hS hp)
        (h.of_dvd (Finset.dvd_prod_of_mem q hp)))) (2 ^ D) hprod
    have hQ : (Q S : ℝ) ≤ R ^ D := by
      simp only [Q, Nat.cast_prod]
      calc
        _ ≤ ∏ _ ∈ S, R := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) (fun p hp ↦ hqr p (hS hp))
        _ ≤ _ := by simpa using pow_le_pow_right₀ hR hd
    refine hend.trans ?_
    dsimp [E]
    rw [show 2 * (2 : ℝ) ^ D * R ^ D = 2 * R ^ D * 2 ^ D by ring]
    gcongr
  have hMN (S : Finset ℕ) (hS : S ⊆ P) (hd : S.card ≤ D) : ‖M S - N S‖ ≤ E := by
    have hprod : (∏ p ∈ S, residueMean (q p) (a p)) = N S :=
      Finset.prod_congr rfl (fun p hp ↦ hshift p (hS hp))
    have ht := hterm a ha (fun p hp {_ _} h ↦ congrArg (· - 1) (hper p hp h)) S hS hd
    rwa [hprod] at ht
  have hUV (S : Finset ℕ) (hS : S ⊆ P) (hd : S.card ≤ D) : ‖U S - V S‖ ≤ E := by
    simpa [U, V, hβcast] using hterm (fun p n ↦ (‖a p n‖ : ℂ))
      (fun p hp n ↦ by simpa using ha p hp n)
      (fun p hp {_ _} h ↦ congrArg (fun z : ℂ ↦ (‖z - 1‖ : ℂ)) (hper p hp h)) S hS hd
  have hcard (d : ℕ) (hd : d ≤ D) : ((P.powersetCard d).card : ℝ) ≤ R ^ D := by
    rw [Finset.card_powersetCard]
    exact (by exact_mod_cast Nat.choose_le_pow P.card d : (P.card.choose d : ℝ) ≤ (P.card : ℝ) ^ d)
      |>.trans ((pow_le_pow_left₀ (by positivity) hP _).trans (pow_le_pow_right₀ hR hd))
  have hsum (d : ℕ) (hd : d ≤ D) (F : Finset ℕ → ℂ)
      (hF : ∀ S ∈ P.powersetCard d, ‖F S‖ ≤ E) :
      ‖∑ S ∈ P.powersetCard d, F S‖ ≤ R ^ D * E := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hF).trans ?_)
    simp only [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcard d hd) (by dsimp [E]; positivity)
  let partialA n := ∑ d ∈ I, elementary P (fun p ↦ a p n) d
  let partialμ := ∑ d ∈ I, elementary P (fun p ↦ μ p - 1) d
  let remainder := elementary P β D
  have hpartial :
      ‖intervalMean X partialA - partialμ‖ ≤ (D : ℝ) * (R ^ D * E) := by
    simp only [partialA, partialμ, elementary, intervalMean_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ R ^ D * E) ?_).trans ?_)
    · intro d hd
      exact hsum d (Finset.mem_range.mp hd).le (fun S ↦ M S - N S) (by
        intro S hS
        obtain ⟨hS, hc⟩ := Finset.mem_powersetCard.mp hS
        exact hMN S hS (hc.trans_le (Finset.mem_range.mp hd).le))
    · simp [I, nsmul_eq_mul]
  have hremA :
      ‖intervalMean X (fun n ↦ ∏ p ∈ P, A p n) - intervalMean X partialA‖ ≤
        remainder + R ^ D * E := by
    rw [intervalMean_sub]
    refine (norm_intervalMean_le X hX _ (fun n ↦ elementary P (fun p ↦ ‖a p n‖) D)
      (fun n _ ↦ stopped_expansion P (fun p ↦ A p n) (fun p hp ↦ hA p hp n) D)).trans ?_
    have hsum' : ‖(∑ S ∈ P.powersetCard D, U S) -
        ∑ S ∈ P.powersetCard D, V S‖ ≤ R ^ D * E := by
      rw [← Finset.sum_sub_distrib]
      exact hsum D le_rfl (fun S ↦ U S - V S) (by
        intro S hS
        obtain ⟨hS, hc⟩ := Finset.mem_powersetCard.mp hS
        exact hUV S hS hc.le)
    have hre := (Complex.re_le_norm _).trans hsum'
    rw [Complex.sub_re] at hre
    have hcast : (∑ S ∈ P.powersetCard D, V S).re = remainder := by
      simp [V, remainder, elementary, ← Complex.ofReal_prod, ← Complex.ofReal_sum]
    rw [hcast] at hre
    rw [show (fun n ↦ ((elementary P (fun p ↦ ‖a p n‖) D : ℝ) : ℂ)) =
      (fun n ↦ ∑ S ∈ P.powersetCard D, ∏ p ∈ S, (‖a p n‖ : ℂ)) by
        funext n
        simp [elementary]]
    rw [intervalMean_sum]
    change (∑ S ∈ P.powersetCard D, U S).re ≤ _
    linarith
  have hremμ : ‖partialμ - ∏ p ∈ P, μ p‖ ≤ remainder := by
    rw [norm_sub_rev]
    refine (stopped_expansion P μ hμ D).trans ?_
    exact Finset.sum_le_sum fun S hS ↦
      Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun p hp ↦ hμsub p ((Finset.mem_powersetCard.mp hS).1 hp))
  have hrem : remainder ≤ (∑ p ∈ P, B p) ^ D / (D.factorial : ℝ) := by
    refine (elementary_le_pow_div_factorial P β (fun p _ ↦ hβ p) D).trans ?_
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun p _ ↦ hβ p)) (Finset.sum_le_sum hB) _)
      (by positivity)
  change ‖intervalMean X (fun n ↦ ∏ p ∈ P, A p n) - ∏ p ∈ P, μ p‖ ≤ _
  calc
    _ ≤ ‖intervalMean X (fun n ↦ ∏ p ∈ P, A p n) - intervalMean X partialA‖ +
        ‖intervalMean X partialA - partialμ‖ + ‖partialμ - ∏ p ∈ P, μ p‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ (intervalMean X partialA) _).trans (by
        simpa only [add_assoc] using add_le_add_right
          (norm_sub_le_norm_sub_add_norm_sub (intervalMean X partialA) partialμ
            (∏ p ∈ P, μ p)) ‖intervalMean X (fun n ↦ ∏ p ∈ P, A p n) - intervalMean X partialA‖)
    _ ≤ (remainder + R ^ D * E) + (D : ℝ) * (R ^ D * E) + remainder :=
      add_le_add (add_le_add hremA hpartial) hremμ
    _ ≤ _ := by
      rw [Nat.mul_comm 2 D, pow_mul]
      dsimp [E]
      have he : R ^ D * (2 * 2 ^ D * R ^ D / X) +
          (D : ℝ) * (R ^ D * (2 * 2 ^ D * R ^ D / X)) =
          2 * (((D : ℝ) + 1) * 2 ^ D * (R ^ D) ^ 2 / X) := by ring
      rw [add_assoc remainder, he]
      rw [mul_div_assoc (2 : ℝ) ((∑ p ∈ P, B p) ^ D) (D.factorial : ℝ)]
      have hrem' := mul_le_mul_of_nonneg_left hrem (show (0 : ℝ) ≤ 2 by norm_num)
      linarith only [hrem']

private theorem prime_power_cutoff {R : ℝ} {p : ℕ} (hp : p.Prime) (hpr : (p : ℝ) ≤ R) :
    0 < exponent R p ∧ (p : ℝ) ^ exponent R p ≤ R ∧ R < (p : ℝ) ^ (exponent R p + 1) := by
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp₀ : (0 : ℝ) < p := by positivity
  have hR : 0 < R := hp₀.trans_le hpr
  have hlog := Real.log_pos hp₁
  have hu : 1 ≤ Real.log R / Real.log (p : ℝ) := by
    rw [le_div_iff₀ hlog, one_mul]
    exact Real.log_le_log hp₀ hpr
  refine ⟨(Nat.le_floor_iff (by linarith)).mpr (by simpa using hu), ?_, ?_⟩
  · apply (Real.log_le_log_iff (by positivity) hR).mp
    rw [Real.log_pow]
    exact (le_div_iff₀ hlog).mp (Nat.floor_le (by linarith : 0 ≤ Real.log R / Real.log (p : ℝ)))
  · apply (Real.log_lt_log_iff hR (by positivity)).mp
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hlog).mp (Nat.lt_floor_add_one _)

private theorem card_primes_le (R : ℝ) (hR : 0 ≤ R) :
    ((LocalUniformity.primesUpTo R).card : ℝ) ≤ R := by
  have hcard : (LocalUniformity.primesUpTo R).card ≤ ⌊R⌋₊ := by
    have h := Finset.card_filter_le (s := Finset.Icc 1 ⌊R⌋₊) (p := Nat.Prime)
    simpa [LocalUniformity.primesUpTo, Nat.card_Icc] using h
  exact (by exact_mod_cast hcard : ((LocalUniformity.primesUpTo R).card : ℝ) ≤
    (⌊R⌋₊ : ℕ)).trans (Nat.floor_le hR)

private theorem truncation_mean_bound {r : ℕ} (X R : ℝ) (hX : 0 < X) (hR : 1 ≤ R)
    (b : Fin r → ℤ) (w : Fin r → Phase)
    (hw : ∀ i p, Nat.Prime p → R < (p : ℝ) → w i p = 1)
    (hb : ∀ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, ∀ i, 0 < (n : ℤ) + b i) :
    ‖intervalMean X (fun n ↦ ∏ i, (w i).zeroExtend ((n : ℤ) + b i)) -
      intervalMean X (fun n ↦ ∏ p ∈ LocalUniformity.primesUpTo R,
        localFactor p (exponent R p) b w n)‖ ≤
      4 * r * (∑ p ∈ LocalUniformity.primesUpTo R,
        (((p : ℝ) ^ (exponent R p + 1))⁻¹ + X⁻¹)) := by
  classical
  let P := LocalUniformity.primesUpTo R
  let g (p : ℕ) (i : Fin r) (n : ℕ) : ℝ :=
    if (p : ℤ) ^ (exponent R p + 1) ∣ (n : ℤ) + b i then 1 else 0
  rw [intervalMean_sub]
  refine (norm_intervalMean_le X hX _ (fun n ↦ 2 * ∑ p ∈ P, ∑ i, g p i n)
    (fun n hn ↦ norm_sub_truncated_le R (zero_le_one.trans hR) b w hw n (hb n hn))).trans ?_
  rw [intervalMean_re, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊)]
  have he (p : ℕ) (hp : p ∈ P) (i : Fin r) :
      (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, g p i n) ≤
        X / ((p : ℝ) ^ (exponent R p + 1)) + 2 := by
    have hprime := ((mem_primes (zero_le_one.trans hR)).mp hp).1
    simpa [g, Nat.cast_pow] using
      sum_shift_indicator_le X hX (p ^ (exponent R p + 1))
        (pow_pos hprime.pos _) (b i)
  apply (div_le_iff₀ hX).mpr
  calc
    _ ≤ 2 * (∑ p ∈ P, ∑ _i : Fin r, (X / ((p : ℝ) ^ (exponent R p + 1)) + 2)) := by
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun p hp ↦ Finset.sum_le_sum (fun i _ ↦ he p hp i))) (show (0 : ℝ) ≤ 2 by norm_num)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change 2 * (∑ p ∈ P, (r : ℝ) * (X / ((p : ℝ) ^ (exponent R p + 1)) + 2)) ≤
        (4 * r * (∑ p ∈ P, (((p : ℝ) ^ (exponent R p + 1))⁻¹ + X⁻¹))) * X
      let c (p : ℕ) := ((p : ℝ) ^ (exponent R p + 1))⁻¹ + X⁻¹
      change _ ≤ (4 * (r : ℝ) * P.sum c) * X
      have heq : (4 * (r : ℝ) * P.sum c) * X = P.sum (fun p ↦ ((4 * r : ℝ) * c p) * X) := by
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [heq, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      have hp' : (0 : ℝ) < p := by
        exact_mod_cast ((mem_primes (zero_le_one.trans hR)).mp hp).1.pos
      have hh : 0 ≤ (r : ℝ) * (X / (p : ℝ) ^ (exponent R p + 1)) := by positivity
      dsimp [c]
      rw [mul_assoc (4 * (r : ℝ)), add_mul, inv_mul_cancel₀ hX.ne']
      rw [div_eq_mul_inv, mul_comm ((p : ℝ) ^ _)⁻¹ X]
      rw [div_eq_mul_inv] at hh
      nlinarith only [hh]

private theorem comparison_bound_at {r : ℕ} (X : ℝ) (hX : 0 < X) (hR : 1 ≤ cutoff X)
    (b : Fin r → ℤ) (w : Fin r → Phase)
    (hw : ∀ i p, Nat.Prime p → cutoff X < (p : ℝ) → w i p = 1)
    (hb : ∀ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, ∀ i, 0 < (n : ℤ) + b i) :
    ‖intervalMean X (fun n ↦ ∏ i, (w i).zeroExtend ((n : ℤ) + b i)) -
      modelMean (cutoff X) b w‖ ≤ 4 * comparisonError r X := by
  let R := cutoff X
  let P := LocalUniformity.primesUpTo R
  let q (p : ℕ) := p ^ exponent R p
  let A (p n : ℕ) := localFactor p (exponent R p) b w (n : ℤ)
  let D := ⌊Real.sqrt (Real.log X / Real.log R)⌋₊
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hprime p (hp : p ∈ P) := ((mem_primes hR₀).mp hp).1
  have hpower p (hp : p ∈ P) := prime_power_cutoff (hprime p hp) ((mem_primes hR₀).mp hp).2
  have hc := comparison_of_periodic_factors X R hX hR P (card_primes_le R hR₀)
    q (fun p hp ↦ pow_pos (hprime p hp).pos _)
    (fun p hp ↦ by simpa [q] using (hpower p hp).2.1)
    (by
      intro p hp t ht hne
      exact Nat.coprime_pow_primes _ _ (hprime _ hp) (hprime _ ht) hne)
    A (fun p _ n ↦ (localFactor_norm p _ b w n).le)
    (fun p _ {_ _} h ↦ localFactor_eq_of_dvd_sub p _ b w
      (by simpa [q, Nat.cast_pow] using (Int.natCast_modEq_iff.mpr h.symm).dvd))
    (fun p ↦ 2 * r / p)
    (fun p hp ↦ by
      simpa [A, q] using mean_norm_difference_le p _ (hprime p hp).pos (hpower p hp).1 b w) D
  have ht := truncation_mean_bound X R hX hR b w hw hb
  refine (norm_sub_le_norm_sub_add_norm_sub _ (intervalMean X (fun n ↦ ∏ p ∈ P, A p n)) _).trans ?_
  change ‖_ - intervalMean X (fun n ↦ ∏ p ∈ P, A p n)‖ +
    ‖intervalMean X (fun n ↦ ∏ p ∈ P, A p n) - ∏ p ∈ P, residueMean (q p) (A p)‖ ≤ _
  refine (add_le_add ht hc).trans ?_
  unfold comparisonError
  change 4 * (r : ℝ) * (∑ p ∈ P, (((p : ℝ) ^ (exponent R p + 1))⁻¹ + X⁻¹)) +
      (2 * (((D : ℝ) + 1) * 2 ^ D * R ^ (2 * D) / X) +
          2 * (∑ p ∈ P, (2 : ℝ) * r / p) ^ D / (D.factorial : ℝ)) ≤
    4 * ((r : ℝ) * (∑ p ∈ P, (((p : ℝ) ^ (exponent R p + 1))⁻¹ + X⁻¹)) +
      (((D : ℝ) + 1) * 2 ^ D * R ^ (2 * D) / X) +
        (2 * (r : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹)) ^ D / (D.factorial : ℝ))
  have hsum : (∑ p ∈ P, (2 : ℝ) * r / p) = 2 * r * (∑ p ∈ P, (p : ℝ)⁻¹) := by
    simp [Finset.mul_sum, div_eq_mul_inv]
  rw [hsum]
  have h₁ : 0 ≤ ((D : ℝ) + 1) * 2 ^ D * R ^ (2 * D) / X := by positivity
  have h₂ : 0 ≤ (2 * (r : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹)) ^ D / (D.factorial : ℝ) := by positivity
  rw [mul_div_assoc (2 : ℝ) ((2 * (r : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹)) ^ D) (D.factorial : ℝ)]
  linarith only [h₁, h₂]

theorem comparisonBound : Spec.comparisonBound := by
  intro r b _
  let X₀ : ℝ := 2 + ∑ i : Fin r, ((b i).natAbs : ℝ)
  have hsum : 0 ≤ ∑ i : Fin r, ((b i).natAbs : ℝ) := by positivity
  refine ⟨4, X₀, by norm_num, by dsimp [X₀]; linarith, ?_⟩
  intro X hX w hw
  have hX₀ : 0 < X := by dsimp [X₀] at hX; linarith
  refine comparison_bound_at X hX₀ (Real.one_le_exp (sq_nonneg _)) b w hw ?_
  intro n hn i
  have hn' : X < (n : ℝ) := (Nat.floor_lt hX₀.le).mp (Finset.mem_Ioc.mp hn).1
  have hi : ((b i).natAbs : ℝ) ≤ ∑ j : Fin r, ((b j).natAbs : ℝ) :=
    Finset.single_le_sum (f := fun j : Fin r ↦ ((b j).natAbs : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_univ i)
  have ha : -(b i : ℝ) ≤ ((b i).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact neg_le_abs _
  have hpos : 0 < (n : ℝ) + (b i : ℝ) := by dsimp [X₀] at hX; linarith
  exact_mod_cast hpos

private theorem tendsto_loglog : Tendsto (fun X : ℝ ↦ Real.log (Real.log X)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

private theorem eventually_scale (C : ℝ) (hC : 0 < C) :
    ∀ᶠ X : ℝ in atTop,
      1 < X ∧ 1 ≤ Real.log (Real.log X) ∧
        C * Real.log (Real.log X) ^ 3 ≤ Real.sqrt (Real.log X) := by
  have ho := (isLittleO_log_rpow_rpow_atTop 3 (s := 1 / 2) (by norm_num)).comp_tendsto
    Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_loglog.eventually_ge_atTop 1,
    ho.bound (inv_pos.mpr hC)] with X hX hU h
  refine ⟨hX, hU, ?_⟩
  change ‖Real.log (Real.log X) ^ (3 : ℝ)‖ ≤ C⁻¹ * ‖Real.log X ^ (1 / 2 : ℝ)‖ at h
  rw [Real.rpow_ofNat, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at h
  calc
    _ ≤ C * (C⁻¹ * Real.sqrt (Real.log X)) := mul_le_mul_of_nonneg_left h hC.le
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hC.ne', one_mul]

private theorem tendsto_cutoff : Tendsto cutoff atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_loglog)

private def depth (X : ℝ) : ℕ :=
  ⌊Real.sqrt (Real.log X / Real.log (cutoff X))⌋₊

private theorem depth_eq_floor (X : ℝ) (hX : 1 < X) (hU : 0 < Real.log (Real.log X)) :
    depth X = ⌊Real.sqrt (Real.log X) / Real.log (Real.log X)⌋₊ := by
  unfold depth cutoff
  rw [Real.log_exp, Real.sqrt_div (Real.log_pos hX).le, Real.sqrt_sq hU.le]

private theorem tendsto_depth : Tendsto depth atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [eventually_scale ((k : ℝ) + 1) (by positivity)] with X h
  obtain ⟨hX, hU, hh⟩ := h
  have hu : 0 < Real.log (Real.log X) := by linarith
  rw [depth_eq_floor X hX hu, Nat.le_floor_iff (by positivity)]
  apply (le_div_iff₀ hu).mpr
  have hpow : Real.log (Real.log X) ≤ Real.log (Real.log X) ^ 3 := by
    simpa using pow_le_pow_right₀ hU (show 1 ≤ (3 : ℕ) by decide)
  have h₁ := mul_le_mul_of_nonneg_right (show (k : ℝ) ≤ (k : ℝ) + 1 by linarith) hu.le
  have h₂ := mul_le_mul_of_nonneg_left hpow (show 0 ≤ (k : ℝ) + 1 by positivity)
  exact h₁.trans (h₂.trans hh)

private theorem eventually_cutoff_le_sqrt_and_crt :
    ∀ᶠ X : ℝ in atTop, cutoff X ≤ Real.sqrt X ∧
      ((depth X : ℝ) + 1) * 2 ^ depth X * cutoff X ^ (2 * depth X) ≤ Real.sqrt X := by
  filter_upwards [eventually_scale 8 (by norm_num), tendsto_cutoff.eventually_ge_atTop 2]
    with X hs hR
  obtain ⟨hX, hU, hscale⟩ := hs
  let u := Real.log (Real.log X)
  let t := Real.sqrt (Real.log X)
  let R := cutoff X
  let D := depth X
  change 1 ≤ u at hU
  change 8 * u ^ 3 ≤ t at hscale
  have hu : 0 < u := by linarith
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = Real.log X := Real.sq_sqrt (Real.log_pos hX).le
  have hlogR : Real.log R = u ^ 2 := Real.log_exp _
  have hlogs : Real.log (Real.sqrt X) = Real.log X / 2 := by
    rw [Real.sqrt_eq_rpow, Real.log_rpow (by linarith : 0 < X)]
    ring
  have hu3 : u ≤ u ^ 3 := by simpa using pow_le_pow_right₀ hU (show 1 ≤ (3 : ℕ) by decide)
  have hut : 8 * u ≤ t := by linarith
  have hsqrt : 0 < Real.sqrt X := Real.sqrt_pos.2 (by linarith)
  have hR₀ : 0 < R := Real.exp_pos _
  have hD : (D : ℝ) ≤ t / u := by
    change (depth X : ℝ) ≤ _
    rw [depth_eq_floor X hX hu]
    exact Nat.floor_le (by positivity)
  have hDu := (le_div_iff₀ hu).mp hD
  have hDu2 : 4 * D * u ^ 2 ≤ Real.log X / 2 := by
    rw [← ht2]
    nlinarith [mul_le_mul_of_nonneg_right hDu (show 0 ≤ 4 * u by positivity),
      mul_le_mul_of_nonneg_right hut ht]
  constructor
  · apply (Real.log_le_log_iff hR₀ hsqrt).mp
    rw [hlogR, hlogs, ← ht2]
    nlinarith [mul_le_mul_of_nonneg_right hut (show 0 ≤ u by positivity),
      mul_le_mul_of_nonneg_right hut ht]
  · change ((D : ℝ) + 1) * 2 ^ D * R ^ (2 * D) ≤ _
    have hpow : ((D : ℝ) + 1) ≤ 2 ^ D := by exact_mod_cast (Nat.lt_two_pow_self (n := D) : D < 2 ^ D)
    have hpow' : (2 : ℝ) ^ D ≤ R ^ D := pow_le_pow_left₀ (by norm_num) hR _
    have h₁ : ((D : ℝ) + 1) * 2 ^ D * R ^ (2 * D) ≤ R ^ (4 * D) := by
      calc
        _ ≤ R ^ D * R ^ D * R ^ (2 * D) := by
          gcongr
          exact hpow.trans hpow'
        _ = _ := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
    refine h₁.trans ((Real.log_le_log_iff (pow_pos hR₀ _) hsqrt).mp ?_)
    rw [Real.log_pow, hlogR, hlogs, Nat.cast_mul, Nat.cast_ofNat]
    exact hDu2

private theorem tendsto_sqrt_div :
    Tendsto (fun X : ℝ ↦ Real.sqrt X / X) atTop (𝓝 0) := by
  refine (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
  exact Real.sqrt_div_self.symm

private theorem tendsto_truncation_error :
    Tendsto (fun X : ℝ ↦ (LocalUniformity.primesUpTo (cutoff X)).sum
      (fun p ↦ ((p : ℝ) ^ (exponent (cutoff X) p + 1))⁻¹ + X⁻¹)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hpi⟩ := OrdinaryV89.PrimeCounts.piBound
  have hlim : Tendsto (fun X : ℝ ↦ C / Real.log (cutoff X) + Real.sqrt X / X) atTop (𝓝 0) := by
    have hl : Tendsto (fun X ↦ C / Real.log (cutoff X)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_cutoff)
    simpa using hl.add tendsto_sqrt_div
  apply squeeze_zero' _ _ hlim
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    positivity
  · filter_upwards [tendsto_cutoff.eventually_ge_atTop 2, eventually_cutoff_le_sqrt_and_crt,
      eventually_gt_atTop (0 : ℝ)] with X hR hcut hX
    let R := cutoff X
    let P := LocalUniformity.primesUpTo R
    have hRpos : 0 < R := Real.exp_pos _
    have hcard : (P.card : ℝ) ≤ C * (R / Real.log R) := by
      have heq : P = Nat.primesLE ⌊R⌋₊ := by
        ext p
        rw [mem_primes hRpos.le, Nat.mem_primesLE, Nat.le_floor_iff hRpos.le, and_comm]
      rw [heq, Nat.primesLE_card_eq_primeCounting]
      exact hpi R hR
    have h₁ : (P.card : ℝ) * R⁻¹ ≤ C / Real.log R := by
      refine (mul_le_mul_of_nonneg_right hcard (inv_nonneg.mpr hRpos.le)).trans_eq ?_
      field_simp [hRpos.ne', (Real.log_pos (show 1 < R by linarith)).ne']
    have h₂ : (P.card : ℝ) * X⁻¹ ≤ Real.sqrt X / X := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right ((card_primes_le R hRpos.le).trans hcut.1)
        (inv_nonneg.mpr hX.le)
    calc
      _ ≤ ∑ _p ∈ P, (R⁻¹ + X⁻¹) := by
        change P.sum (fun p ↦ ((p : ℝ) ^ (exponent R p + 1))⁻¹ + X⁻¹) ≤ _
        apply Finset.sum_le_sum
        intro p hp
        have hp' := (mem_primes hRpos.le).mp hp
        exact add_le_add_left (inv_anti₀ hRpos (prime_power_cutoff hp'.1 hp'.2).2.2.le) _
      _ = (P.card : ℝ) * R⁻¹ + (P.card : ℝ) * X⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_add]
      _ ≤ _ := add_le_add h₁ h₂

private theorem tendsto_crt_error :
    Tendsto (fun X : ℝ ↦ ((depth X : ℝ) + 1) * 2 ^ depth X *
      cutoff X ^ (2 * depth X) / X) atTop (𝓝 0) := by
  apply squeeze_zero' _ _ tendsto_sqrt_div
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    unfold cutoff
    positivity
  · filter_upwards [eventually_cutoff_le_sqrt_and_crt, eventually_ge_atTop (0 : ℝ)]
      with X h hX
    exact div_le_div_of_nonneg_right h.2 hX

private theorem reciprocal_mass_bound (r : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ X : ℝ in atTop,
      2 * r * (∑ p ∈ LocalUniformity.primesUpTo (cutoff X), (p : ℝ)⁻¹) ≤
      K * Real.log (Real.log X) := by
  obtain ⟨B, C, hC, hM⟩ := OrdinaryV89.PrimeCounts.reciprocalMertens
  let K := 2 * (r : ℝ) * (2 + |B| + C) + 1
  have hK : 1 ≤ K := le_add_of_nonneg_left (by positivity)
  refine ⟨K, hK, ?_⟩
  filter_upwards [tendsto_cutoff.eventually_ge_atTop 2, tendsto_loglog.eventually_ge_atTop 1]
    with X hR hu
  let u := Real.log (Real.log X)
  let R := cutoff X
  have hu₀ : 0 < u := by change 1 ≤ u at hu; linarith
  have hlog : Real.log R = u ^ 2 := Real.log_exp _
  have hl : Real.log (Real.log R) ≤ 2 * u := by
    rw [hlog, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hu₀]
  have hu₂ : 1 ≤ Real.log R := by
    rw [hlog]
    change 1 ≤ u at hu
    nlinarith
  have hdiv : C / Real.log R ≤ C := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  have hm := (abs_le.mp (hM R hR)).2
  have hs : (∑ p ∈ LocalUniformity.primesUpTo R, (p : ℝ)⁻¹) ≤ 2 * u + |B| + C := by
    linarith [le_abs_self B]
  calc
    _ ≤ 2 * (r : ℝ) * (2 * u + |B| + C) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ K * u := by
      change 1 ≤ u at hu
      have h₁ := mul_le_mul_of_nonneg_left hu (abs_nonneg B)
      have h₂ := mul_le_mul_of_nonneg_left hu hC
      have h₃ : 2 * (r : ℝ) * (2 * u + |B| + C) ≤
          2 * (r : ℝ) * ((2 + |B| + C) * u) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      dsimp [K]
      nlinarith

private theorem factorial_ratio_le_geometric {z : ℝ} {D : ℕ}
    (hz : 0 ≤ z) (hD : 4 * z ^ 2 ≤ (D : ℝ)) (hD₂ : 2 ≤ D) :
    z ^ D / (D.factorial : ℝ) ≤ (1 / 2 : ℝ) ^ (D - D / 2) := by
  let m := D / 2
  let k := D - m
  have hsum : m + k = D := by dsimp [m, k]; omega
  have hmk : D ≤ 2 * k := by dsimp [m, k]; omega
  have hm : (D : ℝ) ≤ 2 * ((m : ℝ) + 1) := by
    have h : D ≤ 2 * (m + 1) := by dsimp [m]; omega
    exact_mod_cast h
  have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hfact : ((m : ℝ) + 1) ^ k ≤ (D.factorial : ℝ) := by
    have h := Nat.factorial_mul_pow_le_factorial (m := m) (n := k)
    rw [hsum] at h
    have h' := Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)) h
    exact_mod_cast h'
  apply (div_le_iff₀ (by positivity)).mpr
  have hg : (max z 1) ^ 2 ≤ ((m : ℝ) + 1) / 2 := by
    rcases le_total z 1 with h | h
    · rw [max_eq_right h]
      have hm₁ : 1 ≤ m := by dsimp [m]; omega
      have hm₂ : (1 : ℝ) ≤ m := by exact_mod_cast hm₁
      nlinarith
    · rw [max_eq_left h]
      linarith
  calc
    _ ≤ (max z 1) ^ D := pow_le_pow_left₀ hz (le_max_left _ _) _
    _ ≤ (max z 1) ^ (2 * k) := pow_le_pow_right₀ (le_max_right _ _) hmk
    _ = ((max z 1) ^ 2) ^ k := pow_mul _ _ _
    _ ≤ (((m : ℝ) + 1) / 2) ^ k := pow_le_pow_left₀ (by positivity) hg _
    _ = (1 / 2 : ℝ) ^ k * ((m : ℝ) + 1) ^ k := by rw [div_pow, div_pow, one_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfact (by positivity)

private theorem tendsto_factorial_error (r : ℕ) :
    Tendsto (fun X : ℝ ↦
      (2 * (r : ℝ) * (∑ p ∈ LocalUniformity.primesUpTo (cutoff X), (p : ℝ)⁻¹)) ^ depth X /
        ((depth X).factorial : ℝ)) atTop (𝓝 0) := by
  obtain ⟨K, hK, hmass⟩ := reciprocal_mass_bound r
  have hk : Tendsto (fun X ↦ depth X - depth X / 2) atTop atTop := by
    apply tendsto_atTop.2
    intro d
    filter_upwards [tendsto_depth.eventually_ge_atTop (2 * d)] with X hX
    omega
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).comp hk
  refine squeeze_zero' (Eventually.of_forall (fun X ↦ by positivity)) ?_ hlim
  filter_upwards [hmass, eventually_scale (4 * K ^ 2 + 4) (by positivity),
    tendsto_depth.eventually_ge_atTop 2] with X hmassX hscale hD₂
  obtain ⟨hX, hu, hscale⟩ := hscale
  let u := Real.log (Real.log X)
  let t := Real.sqrt (Real.log X)
  let D := depth X
  let z := 2 * (r : ℝ) * (∑ p ∈ LocalUniformity.primesUpTo (cutoff X), (p : ℝ)⁻¹)
  change 1 ≤ u at hu
  change (4 * K ^ 2 + 4) * u ^ 3 ≤ t at hscale
  change z ≤ K * u at hmassX
  have hu₀ : 0 < u := by linarith
  have hu₂ : 1 ≤ u ^ 2 := by nlinarith
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hf : t / u < (D : ℝ) + 1 := by
    dsimp [D]
    rw [depth_eq_floor X hX hu₀]
    exact Nat.lt_floor_add_one _
  have hscaled : (4 * K ^ 2 + 4) * u ^ 2 ≤ t / u := by
    rw [le_div_iff₀ hu₀]
    convert hscale using 1
    ring
  have hsq : z ^ 2 ≤ (K * u) ^ 2 := pow_le_pow_left₀ hz hmassX _
  have hDz : 4 * z ^ 2 ≤ (D : ℝ) := by
    nlinarith
  exact factorial_ratio_le_geometric hz hDz hD₂

private theorem tendsto_comparisonError (r : ℕ) :
    Tendsto (comparisonError r) atTop (𝓝 0) := by
  have h := ((tendsto_truncation_error.const_mul (r : ℝ)).add tendsto_crt_error).add
    (tendsto_factorial_error r)
  unfold comparisonError
  exact (by simpa only [mul_zero, add_zero, depth] using h)

theorem comparison : Spec.comparison := by
  intro r b hb X w hX hw
  obtain ⟨C, X₀, _, _, hbound⟩ := comparisonBound r b hb
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun j ↦ C * comparisonError r (X j)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using ((tendsto_comparisonError r).comp hX).const_mul C
  exact squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _))
    ((hX.eventually_ge_atTop X₀).mono (fun j hj ↦
      hbound (X j) hj (w j) (fun i p hp hlarge ↦ hw j i p hp hlarge))) hlim

theorem marginalComparison : Spec.marginalComparison := by
  intro r b X w hX hw i
  have h := comparison 1 (fun _ ↦ b i) (fun _ _ _ ↦ Subsingleton.elim _ _) X
    (fun j _ ↦ w j i) hX (fun j _ p hp hlarge ↦ hw j i p hp hlarge)
  simpa only [Fin.prod_univ_one] using h


/-- The normalization by the exact number of integers in the dyadic interval. -/
def uniformIntervalMean (X : ℝ) (f : ℕ → ℂ) : ℂ :=
  let s := Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊
  (∑ n ∈ s, f n) / (s.card : ℂ)

/-- Replacing the interval length by its number of integer points preserves
the limit, uniformly over all unit-bounded rows. -/
theorem tendsto_intervalMean_sub_uniform (X : ℕ → ℝ) (f : ℕ → ℕ → ℂ)
    (hX : Tendsto X atTop atTop) (hf : ∀ j n, ‖f j n‖ ≤ 1) :
    Tendsto (fun j ↦ intervalMean (X j) (f j) - uniformIntervalMean (X j) (f j))
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun j ↦ (2 : ℝ) / X j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hX
  refine squeeze_zero' (Eventually.of_forall (fun _ ↦ norm_nonneg _)) ?_ hlim
  filter_upwards [hX.eventually_gt_atTop 2] with j hj
  let x := X j
  let s := Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊
  have hx : 0 < x := by change 2 < x at hj; linarith
  have hcard : |(s.card : ℝ) - x| ≤ 2 := by
    simpa [s, Nat.ModEq, Nat.mod_one] using residue_count_error x hx 1 0 (by decide)
  have hc : 0 < s.card := by
    have h := (abs_le.mp hcard).1
    have hc' : 0 < (s.card : ℝ) := by change 2 < x at hj; linarith
    exact_mod_cast hc'
  have hnorm : ‖uniformIntervalMean x (f j)‖ ≤ 1 := by
    change ‖(∑ n ∈ s, f j n) / (s.card : ℂ)‖ ≤ _
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity), one_mul]
    exact (norm_sum_le _ _).trans (by
      calc
        _ ≤ ∑ _ ∈ s, (1 : ℝ) := Finset.sum_le_sum (fun n _ ↦ hf j n)
        _ = _ := by simp)
  have heq : intervalMean x (f j) - uniformIntervalMean x (f j) =
      (((s.card : ℂ) - (x : ℂ)) / (x : ℂ)) * uniformIntervalMean x (f j) := by
    change (∑ n ∈ s, f j n) / (x : ℂ) - (∑ n ∈ s, f j n) / (s.card : ℂ) =
      (((s.card : ℂ) - (x : ℂ)) / (x : ℂ)) * ((∑ n ∈ s, f j n) / (s.card : ℂ))
    have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    have hc' : (s.card : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    field_simp
  change ‖intervalMean x (f j) - uniformIntervalMean x (f j)‖ ≤ 2 / x
  rw [heq, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  have h : ‖(s.card : ℂ) - (x : ℂ)‖ ≤ 2 := by exact_mod_cast hcard
  exact (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans
    (by simpa using div_le_div_of_nonneg_right h hx.le)


private theorem norm_zeroExtend_le_one (w : Phase) (n : ℤ) : ‖w.zeroExtend n‖ ≤ 1 := by
  by_cases h : 0 < n
  · simp [Phase.zeroExtend_of_pos _ h]
  · simp [Phase.zeroExtend_of_nonpos _ (not_lt.mp h)]

/-- The small-prime comparison with the uniform average over the integers
in the interval. -/
theorem comparison_uniform (r : ℕ) (b : Fin r → ℤ) (hb : Function.Injective b)
    (X : ℕ → ℝ) (w : ℕ → Fin r → Phase) (hX : Tendsto X atTop atTop)
    (hw : ∀ j i p, Nat.Prime p → cutoff (X j) < (p : ℝ) → w j i p = 1) :
    Tendsto (fun j ↦
      uniformIntervalMean (X j) (fun n ↦ ∏ i, (w j i).zeroExtend ((n : ℤ) + b i)) -
        modelMean (cutoff (X j)) b (w j)) atTop (𝓝 0) := by
  let f (j n : ℕ) := ∏ i, (w j i).zeroExtend ((n : ℤ) + b i)
  have hnorm j n : ‖f j n‖ ≤ 1 := by
    rw [show f j n = ∏ i, (w j i).zeroExtend ((n : ℤ) + b i) by rfl, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ norm_zeroExtend_le_one _ _)
  have h := (comparison r b hb X w hX hw).sub (tendsto_intervalMean_sub_uniform X f hX hnorm)
  simp only [sub_zero] at h
  refine h.congr (fun j ↦ ?_)
  dsimp only [f]
  ring

end
end ShiftLimits.SmallPrimeModel
