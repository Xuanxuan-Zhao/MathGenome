import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ExtendZero
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Data.PNat.Prime
import Mathlib.MeasureTheory.Measure.Portmanteau
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set ProbabilityTheory
open scoped Topology ENNReal BigOperators

namespace ComplexShiftLimits

open ShiftSpec (Positive ProcessLaw Path uniformPrefix empiricalLaw extend)
open ShiftLimits.ProcessSpec (shiftedRow)

noncomputable section
attribute [local instance] Classical.propDecidable

private def scaledCutoff (c : ℝ) (N : Positive) : Positive :=
  (⌊c * ((N : ℕ) : ℝ)⌋₊).toPNat'

private theorem le_scaledCutoff {c : ℝ} (hc : 1 ≤ c) (N : Positive) :
    N.val ≤ (scaledCutoff c N).val := by
  have hb : (N.val : ℝ) ≤ c * N.val := le_mul_of_one_le_left (by positivity) hc
  have hf := Nat.le_floor hb
  have hp : 0 < ⌊c * (N.val : ℝ)⌋₊ := N.pos.trans_le hf
  simpa only [scaledCutoff, PNat.toPNat'_coe hp] using hf

private theorem scaledCutoff_le {c : ℝ} (hc : 1 ≤ c) (N : Positive) :
    ((scaledCutoff c N).val : ℝ) ≤ c * N.val := by
  have hb : (N.val : ℝ) ≤ c * N.val := le_mul_of_one_le_left (by positivity) hc
  have hp : 0 < ⌊c * (N.val : ℝ)⌋₊ := N.pos.trans_le (Nat.le_floor hb)
  rw [scaledCutoff, PNat.toPNat'_coe hp]
  exact Nat.floor_le (by positivity)

private theorem scaledCutoff_tendsto {c : ℝ} (hc : 1 ≤ c) {N : ℕ → Positive}
    (hN : Tendsto (fun j => (N j).val) atTop atTop) :
    Tendsto (fun j => (scaledCutoff c (N j)).val) atTop atTop :=
  tendsto_atTop_mono (fun j => le_scaledCutoff hc (N j)) hN

private def prefixMass (N : Positive) (A : Set ℕ) : ℝ≥0∞ :=
  (uniformPrefix N : Measure ℕ) A

private theorem prefixMass_eq (N : Positive) (A : Set ℕ) :
    prefixMass N A = (((Finset.Icc 1 N.val).filter (· ∈ A)).card : ℝ≥0∞) / N.val := by
  classical
  have hs : A ∩ Icc 1 N.val = ((Finset.Icc 1 N.val).filter (· ∈ A) : Set ℕ) := by
    ext n
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, mem_inter_iff, mem_Icc]; tauto
  change uniformOn (Icc 1 N.val) A = _
  rw [uniformOn, ProbabilityTheory.cond_apply (measurableSet_Icc : MeasurableSet (Icc 1 N.val)),
    inter_comm (Icc 1 N.val), hs, Measure.count_apply_finset, ← Finset.coe_Icc,
    Measure.count_apply_finset]
  simp [Nat.card_Icc, ENNReal.div_eq_inv_mul]

/-- An injection between events in two prefixes bounds the ratio of their masses. -/
private theorem prefixMass_transfer {L M : Positive} {A B : Set ℕ} (g : ℕ → ℕ)
    (hg : Set.MapsTo g (A ∩ Icc 1 L.val) (B ∩ Icc 1 M.val))
    (hi : Set.InjOn g (A ∩ Icc 1 L.val))
    {K : ℝ≥0∞} (hK : (M.val : ℝ≥0∞) ≤ K * (L.val : ℝ≥0∞)) :
    prefixMass L A ≤ K * prefixMass M B := by
  classical
  let s := (Finset.Icc 1 L.val).filter (· ∈ A)
  let t := (Finset.Icc 1 M.val).filter (· ∈ B)
  have hm (n : ℕ) : n ∈ s ↔ n ∈ A ∩ Icc 1 L.val := by simp [s, and_comm]
  have hn (n : ℕ) : n ∈ t ↔ n ∈ B ∩ Icc 1 M.val := by simp [t, and_comm]
  have hcard : s.card ≤ t.card := Finset.card_le_card_of_injOn g
    (fun n h => (hn _).mpr (hg ((hm _).mp h)))
    (fun x hx y hy h => hi ((hm _).mp hx) ((hm _).mp hy) h)
  rw [prefixMass_eq, prefixMass_eq]
  change (s.card : ℝ≥0∞) / L.val ≤ K * ((t.card : ℝ≥0∞) / M.val)
  have hm0 : (M.val : ℝ≥0∞) ≠ 0 := by exact_mod_cast M.pos.ne'
  have hL0 : (L.val : ℝ≥0∞) ≠ 0 := by exact_mod_cast L.pos.ne'
  calc
    (s.card : ℝ≥0∞) / L.val ≤ (t.card : ℝ≥0∞) / L.val := by gcongr
    _ = ((t.card : ℝ≥0∞) / M.val) * M.val / L.val := by
      rw [ENNReal.div_mul_cancel hm0 (by simp)]
    _ ≤ ((t.card : ℝ≥0∞) / M.val) * (K * L.val) / L.val := by gcongr
    _ = K * ((t.card : ℝ≥0∞) / M.val) := by
      rw [← mul_assoc, ENNReal.mul_div_cancel_right hL0 (by simp), mul_comm]

open private prefix_initial_tendsto from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ResidueSampling

/-- Finite sets of primes above any fixed bound leave arbitrarily small uncovered mass. -/
private theorem exists_small_prime_product (c : ℝ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ S : Finset Nat.Primes, (∀ p ∈ S, c < (p.val : ℝ)) ∧
      (∏ p ∈ S, (1 - (p.val : ℝ≥0∞)⁻¹)) < δ := by
  have hdiv : ¬ Summable (fun p : Nat.Primes => 1 / (p.val : ℝ)) := by
    intro h
    exact not_summable_one_div_on_primes (summable_subtype_iff_indicator.mp h)
  obtain ⟨η, hη, hηδ⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η < δ := by
    obtain ⟨x, hx, hxδ⟩ := exists_between hδ
    exact ⟨x.toReal, ENNReal.toReal_pos hx.ne' (hxδ.trans_le le_top).ne,
      by rwa [ENNReal.ofReal_toReal (hxδ.trans_le le_top).ne]⟩
  let T := (Finset.range (⌊c⌋₊ + 1)).subtype Nat.Prime
  have hlarge : ∃ S : Finset Nat.Primes, (∀ p ∈ S, c < (p.val : ℝ)) ∧
      -Real.log η < ∑ p ∈ S, 1 / (p.val : ℝ) := by
    by_contra! h
    apply hdiv
    refine summable_of_sum_le (fun _ => by positivity)
      (c := -Real.log η + ∑ p ∈ T, 1 / (p.val : ℝ)) fun U => ?_
    rw [← Finset.sum_filter_add_sum_filter_not U (fun p : Nat.Primes => c < (p.val : ℝ))]
    apply add_le_add
    · exact h _ fun p hp => (Finset.mem_filter.mp hp).2
    · apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro p hp
      change p ∈ (Finset.range (⌊c⌋₊ + 1)).subtype Nat.Prime
      exact Finset.mem_subtype.mpr (Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_floor (le_of_not_gt (Finset.mem_filter.mp hp).2))))
  obtain ⟨S, hS, hsum⟩ := hlarge
  have hpos (p : Nat.Primes) : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  have hnonneg (p : Nat.Primes) : 0 ≤ 1 - (p.val : ℝ)⁻¹ := by
    have hp : 1 ≤ (p.val : ℝ) := by exact_mod_cast p.property.one_lt.le
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hp)
  refine ⟨S, hS, ?_⟩
  have hprod : (∏ p ∈ S, (1 - (p.val : ℝ)⁻¹)) < η := by
    calc
      _ ≤ ∏ p ∈ S, Real.exp (-(p.val : ℝ)⁻¹) :=
        Finset.prod_le_prod₀ (fun p _ => hnonneg p) (fun _ _ => Real.one_sub_le_exp_neg _)
      _ = Real.exp (-(∑ p ∈ S, 1 / (p.val : ℝ))) := by
        rw [← Real.exp_sum, Finset.sum_neg_distrib]
        simp only [one_div]
      _ < Real.exp (Real.log η) := Real.exp_lt_exp.mpr (by linarith)
      _ = η := Real.exp_log hη
  apply lt_trans _ hηδ
  have hp (p : Nat.Primes) :
      ENNReal.ofReal (1 - (p.val : ℝ)⁻¹) = 1 - (p.val : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_inv_of_pos (hpos p), ENNReal.ofReal_natCast]
  simp_rw [← hp]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun p _ => hnonneg p)]
  exact (ENNReal.ofReal_lt_ofReal_iff hη).2 hprod

open ResidueSpec (ProfiniteInt)

private theorem digit_zero_eq (p : Nat.Primes) (z : ProfiniteInt) :
    ResidueSpec.digit p 0 z = ResidueSpec.residue p.val z := by
  have he : ResidueSpec.residue (p.val ^ 1) z =
      LocalUniformity.Compatible.residue p.val 1 (z p) :=
    ResidueCRT.residueAtPrimePower p 1 z
  simp only [ResidueSpec.digit, Nat.pow_zero, Nat.div_one, ← he]
  have hd : p.val ∣ p.val ^ 1 := by simp
  calc
    _ = ZMod.castHom hd (ZMod p.val) (ResidueSpec.residue (p.val ^ 1) z) := by
      rw [← map_natCast (ZMod.castHom hd (ZMod p.val)), ZMod.natCast_zmod_val]
    _ = _ := OrdinaryV89.ProfiniteInt.residue_compatible _ _ hd z

/-- The uncovered prefix proportions converge by residue equidistribution. -/
private theorem uncovered_tendsto (N : ℕ → Positive)
    (hN : Tendsto (fun j => (N j).val) atTop atTop) (S : Finset Nat.Primes) :
    Tendsto (fun j => prefixMass (N j) {n | ∀ p ∈ S, ¬ p.val ∣ n}) atTop
      (𝓝 (∏ p ∈ S, (1 - (p.val : ℝ≥0∞)⁻¹))) := by
  let A : Set ProfiniteInt := ⋂ p ∈ S, (ResidueSpec.digit p 0) ⁻¹' ({0}ᶜ : Set (ZMod p.val))
  have hA : IsClopen A := by
    apply isClopen_biInter_finset
    intro p _
    let : NeZero p.val := ⟨p.property.ne_zero⟩
    rw [show ResidueSpec.digit p 0 = ResidueSpec.residue p.val from funext (digit_zero_eq p)]
    exact (OrdinaryV89.ProfiniteInt.isClopen_residue_fiber p.val 0).compl
  have hmass : ResidueSpec.residueHaar A = ∏ p ∈ S, (1 - (p.val : ℝ≥0∞)⁻¹) := by
    let e : Nat.Primes ↪ Nat.Primes × ℕ := ⟨fun p => (p, 0), fun _ _ h => congrArg Prod.fst h⟩
    obtain ⟨hind, hm⟩ := ResidueHaar.digitLaws
    have hmeas (i : Nat.Primes × ℕ) : Measurable (ResidueSpec.digit i.1 i.2) :=
      measurableDigit i.1 i.2
    have he :
        A = ⋂ i ∈ S.map e, (ResidueSpec.digit i.1 i.2) ⁻¹' ({0}ᶜ : Set (ZMod i.1.val)) := by
      ext z
      simp only [A, mem_iInter, Finset.mem_map, mem_preimage]
      constructor
      · rintro hz i ⟨p, hp, rfl⟩
        exact hz p hp
      · intro hz p hp
        exact hz (e p) ⟨p, hp, rfl⟩
    rw [he, hind.measure_inter_preimage_eq_mul (S.map e)
      (fun _ _ => (measurableSet_singleton _).compl), Finset.prod_map]
    apply Finset.prod_congr rfl
    intro p hp
    change ResidueSpec.residueHaar ((ResidueSpec.digit p 0) ⁻¹' ({0}ᶜ : Set (ZMod p.val))) = _
    rw [← Measure.map_apply (hmeas (p, 0)) (measurableSet_singleton _).compl,
      measure_compl (measurableSet_singleton _), hm, measure_univ]
    simp
  have hcl := hA.preimage (continuous_fst : Continuous (Prod.fst : ProfiniteInt × ℝ → _))
  have H' := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (ResidueSampling.residuePosition N hN) (E := Prod.fst ⁻¹' A) (by simp [hcl])
  convert H' using 1
  · ext j
    unfold ResidueSamplingSpec.residuePositionEmpirical
    rw [ProbabilityMeasure.toMeasure_map _,
      Measure.map_apply (measurable_of_countable _) (hA.1.measurableSet.preimage measurable_fst)]
    congr 1
    ext n
    simp [A, digit_zero_eq, map_natCast, ZMod.natCast_eq_zero_iff]
  · congr 1
    change _ = (ResidueSpec.residueHaar.prod ResidueSamplingSpec.positionMeasure) (Prod.fst ⁻¹' A)
    rw [show Prod.fst ⁻¹' A = A ×ˢ (univ : Set ℝ) by ext; simp]
    have hm : ResidueSamplingSpec.positionMeasure univ = 1 := by
      simp [ResidueSamplingSpec.positionMeasure]
    let : IsProbabilityMeasure ResidueSamplingSpec.positionMeasure := ⟨hm⟩
    rw [Measure.prod_prod, hmass, hm, mul_one]


private def bad (f : Positive → ℂ) (h : ℤ) (ε : ℝ) : Set ℕ :=
  {n | ε ≤ ‖extend f ((n : ℤ) + h)‖}

private theorem zero_tail_of_limit (f : Positive → ℂ) (N : ℕ → Positive)
    (hf : Tendsto (fun j => empiricalLaw (extend f) (N j)) atTop
      (𝓝 (⟨Measure.dirac (fun _ : ℤ => (0 : ℂ)), inferInstance⟩ : ProcessLaw ℂ)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j => prefixMass (N j) (bad f 0 ε)) atTop (𝓝 0) := by
  let F : Set (Path ℂ) := {x | ε ≤ ‖x 0‖}
  have hF : IsClosed F := isClosed_le continuous_const (continuous_apply 0).norm
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hf hF
  have hm (j : ℕ) : (empiricalLaw (extend f) (N j) : Measure (Path ℂ)) F =
      prefixMass (N j) (bad f 0 ε) := by
    change (((uniformPrefix (N j)).map (shiftedRow (extend f))) : Measure (Path ℂ)) F = _
    rw [ProbabilityMeasure.toMeasure_map _,
      Measure.map_apply (measurable_of_countable _) hF.measurableSet]
    rfl
  have he : Measure.dirac (fun _ : ℤ => (0 : ℂ)) F = 0 := by
    rw [Measure.dirac_apply' _ hF.measurableSet]
    simp [F, hε.not_ge]
  change (limsup (fun j => (empiricalLaw (extend f) (N j) : Measure (Path ℂ)) F) atTop)
    ≤ Measure.dirac (fun _ : ℤ => (0 : ℂ)) F at h
  simp only [hm, he] at h
  apply tendsto_order.mpr ⟨fun x hx => (not_lt_of_ge bot_le hx).elim, fun x hx => ?_⟩
  exact eventually_lt_of_limsup_lt (lt_of_le_of_lt h hx)

private theorem multiple_tail_le (f : Positive → ℂ)
    (hf : ShiftSpec.IsCompletelyMultiplicative f) (N : Positive)
    {c ε : ℝ} (hc : 1 < c) (p : Nat.Primes) (hp : c < (p.val : ℝ)) :
    prefixMass (scaledCutoff c N) (bad f 0 ε ∩ {n | p.val ∣ n}) ≤
      prefixMass N (bad f 0 (ε / (1 + ‖f p.toPNat‖))) := by
  have hg : Set.MapsTo (fun n : ℕ => n / p.val)
      ((bad f 0 ε ∩ {n | p.val ∣ n}) ∩ Icc 1 (scaledCutoff c N).val)
      (bad f 0 (ε / (1 + ‖f p.toPNat‖)) ∩ Icc 1 N.val) := by
    rintro n ⟨⟨hn, hd⟩, hn1, hn2⟩
    obtain ⟨k, hk⟩ := hd
    have hkpos : 0 < k := by
      by_contra! h
      have : k = 0 := by omega
      simp [hk, this] at hn1
    have hp0 := p.property.pos
    have hkn : n / p.val = k := by simp [hk, hp0]
    have hkN : k ≤ N.val := by
      have hu : (n : ℝ) ≤ c * N.val := (by exact_mod_cast hn2 : (n : ℝ) ≤ _).trans
        (scaledCutoff_le hc.le N)
      have hpk : (n : ℝ) = (p.val : ℝ) * (k : ℝ) := by exact_mod_cast hk
      have hkp : (k : ℝ) ≤ (N.val : ℝ) := by
        have ht := mul_le_mul_of_nonneg_right hp.le (show 0 ≤ (N.val : ℝ) by positivity)
        exact le_of_mul_le_mul_left ((hpk ▸ hu).trans ht) (by exact_mod_cast hp0)
      exact_mod_cast hkp
    change n / p.val ∈ _
    rw [hkn]
    refine ⟨?_, ⟨hkpos, hkN⟩⟩
    let a : Positive := ⟨k, hkpos⟩
    have he : extend f ((n : ℤ) + 0) = f (p.toPNat * a) := by
      have hn0 : (0 : ℤ) < n := by exact_mod_cast hn1
      simp only [add_zero, ShiftSpec.extend, dite_eq_left hn0, Int.toNat_natCast]
      congr 1
      exact Subtype.ext hk
    change ε ≤ ‖extend f ((n : ℤ) + 0)‖ at hn
    rw [he, hf, norm_mul] at hn
    change ε / (1 + ‖f p.toPNat‖) ≤ ‖extend f ((k : ℤ) + 0)‖
    have hk0 : (0 : ℤ) < k := by exact_mod_cast hkpos
    simp only [add_zero, ShiftSpec.extend, dite_eq_left hk0, Int.toNat_natCast]
    apply (div_le_iff₀ (by positivity)).2
    calc
      ε ≤ ‖f p.toPNat‖ * ‖f a‖ := hn
      _ ≤ ‖f a‖ * (1 + ‖f p.toPNat‖) := by
        rw [mul_comm ‖f p.toPNat‖]
        gcongr
        exact le_add_of_nonneg_left zero_le_one
  have hi : Set.InjOn (fun n : ℕ => n / p.val)
      ((bad f 0 ε ∩ {n | p.val ∣ n}) ∩ Icc 1 (scaledCutoff c N).val) := by
    intro x hx y hy h
    have hxd : p.val ∣ x := hx.1.2
    have hyd : p.val ∣ y := hy.1.2
    simpa [Nat.div_mul_cancel hxd, Nat.div_mul_cancel hyd] using congrArg (· * p.val) h
  have hK : (N.val : ℝ≥0∞) ≤ 1 * ((scaledCutoff c N).val : ℝ≥0∞) := by
    simpa using le_scaledCutoff hc.le N
  simpa using prefixMass_transfer _ hg hi hK

private theorem larger_zero_tail (f : Positive → ℂ) (N : ℕ → Positive)
    (hN : Tendsto (fun j => (N j).val) atTop atTop)
    (hf : ShiftSpec.IsCompletelyMultiplicative f)
    (hzero : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j => prefixMass (N j) (bad f 0 ε)) atTop (𝓝 0))
    {c ε : ℝ} (hc : 1 < c) (hε : 0 < ε) :
    Tendsto (fun j => prefixMass (scaledCutoff c (N j)) (bad f 0 ε)) atTop (𝓝 0) := by
  apply tendsto_order.mpr ⟨fun x hx => (not_lt_of_ge bot_le hx).elim, fun δ hδ => ?_⟩
  obtain ⟨S, hS, hprod⟩ := exists_small_prime_product c hδ
  let A : Set ℕ := {n | ∀ p ∈ S, ¬ p.val ∣ n}
  let B : Nat.Primes → Set ℕ := fun p => bad f 0 ε ∩ {n | p.val ∣ n}
  have hcover : bad f 0 ε ⊆ A ∪ ⋃ p ∈ S, B p := by
    intro n hn
    by_cases ha : n ∈ A
    · exact Or.inl ha
    · right
      have : ∃ p ∈ S, p.val ∣ n := by simpa [A] using ha
      obtain ⟨p, hp, hd⟩ := this
      exact mem_iUnion₂.mpr ⟨p, hp, hn, hd⟩
  have hu := uncovered_tendsto _ (scaledCutoff_tendsto hc.le hN) S
  have hs : Tendsto (fun j => ∑ p ∈ S,
      prefixMass (N j) (bad f 0 (ε / (1 + ‖f p.toPNat‖)))) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum S (fun p _ => hzero _ (by positivity)))
  have ht := (hu.add hs)
  rw [add_zero] at ht
  filter_upwards [tendsto_order.mp ht |>.2 δ hprod] with j hj
  refine lt_of_le_of_lt ?_ hj
  calc
    _ ≤ prefixMass (scaledCutoff c (N j)) (A ∪ ⋃ p ∈ S, B p) := measure_mono hcover
    _ ≤ prefixMass (scaledCutoff c (N j)) A + prefixMass (scaledCutoff c (N j)) (⋃ p ∈ S, B p) :=
      measure_union_le _ _
    _ ≤ prefixMass (scaledCutoff c (N j)) A +
        ∑ p ∈ S, prefixMass (N j) (bad f 0 (ε / (1 + ‖f p.toPNat‖))) := by
      apply add_le_add_right
      exact (measure_biUnion_finset_le S B).trans
        (Finset.sum_le_sum fun p hp => multiple_tail_le f hf (N j) hc p (hS p hp))


private theorem larger_shifted_tail (f : Positive → ℂ) (N : ℕ → Positive)
    (hN : Tendsto (fun j => (N j).val) atTop atTop)
    (hzero : ∀ d : ℝ, 1 < d → ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j => prefixMass (scaledCutoff d (N j)) (bad f 0 ε)) atTop (𝓝 0))
    {c : ℝ} (hc : 1 < c) (h : ℤ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j => prefixMass (scaledCutoff c (N j)) (bad f h ε)) atTop (𝓝 0) := by
  -- Outside the initial boundary, translating by h lands in the (c + 1)-scaled prefix.
  let A := bad f h ε \ Iic h.natAbs
  let K := ENNReal.ofReal (c + 1)
  have hK : K ≠ ∞ := ENNReal.ofReal_ne_top
  have hs : Tendsto (fun j => prefixMass (scaledCutoff c (N j)) (Iic h.natAbs)) atTop (𝓝 0) :=
    prefix_initial_tendsto _ (scaledCutoff_tendsto hc.le hN) h.natAbs
  have hl := hzero (c + 1) (by linarith) ε hε
  have hm : Tendsto (fun j => K * prefixMass (scaledCutoff (c + 1) (N j)) (bad f 0 ε))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hl (Or.inr hK)
  have ht := hs.add hm
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hN.eventually (eventually_ge_atTop h.natAbs)] with j hj
  let L := scaledCutoff c (N j)
  let M := scaledCutoff (c + 1) (N j)
  let g := fun n : ℕ => ((n : ℤ) + h).toNat
  have hg0 (n : ℕ) (hn : n ∈ A) : 0 < (n : ℤ) + h := by
    have hn' : h.natAbs < n := lt_of_not_ge hn.2
    have := Int.le_natAbs (a := -h)
    rw [Int.natAbs_neg] at this
    omega
  have hcast (n : ℕ) (hn : n ∈ A) : (g n : ℤ) = (n : ℤ) + h :=
    Int.toNat_of_nonneg (hg0 n hn).le
  have hg : Set.MapsTo g (A ∩ Icc 1 L.val) (bad f 0 ε ∩ Icc 1 M.val) := by
    rintro n ⟨hn, _, hnL⟩
    refine ⟨?_, ?_, ?_⟩
    · have hb := hn.1
      change ε ≤ ‖extend f ((g n : ℤ) + 0)‖
      rw [hcast _ hn, add_zero]
      exact hb
    · have := hg0 n hn
      have := hcast n hn
      omega
    · change g n ≤ (⌊(c + 1) * ((N j).val : ℝ)⌋₊).toPNat'.val
      have hnL' : (n : ℝ) ≤ c * ((N j).val : ℝ) :=
        (show (n : ℝ) ≤ (L.val : ℝ) by exact_mod_cast hnL).trans (scaledCutoff_le hc.le _)
      have hhn : (h : ℝ) ≤ ((N j).val : ℝ) := by
        exact_mod_cast (Int.le_natAbs (a := h)).trans (by exact_mod_cast hj)
      have hgc : (g n : ℝ) = (n : ℝ) + (h : ℝ) := by exact_mod_cast hcast n hn
      have hbound : (g n : ℝ) ≤ (c + 1) * ((N j).val : ℝ) := by
        rw [hgc, add_mul, one_mul]
        exact add_le_add hnL' hhn
      have hh := Nat.le_floor hbound
      have hp : 0 < ⌊(c + 1) * ((N j).val : ℝ)⌋₊ := by
        have := hg0 n hn
        have := hcast n hn
        omega
      simpa [PNat.toPNat'_coe hp] using hh
  have hi : Set.InjOn g (A ∩ Icc 1 L.val) := by
    intro n hn m hp hnm
    have he := congrArg (fun x : ℕ => (x : ℤ)) hnm
    rw [hcast _ hn.1, hcast _ hp.1] at he
    omega
  have hML : (M.val : ℝ≥0∞) ≤ K * (L.val : ℝ≥0∞) := by
    have hb : (M.val : ℝ) ≤ (c + 1) * (L.val : ℝ) :=
      (scaledCutoff_le (by linarith : 1 ≤ c + 1) _).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast le_scaledCutoff hc.le (N j)) (by linarith))
    simpa only [K, ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by linarith : 0 ≤ c + 1)]
      using ENNReal.ofReal_le_ofReal hb
  have hsub : bad f h ε ⊆ Iic h.natAbs ∪ A := by
    intro n hn
    by_cases hmem : n ∈ Iic h.natAbs
    · exact Or.inl hmem
    · exact Or.inr ⟨hn, hmem⟩
  exact ((measure_mono hsub).trans (measure_union_le _ _)).trans
    (add_le_add_right (prefixMass_transfer g hg hi hML) _)

private theorem path_limit_of_zero_tails (f : Positive → ℂ) (N : ℕ → Positive)
    (hz : ∀ h : ℤ, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun j => prefixMass (N j) (bad f h ε)) atTop (𝓝 0)) :
    Tendsto (fun j => empiricalLaw (extend f) (N j)) atTop
      (𝓝 (⟨Measure.dirac (fun _ : ℤ => (0 : ℂ)), inferInstance⟩ : ProcessLaw ℂ)) := by
  apply tendsto_of_forall_isClosed_limsup_le'
  intro F hF
  let z : Path ℂ := fun _ => 0
  change _ ≤ Measure.dirac z F
  rw [Measure.dirac_apply' _ hF.measurableSet]
  by_cases h : z ∈ F
  · rw [indicator_of_mem h]
    exact limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun _ => prob_le_one)
  rw [indicator_of_notMem h]
  have hn : Fᶜ ∈ 𝓝 z := hF.isOpen_compl.mem_nhds h
  rw [nhds_pi, Filter.mem_pi'] at hn
  obtain ⟨H, U, hU, hsub⟩ := hn
  choose ε hε hball using fun i => Metric.mem_nhds_iff.mp (hU i)
  have hsum : Tendsto (fun j => ∑ i ∈ H, prefixMass (N j) (bad f i (ε i)))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using (tendsto_finsetSum H (fun i _ => hz i _ (hε i)))
  rw [← hsum.limsup_eq]
  refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
  refine Eventually.of_forall fun j => ?_
  change (((uniformPrefix (N j)).map (shiftedRow (extend f))) : Measure (Path ℂ)) F ≤ _
  rw [ProbabilityMeasure.toMeasure_map _,
    Measure.map_apply (measurable_of_countable _) hF.measurableSet]
  refine (measure_mono ?_).trans (measure_biUnion_finset_le H (fun i => bad f i (ε i)))
  intro n hn
  simp only [mem_iUnion]
  by_contra! hb
  have hin : shiftedRow (extend f) n ∈ (↑H : Set ℤ).pi U := by
    intro i hi
    apply hball i
    simpa [Metric.mem_ball, dist_zero_right, z, shiftedRow, bad, not_le] using hb i hi
  exact hsub hin hn

/-- Completely multiplicative observations that converge to the zero path
retain that limit after multiplying the prefix endpoints by a fixed factor. -/
theorem extendZero : ExtendZeroSpec.extendZeroStatement := by
  intro f N c hc hf zeroLaw h
  obtain ⟨hN, hzero⟩ := h
  have hscalar := fun ε hε => zero_tail_of_limit f N hzero (ε := ε) hε
  exact ⟨scaledCutoff_tendsto hc.le hN, path_limit_of_zero_tails f _
    (fun k ε hε => larger_shifted_tail f N hN
      (fun d hd e he => larger_zero_tail f N hN hf hscalar hd he) hc k hε)⟩

end
end ComplexShiftLimits
