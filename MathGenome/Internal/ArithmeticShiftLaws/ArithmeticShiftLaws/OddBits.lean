import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.OddBits
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Sqrt
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

open Filter MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal NNReal

namespace ArithmeticShiftLaws

noncomputable section

namespace OddBits

abbrev fairLabelLaw := OddBitsSpec.fairLabelLaw
abbrev oddPart := OddBitsSpec.oddPart
abbrev oddBitSequence := OddBitsSpec.oddBitSequence
abbrev ordinaryStart := OddBitsSpec.ordinaryStart
abbrev parityStart := OddBitsSpec.parityStart
abbrev wordIndicator := @OddBitsSpec.wordIndicator
abbrev wordFrequency := @OddBitsSpec.wordFrequency
abbrev HasFairWords := OddBitsSpec.HasFairWords
abbrev parityPrefixFrequency := @OddBitsSpec.parityPrefixFrequency

end OddBits

open OddBitsSpec

private theorem oddPart_decompose (m : ℕ) :
    2 ^ m.factorization 2 * oddPart m = m :=
  Nat.ordProj_mul_ordCompl_eq_self m 2

private theorem gap_of_oddPart_eq {m n : ℕ} (_hm : 0 < m) (hmn : m < n)
    (h : oddPart m = oddPart n) : 2 * m ≤ n := by
  have hn := oddPart_decompose n
  rw [← h] at hn
  have he : m.factorization 2 < n.factorization 2 := by
    by_contra! he
    have hp : 2 ^ n.factorization 2 ≤ 2 ^ m.factorization 2 :=
      Nat.pow_le_pow_right (by omega) he
    have := Nat.mul_le_mul_right (oddPart m) hp
    rw [hn, oddPart_decompose] at this
    omega
  calc
    2 * m = 2 ^ (m.factorization 2 + 1) * oddPart m := by
      rw [pow_succ, mul_comm (2 ^ _) 2, mul_assoc, oddPart_decompose]
    _ ≤ n := hn ▸ Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))

theorem oddPartWindowInjective : oddPartWindowInjectiveStatement := by
  intro k n hn i j hij
  have aux : ∀ a b : Fin k, a.val < b.val →
      oddPart (n + a.val - 2) ≠ oddPart (n + b.val - 2) := by
    intro a b hab he
    have hg := gap_of_oddPart_eq (m := n + a.val - 2) (n := n + b.val - 2)
      (by omega) (by omega) he
    have := b.isLt
    omega
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hh | hh | hh
  · exact (aux _ _ hh hij).elim
  · exact hh
  · exact (aux _ _ hh hij.symm).elim

theorem oddBitSequenceDilation : oddBitSequenceDilationStatement := by
  intro first second ξ n hn hd
  have h₁ : n / 2 ≠ 1 := by omega
  have h₂ : n / 2 ≠ 2 := by omega
  have h₃ : n - 2 ≠ 1 := by omega
  have h₄ : n - 2 ≠ 2 := by omega
  have h₅ : n - 2 - 2 = 2 * (n / 2 - 2) := by omega
  simp only [oddBitSequence, h₁, h₂, h₃, h₄, ite_false, h₅]
  congr 1
  exact (Nat.ordCompl_self_pow_mul _ 1 Nat.prime_two).symm.trans (by simp [oddPart])

private theorem fairLabelLaw_isProbability : IsProbabilityMeasure fairLabelLaw := by
  unfold fairLabelLaw
  infer_instance

local instance : IsProbabilityMeasure fairLabelLaw := fairLabelLaw_isProbability

private theorem fair_coin_singleton (b : Bool) :
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩ {b} =
      (1 / 2 : ℝ≥0∞) := by
  cases b <;> norm_num [ProbabilityTheory.bernoulliMeasure_apply, unitInterval.toNNReal, unitInterval.symm]
  all_goals rw [← ENNReal.coe_inv_two]; exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (show (⟨1 / 2, by norm_num⟩ : ℝ≥0) = (2 : ℝ≥0)⁻¹ from by
    ext; norm_num)

private theorem measure_label_word {ι : Type*} [Fintype ι] (f : ι → ℕ)
    (hf : Function.Injective f) (w : ι → Bool) :
    fairLabelLaw {ξ | ∀ i, ξ (f i) = w i} = (1 / 2 : ℝ≥0∞) ^ Fintype.card ι := by
  classical
  let s : Finset ℕ := Finset.univ.image f
  let t : ℕ → Set Bool := fun a => {b | ∀ i, f i = a → b = w i}
  have hset : {ξ : BitLabels | ∀ i, ξ (f i) = w i} = (s : Set ℕ).pi t := by
    ext ξ
    constructor
    · intro h a _ i hi
      simpa [← hi] using h i
    · intro h i
      exact h (f i) (by simp [s]) i rfl
  rw [hset, fairLabelLaw, Measure.infinitePi_pi _ (fun _ _ => Set.toFinite _ |>.measurableSet)]
  have ht : ∀ a ∈ s, ProbabilityTheory.bernoulliMeasure true false
      ⟨1 / 2, by norm_num⟩ (t a) = (1 / 2 : ℝ≥0∞) := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    have he : t (f i) = {w i} := by
      ext b
      simp only [t, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h => h i rfl, fun h j hj => by rwa [hf hj]⟩
    rw [he, fair_coin_singleton]
  rw [Finset.prod_congr rfl ht, Finset.prod_const, Finset.card_image_of_injective _ hf,
    Finset.card_univ]

private def labelIndicator {ι : Type*} [Fintype ι] (f : ι → ℕ)
    (w : ι → Bool) (ξ : BitLabels) : ℝ :=
  if ∀ i, ξ (f i) = w i then 1 else 0

private theorem measurable_labelEvent {ι : Type*} [Fintype ι] (f : ι → ℕ) (w : ι → Bool) :
    MeasurableSet {ξ : BitLabels | ∀ i, ξ (f i) = w i} := by
  rw [show {ξ : BitLabels | ∀ i, ξ (f i) = w i} =
      ⋂ i, (fun ξ : BitLabels => ξ (f i)) ⁻¹' {w i} by ext; simp]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply (f i)) (.singleton _)

private theorem integral_labelIndicator {ι : Type*} [Fintype ι] (f : ι → ℕ)
    (hf : Function.Injective f) (w : ι → Bool) :
    ∫ ξ, labelIndicator f w ξ ∂fairLabelLaw = (1 / 2 : ℝ) ^ Fintype.card ι := by
  classical
  have he : labelIndicator f w = Set.indicator {ξ : BitLabels | ∀ i, ξ (f i) = w i}
      (fun _ => (1 : ℝ)) := by
    funext ξ
    by_cases h : ∀ i, ξ (f i) = w i <;> simp [labelIndicator, Set.indicator, h]
  rw [he]
  change (∫ ξ, Set.indicator {ξ : BitLabels | ∀ i, ξ (f i) = w i} (1 : BitLabels → ℝ) ξ ∂fairLabelLaw) = _
  rw [integral_indicator_one (measurable_labelEvent f w), measureReal_def,
    measure_label_word f hf w, ENNReal.toReal_pow]
  congr 1
  norm_num

private theorem wordIndicator_bounds (b : ℕ → Bool) (n : ℕ) {k : ℕ} (w : Fin k → Bool) :
    0 ≤ wordIndicator b n w ∧ wordIndicator b n w ≤ 1 := by
  unfold wordIndicator
  split <;> norm_num

private theorem measurable_wordIndicator (b : BitLabels → ℕ → Bool)
    (hb : ∀ n, Measurable (fun ξ => b ξ n)) (n : ℕ) {k : ℕ} (w : Fin k → Bool) :
    Measurable (fun ξ => wordIndicator (b ξ) n w) := by
  have h : MeasurableSet {ξ | ∀ j : Fin k, b ξ (n + j.val) = w j} := by
    rw [show {ξ | ∀ j : Fin k, b ξ (n + j.val) = w j} =
      ⋂ j : Fin k, (fun ξ => b ξ (n + j.val)) ⁻¹' {w j} by ext; simp]
    exact MeasurableSet.iInter fun j => hb _ (.singleton _)
  convert (measurable_const (a := (1 : ℝ))).indicator h using 1
  funext ξ
  by_cases he : ∀ j : Fin k, b ξ (n + j.val) = w j <;>
    simp [wordIndicator, Set.indicator, he]

private theorem measurable_oddBitSequence (first second : Bool) (n : ℕ) :
    Measurable (fun ξ : BitLabels => oddBitSequence first second ξ n) := by
  unfold oddBitSequence
  split_ifs
  · exact measurable_const
  · exact measurable_const
  · exact measurable_pi_apply _

private theorem integrable_bounded {f : BitLabels → ℝ} (hf : Measurable f)
    (h : ∀ ξ, |f ξ| ≤ 1) : Integrable f fairLabelLaw :=
  (memLp_top_of_bound hf.aestronglyMeasurable 1
    (Eventually.of_forall fun ξ => by simpa [Real.norm_eq_abs] using h ξ)).integrable le_top

private theorem centered_word_pair {k : ℕ} (w : Fin k → Bool)
    (b : BitLabels → ℕ → Bool) (hb : ∀ n, Measurable (fun ξ => b ξ n))
    (n m : ℕ) (f g : Fin k → ℕ)
    (hinj : Function.Injective (Sum.elim f g))
    (hf : ∀ ξ j, b ξ (n + j.val) = ξ (f j))
    (hg : ∀ ξ j, b ξ (m + j.val) = ξ (g j)) :
    let p := (1 / 2 : ℝ) ^ k
    ∫ ξ, (wordIndicator (b ξ) n w - p) * (wordIndicator (b ξ) m w - p)
      ∂fairLabelLaw = 0 := by
  dsimp only
  let p := (1 / 2 : ℝ) ^ k
  let A := fun ξ => wordIndicator (b ξ) n w
  let B := fun ξ => wordIndicator (b ξ) m w
  change (∫ ξ, (A ξ - p) * (B ξ - p) ∂fairLabelLaw) = 0
  have heA : A = labelIndicator f w := by
    funext ξ
    by_cases hc : ∀ j, ξ (f j) = w j <;> simp [A, wordIndicator, labelIndicator, hf, hc]
  have heB : B = labelIndicator g w := by
    funext ξ
    by_cases hc : ∀ j, ξ (g j) = w j <;> simp [B, wordIndicator, labelIndicator, hg, hc]
  have hA : ∫ ξ, A ξ ∂fairLabelLaw = p := by
    rw [heA]
    simpa [p] using
      integral_labelIndicator f (fun i j hij => Sum.inl.inj (hinj (show
        Sum.elim f g (Sum.inl i) = Sum.elim f g (Sum.inl j) from hij))) w
  have hB : ∫ ξ, B ξ ∂fairLabelLaw = p := by
    rw [heB]
    simpa [p] using
      integral_labelIndicator g (fun i j hij => Sum.inr.inj (hinj (show
        Sum.elim f g (Sum.inr i) = Sum.elim f g (Sum.inr j) from hij))) w
  have hAB : ∫ ξ, A ξ * B ξ ∂fairLabelLaw = p ^ 2 := by
    have he : (fun ξ => A ξ * B ξ) = labelIndicator (Sum.elim f g) (Sum.elim w w) := by
      funext ξ
      simp only [A, B, wordIndicator, hf, hg, labelIndicator, Sum.forall,
        Sum.elim_inl, Sum.elim_inr]
      split_ifs <;> simp_all
    rw [he, integral_labelIndicator _ hinj, Fintype.card_sum, Fintype.card_fin,
      pow_add]
    exact (pow_two p).symm
  have hAm : Measurable A := measurable_wordIndicator b hb n w
  have hBm : Measurable B := measurable_wordIndicator b hb m w
  have hbounds (a : ℕ) (ξ : BitLabels) : |wordIndicator (b ξ) a w| ≤ 1 :=
    abs_le.mpr ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans (wordIndicator_bounds _ _ _).1,
      (wordIndicator_bounds _ _ _).2⟩
  have hAi := integrable_bounded hAm (hbounds n)
  have hBi := integrable_bounded hBm (hbounds m)
  have hABi : Integrable (fun ξ => A ξ * B ξ) fairLabelLaw := by
    apply integrable_bounded (hAm.mul hBm)
    intro ξ
    change |A ξ * B ξ| ≤ 1
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hbounds n ξ) (abs_nonneg _)).trans
      (by simpa using hbounds m ξ)
  have he (ξ : BitLabels) :
      (A ξ - p) * (B ξ - p) = ((A ξ * B ξ - p * A ξ) - p * B ξ) + p ^ 2 := by ring
  simp_rw [he]
  rw [integral_add (f := fun ξ => A ξ * B ξ - p * A ξ - p * B ξ)
    ((hABi.sub (hAi.const_mul p)).sub (hBi.const_mul p)) (integrable_const _),
    integral_sub (f := fun ξ => A ξ * B ξ - p * A ξ)
      (hABi.sub (hAi.const_mul p)) (hBi.const_mul p),
    integral_sub hABi (hAi.const_mul p), integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, one_smul, hAB, hA, hB]
  ring


private theorem centeredFrequency_bound {k N D : ℕ} (hN : 0 < N)
    (w : Fin k → Bool) (b : BitLabels → ℕ → Bool)
    (hb : ∀ n, Measurable (fun ξ => b ξ n)) (start : ℕ → ℕ)
    (bad : ℕ → Finset ℕ)
    (hcard : ∑ i ∈ Finset.range N, (bad i).card ≤ N * D)
    (hPair : ∀ i ∈ Finset.range N, ∀ j ∈ Finset.range N, j ∉ bad i →
      ∃ f g : Fin k → ℕ, Function.Injective (Sum.elim f g) ∧
        (∀ ξ a, b ξ (start i + a.val) = ξ (f a)) ∧
        ∀ ξ a, b ξ (start j + a.val) = ξ (g a)) :
    ∫ ξ, (wordFrequency (b ξ) start w N - (1 / 2 : ℝ) ^ k) ^ 2 ∂fairLabelLaw
      ≤ (D : ℝ) / N := by
  classical
  let p := (1 / 2 : ℝ) ^ k
  let X := fun i ξ => wordIndicator (b ξ) (start i) w - p
  let R := Finset.range N
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hX (i : ℕ) (ξ : BitLabels) : |X i ξ| ≤ 1 := by
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    obtain ⟨ha, hb⟩ := wordIndicator_bounds (b ξ) (start i) w
    apply abs_le.mpr
    dsimp [X]
    constructor <;> linarith
  have hXi (i j : ℕ) : Integrable (fun ξ => X i ξ * X j ξ) fairLabelLaw := by
    have hm a : Measurable (X a) := (measurable_wordIndicator b hb (start a) w).sub_const _
    refine integrable_bounded ((hm i).mul (hm j)) (fun ξ => ?_)
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hX i ξ) (abs_nonneg _)).trans (by simpa using hX j ξ)
  have he (ξ : BitLabels) :
      (wordFrequency (b ξ) start w N - p) ^ 2 =
        ((N : ℝ) ^ 2)⁻¹ * ∑ i ∈ R, ∑ j ∈ R, X i ξ * X j ξ := by
    have hs : (∑ i ∈ R, X i ξ) = ∑ i ∈ R, wordIndicator (b ξ) (start i) w - (N : ℝ) * p := by
      simp [X, Finset.sum_sub_distrib, R, nsmul_eq_mul]
    rw [show (∑ i ∈ R, ∑ j ∈ R, X i ξ * X j ξ) = (∑ i ∈ R, X i ξ) ^ 2 by
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]]
    rw [hs]
    unfold wordFrequency
    dsimp [R]
    field_simp
  change (∫ ξ, (wordFrequency (b ξ) start w N - p) ^ 2 ∂fairLabelLaw) ≤ _
  simp_rw [he]
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hXi i j)]
  simp_rw [integral_finsetSum _ (fun j _ => hXi _ j)]
  have hc : ∑ i ∈ R, ∑ j ∈ R, ∫ ξ, X i ξ * X j ξ ∂fairLabelLaw ≤ (N : ℝ) * D := by
    calc
      _ ≤ ∑ i ∈ R, ∑ j ∈ R, if j ∈ bad i then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        split_ifs with hab
        · have hle (ξ : BitLabels) : X i ξ * X j ξ ≤ 1 := by
            calc
              _ ≤ |X i ξ * X j ξ| := le_abs_self _
              _ = |X i ξ| * |X j ξ| := abs_mul _ _
              _ ≤ _ := (mul_le_mul_of_nonneg_right (hX i ξ) (abs_nonneg _)).trans
                (by simpa using hX j ξ)
          simpa using integral_mono (hXi i j) (integrable_const (1 : ℝ)) hle
        · obtain ⟨f,g,hinj,hf,hg⟩ := hPair i hi j hj hab
          exact (centered_word_pair w b hb _ _ f g hinj hf hg).le
      _ ≤ ∑ i ∈ R, ((bad i).card : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast Finset.card_le_card (fun j hj => (Finset.mem_filter.mp hj).2)
      _ ≤ _ := by exact_mod_cast hcard
  calc
    _ ≤ ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) * D) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by field_simp

private theorem memLp_frequency {k : ℕ} (w : Fin k → Bool)
    (b : BitLabels → ℕ → Bool) (hb : ∀ n, Measurable (fun ξ => b ξ n))
    (start : ℕ → ℕ) (N : ℕ) :
    MemLp (fun ξ => wordFrequency (b ξ) start w N) 2 fairLabelLaw := by
  have hm : Measurable (fun ξ => wordFrequency (b ξ) start w N) :=
    (Finset.measurable_sum _ fun i _ => measurable_wordIndicator b hb (start i) w).div_const _
  apply (memLp_top_of_bound hm.aestronglyMeasurable 1 ?_).mono_exponent le_top
  filter_upwards with ξ
  rw [Real.norm_eq_abs, wordFrequency, abs_of_nonneg (by
    exact div_nonneg (Finset.sum_nonneg fun _ _ => (wordIndicator_bounds _ _ _).1)
      (Nat.cast_nonneg _))]
  calc
    _ ≤ (∑ _ ∈ Finset.range N, (1 : ℝ)) / N :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => (wordIndicator_bounds _ _ _).2)
        (Nat.cast_nonneg _)
    _ ≤ 1 := by simpa using (div_self_le_one (a := (N : ℝ)))

private theorem variance_le_centered {X : BitLabels → ℝ} (hX : MemLp X 2 fairLabelLaw)
    (p : ℝ) : variance X fairLabelLaw ≤ ∫ ξ, (X ξ - p) ^ 2 ∂fairLabelLaw := by
  let Y := fun ξ => X ξ + (-p)
  have hy : variance Y fairLabelLaw = variance X fairLabelLaw :=
    variance_add_const hX.aestronglyMeasurable (-p)
  rw [← hy]
  simpa [Y, sub_eq_add_neg, Pi.pow_apply] using
    (variance_le_expectation_sq (X := Y) (hX.aestronglyMeasurable.add aestronglyMeasurable_const))

private theorem injective_two_windows {k : ℕ} {f g : Fin k → ℕ}
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hd : ∀ a c, f a ≠ g c) : Function.Injective (Sum.elim f g) := by
  rintro (a | a) (c | c) h
  · exact congrArg Sum.inl (hf h)
  · exact (hd a c h).elim
  · exact (hd c a h.symm).elim
  · exact congrArg Sum.inr (hg h)

private theorem ordinary_centered {k N : ℕ} (hN : 0 < N) (w : Fin k → Bool) :
    ∫ ξ, (wordFrequency ξ ordinaryStart w N - (1 / 2 : ℝ) ^ k) ^ 2 ∂fairLabelLaw
      ≤ (2 * (k : ℝ) + 1) / N := by
  let bad := fun i => Finset.Icc (i - k) (i + k)
  have hc (i : ℕ) : (bad i).card ≤ 2 * k + 1 := by
    simp only [bad, Nat.card_Icc]
    omega
  have hh : (∫ ξ, (wordFrequency ξ ordinaryStart w N - (1 / 2 : ℝ) ^ k) ^ 2 ∂fairLabelLaw)
      ≤ ((2 * k + 1 : ℕ) : ℝ) / N := by
    apply centeredFrequency_bound hN w (fun ξ => ξ) (fun n => measurable_pi_apply n)
      ordinaryStart bad (by simpa using Finset.sum_le_sum (s := Finset.range N) fun i _ => hc i)
    intro i _ j _ hj
    refine ⟨_, _, injective_two_windows ?_ ?_ ?_, fun _ _ => rfl, fun _ _ => rfl⟩
    · intro a c h
      exact Fin.ext (Nat.add_left_cancel h)
    · intro a c h
      exact Fin.ext (Nat.add_left_cancel h)
    · intro a c h
      have ha := a.isLt
      have hc := c.isLt
      simp only [ordinaryStart] at h
      simp only [bad, Finset.mem_Icc] at hj
      omega
  simpa using hh

private theorem collision_fiber_card {k N : ℕ} (start : ℕ → ℕ)
    (hs : Function.Injective start) (hb : ∀ j, start j ≤ 2 * j + 2)
    (a : Fin k) (m : ℕ) :
    ((Finset.range N).filter (fun j => 2 < start j ∧ oddPart (start j + a.val - 2) = m)).card
      ≤ Nat.log 2 (2 * N + k) + 1 := by
  classical
  let S := (Finset.range N).filter (fun j => 2 < start j ∧ oddPart (start j + a.val - 2) = m)
  let e := fun j => (start j + a.val - 2).factorization 2
  change S.card ≤ _
  rw [← Finset.card_range (Nat.log 2 (2 * N + k) + 1)]
  refine Finset.card_le_card_of_injOn e ?_ ?_
  · intro j hj
    have ⟨hjN, hj0, hm⟩ := Finset.mem_filter.mp (show j ∈ S from hj)
    have hjN := Finset.mem_range.mp hjN
    have haj := a.isLt
    have hp : 2 ^ e j ≤ 2 * N + k := by
      have hp' := Nat.ordProj_dvd (start j + a.val - 2) 2
      have := Nat.le_of_dvd (show 0 < start j + a.val - 2 by omega) hp'
      dsimp [e]
      specialize hb j
      omega
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) hp))
  · intro i hi j hj he
    have hi := (Finset.mem_filter.mp (show i ∈ S from hi)).2.2
    have hj := (Finset.mem_filter.mp (show j ∈ S from hj)).2.2
    have hdi := oddPart_decompose (start i + a.val - 2)
    have hdj := oddPart_decompose (start j + a.val - 2)
    have hip := (Finset.mem_filter.mp (show i ∈ S from ‹i ∈ (S : Set ℕ)›)).2.1
    have hjp := (Finset.mem_filter.mp (show j ∈ S from ‹j ∈ (S : Set ℕ)›)).2.1
    change (start i + a.val - 2).factorization 2 = (start j + a.val - 2).factorization 2 at he
    rw [he, hi] at hdi
    rw [hj] at hdj
    exact hs (by omega)

private theorem odd_centered_discrete {k N : ℕ} (hN : 0 < N) (w : Fin k → Bool)
    (first second : Bool) (start : ℕ → ℕ) (hs : Function.Injective start)
    (hlo : ∀ i, i + 1 ≤ start i) (hhi : ∀ i, start i ≤ 2 * i + 2) :
    ∫ ξ, (wordFrequency (oddBitSequence first second ξ) start w N - (1 / 2 : ℝ) ^ k) ^ 2
        ∂fairLabelLaw ≤
      (((2 * (k + 2) + k * k * (Nat.log 2 (2 * N + k) + 1)) : ℕ) : ℝ) / N := by
  classical
  let R := Finset.range N
  let E := Finset.range (k + 2)
  let L := fun i (a : Fin k) => oddPart (start i + a.val - 2)
  let D := Nat.log 2 (2 * N + k) + 1
  let coll := fun i => (Finset.univ : Finset (Fin k × Fin k)).biUnion fun ab =>
    R.filter (fun j => 2 < start j ∧ L j ab.2 = L i ab.1)
  let bad := fun i => (if i ∈ E then R else ∅) ∪ E ∪ coll i
  have hc (i : ℕ) : (coll i).card ≤ k * k * D := by
    apply (Finset.card_biUnion_le_card_mul _ _ D
      (fun ab _ => collision_fiber_card start hs hhi ab.2 (L i ab.1))).trans
    simp
  have hcard : ∑ i ∈ R, (bad i).card ≤ N * (2 * (k + 2) + k * k * D) := by
    have hrows : ∑ i ∈ R, (if i ∈ E then N else 0) ≤ (k + 2) * N := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (by
        simpa [E] using (Finset.card_le_card (s := R.filter (· ∈ E)) (t := E)
          (fun i hi => (Finset.mem_filter.mp hi).2)))
    calc
      _ ≤ ∑ i ∈ R, ((if i ∈ E then N else 0) + (k + 2) + k * k * D) := by
        apply Finset.sum_le_sum
        intro i _
        exact (Finset.card_union_le _ _).trans <| Nat.add_le_add
          ((Finset.card_union_le _ _).trans (by simp only [E, Finset.card_range]; split <;> simp [R]))
          (hc i)
      _ ≤ _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, R, Finset.card_range]
        nlinarith only [hrows]
  refine centeredFrequency_bound hN w (oddBitSequence first second)
    (measurable_oddBitSequence first second) start bad hcard ?_
  intro i hi j hj hgood
  have he₁ : i ∉ E := by
    intro h
    exact hgood (by simp [bad, h, show j ∈ R from hj])
  have he₂ : j ∉ E := fun h => hgood (by simp [bad, h])
  have hjc : j ∉ coll i := fun h => hgood (by simp [bad, h])
  have hn₁ : k + 2 < start i := by
    have := hlo i
    simp only [E, Finset.mem_range] at he₁
    omega
  have hn₂ : k + 2 < start j := by
    have := hlo j
    simp only [E, Finset.mem_range] at he₂
    omega
  refine ⟨L i, L j, injective_two_windows (oddPartWindowInjective k _ hn₁)
    (oddPartWindowInjective k _ hn₂) ?_, ?_, ?_⟩
  · intro a c he
    exact hjc (Finset.mem_biUnion.mpr ⟨(a,c), Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨hj, by omega, he.symm⟩⟩)
  · intro ξ a
    simp [oddBitSequence, show start i + a.val ≠ 1 by omega,
      show start i + a.val ≠ 2 by omega, L]
  · intro ξ a
    simp [oddBitSequence, show start j + a.val ≠ 1 by omega,
      show start j + a.val ≠ 2 by omega, L]

private theorem odd_centered_log (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (first second : Bool) (start : ℕ → ℕ), Function.Injective start →
      (∀ i, i + 1 ≤ start i) → (∀ i, start i ≤ 2 * i + 2) →
      ∀ (w : Fin k → Bool) (N : ℕ), 0 < N →
      (∫ ξ, (wordFrequency (oddBitSequence first second ξ) start w N - (1 / 2 : ℝ) ^ k) ^ 2
        ∂fairLabelLaw) ≤ C * Real.log (2 * N) / N := by
  let l := Real.log 2
  have hl : 0 < l := Real.log_pos (by norm_num)
  let A : ℝ := 2 * ((k : ℝ) + 2) + k * k * (Real.log (k + 1) / l + 1)
  let B : ℝ := (k : ℝ) * k / l
  have hA : 0 ≤ A := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ k + 1 by linarith [Nat.cast_nonneg (α := ℝ) k])
    positivity
  have hB : 0 ≤ B := by positivity
  refine ⟨A / l + B, by positivity, ?_⟩
  intro first second start hs hlo hhi w N hN
  apply (odd_centered_discrete hN w first second start hs hlo hhi).trans
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have ht : l ≤ Real.log (2 * N) := Real.log_le_log (by norm_num) (by linarith)
  have hlog :
      (Nat.log 2 (2 * N + k) : ℝ) ≤ (Real.log (2 * N) + Real.log (k + 1)) / l := by
    apply (le_div_iff₀ hl).2
    have hpow := Nat.pow_log_le_self 2 (x := 2 * N + k) (by omega)
    have hpow' : (2 : ℝ) ^ Nat.log 2 (2 * N + k) ≤ 2 * (N : ℝ) + k := by exact_mod_cast hpow
    have hbound : 2 * (N : ℝ) + k ≤ (2 * N) * (k + 1) := by
      nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) by positivity) (show 0 ≤ (N : ℝ) - 1 by linarith)]
    have hle := Real.log_le_log (by positivity) (hpow'.trans hbound)
    rwa [Real.log_pow, Real.log_mul (by positivity) (by positivity)] at hle
  have hAl : A ≤ A / l * Real.log (2 * N) := by
    calc
      A = A / l * l := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  push_cast
  calc
    _ ≤ 2 * ((k : ℝ) + 2) + k * k * ((Real.log (2 * N) + Real.log (k + 1)) / l + 1) := by
      gcongr
    _ = A + B * Real.log (2 * N) := by dsimp [A, B]; ring
    _ ≤ _ := by rw [add_mul]; linarith

theorem ordinaryWordVariance : ordinaryWordVarianceStatement := by
  intro k
  refine ⟨2 * (k : ℝ) + 1, by positivity, fun w N hN => ?_⟩
  exact (variance_le_centered (memLp_frequency w (fun ξ => ξ)
    (fun n => measurable_pi_apply n) ordinaryStart N) _).trans (ordinary_centered hN w)

private theorem parityStart_injective (r : Fin 2) : Function.Injective (parityStart r) := by
  intro i j h
  unfold parityStart at h
  omega

private theorem parityStart_lower (r : Fin 2) (i : ℕ) : i + 1 ≤ parityStart r i := by
  have := r.isLt
  unfold parityStart
  omega

private theorem parityStart_upper (r : Fin 2) (i : ℕ) : parityStart r i ≤ 2 * i + 2 := by
  unfold parityStart
  omega

theorem oddWordVariance : oddWordVarianceStatement := by
  intro k
  obtain ⟨C, hC, h⟩ := odd_centered_log k
  refine ⟨C, hC, fun first second r w N hN => ?_⟩
  exact (variance_le_centered (memLp_frequency w (oddBitSequence first second)
    (measurable_oddBitSequence first second) (parityStart r) N) _).trans
      (h first second (parityStart r) (parityStart_injective r) (parityStart_lower r)
        (parityStart_upper r) w N hN)


private theorem squareLog_bound {n : ℕ} (hn : 0 < n) :
    Real.log (2 * ((n ^ 2 : ℕ) : ℝ)) / ((n ^ 2 : ℕ) : ℝ) ≤
      5 * (n : ℝ) ^ (-3 / 2 : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := Real.log_le_rpow_div hn0.le (show (0 : ℝ) < 1/2 by norm_num)
  have hadd : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using (Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num))
  have hroot : 1 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  calc
    _ ≤ 5 * (n : ℝ) ^ (1 / 2 : ℝ) / (n : ℝ) ^ 2 := by
      gcongr
      linarith
    _ = _ := by
      rw [mul_div_assoc, ← Real.rpow_natCast, ← Real.rpow_sub hn0]
      norm_num

private theorem squareInverse_bound {n : ℕ} (hn : 0 < n) :
    (1 : ℝ) / ((n ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ (-3 / 2 : ℝ) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  rw [← Real.rpow_natCast, one_div, ← Real.rpow_neg hn0.le]
  exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)

private theorem ae_tendsto_of_squareMoment (X : ℕ → BitLabels → ℝ) (p C : ℝ)
    (hi : ∀ n, MemLp (X n) 2 fairLabelLaw)
    (h : ∀ n : ℕ, 0 < n → (∫ ξ, (X (n ^ 2) ξ - p) ^ 2 ∂fairLabelLaw)
      ≤ C * (n : ℝ) ^ (-3 / 2 : ℝ)) :
    ∀ᵐ ξ ∂fairLabelLaw, Tendsto (fun n : ℕ => X (n ^ 2) ξ) atTop (𝓝 p) := by
  have he (e : ℝ) (he : 0 < e) :
      ∑' n : ℕ, fairLabelLaw {ξ | e ≤ |X (n ^ 2) ξ - p|} ≠ ∞ := by
    intro htop
    apply absurd (ENNReal.tsum_add_one_eq_top htop (measure_ne_top fairLabelLaw _))
    have hsum : Summable (fun n : ℕ => (C / e ^ 2) * (n : ℝ) ^ (-3 / 2 : ℝ)) :=
      (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
    have hs := (summable_nat_add_iff 1).mpr hsum
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
    let m := n + 1
    let T := {ξ | e ≤ |X (m ^ 2) ξ - p|}
    have heq : T = {ξ | e ^ 2 ≤ (X (m ^ 2) ξ - p) ^ 2} := by
      ext ξ
      change (e ≤ |X (m ^ 2) ξ - p|) ↔ _
      rw [Set.mem_ofPred_eq, ← sq_abs (X (m ^ 2) ξ - p)]
      exact (sq_le_sq₀ he.le (abs_nonneg _)).symm
    have hLp : MemLp (fun ξ => X (m ^ 2) ξ - p) 2 fairLabelLaw :=
      (hi _).sub (memLp_const p)
    have hM := mul_meas_ge_le_integral_of_nonneg
      (μ := fairLabelLaw) (Eventually.of_forall fun ξ => sq_nonneg (X (m ^ 2) ξ - p))
      hLp.integrable_sq (e ^ 2)
    rw [← heq] at hM
    have hR : fairLabelLaw.real T ≤ (C / e ^ 2) * (m : ℝ) ^ (-3 / 2 : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos he)]
      exact (by simpa [mul_comm] using hM.trans (h m (by omega)))
    change fairLabelLaw T ≤ ENNReal.ofReal ((C / e ^ 2) * (m : ℝ) ^ (-3 / 2 : ℝ))
    simpa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top fairLabelLaw T)] using
      ENNReal.ofReal_le_ofReal hR
  have hAE (j : ℕ) : ∀ᵐ ξ ∂fairLabelLaw, ∀ᶠ n : ℕ in atTop,
      |X (n ^ 2) ξ - p| < 1 / ((j : ℝ) + 1) := by
    rw [ae_iff]
    simp only [not_eventually, not_lt]
    exact measure_setOfPred_frequently_eq_zero (he _ (by positivity))
  filter_upwards [ae_all_iff.mpr hAE] with ξ hξ
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hξ j)
  exact ⟨J, fun n hn => by simpa only [Real.dist_eq] using (hJ n hn).trans hj⟩

private theorem frequency_close {k m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (b : ℕ → Bool) (start : ℕ → ℕ) (w : Fin k → Bool) :
    |wordFrequency b start w n - wordFrequency b start w m| ≤
      ((n : ℝ) - m) / n := by
  let I := fun i => wordIndicator b (start i) w
  let A := fun t => ∑ i ∈ Finset.range t, I i
  have hsub : Finset.range m ⊆ Finset.range n := Finset.range_mono hmn
  let d := (Finset.range n) \ (Finset.range m)
  have hadd : (∑ i ∈ d, I i) + A m = A n := Finset.sum_sdiff hsub
  have hcard : d.card = n - m := by
    simp [d, Finset.card_sdiff_of_subset hsub]
  have hAnm₀ : 0 ≤ A n - A m := by
    have : 0 ≤ ∑ i ∈ d, I i := Finset.sum_nonneg fun _ _ => (wordIndicator_bounds _ _ _).1
    linarith
  have hAnm₁ : A n - A m ≤ (n : ℝ) - m := by
    have hs : ∑ i ∈ d, I i ≤ (d.card : ℝ) := by
      simpa using Finset.sum_le_sum (s := d) (g := fun _ => (1 : ℝ))
        (fun _ _ => (wordIndicator_bounds _ _ _).2)
    rw [hcard, Nat.cast_sub hmn] at hs
    linarith
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hnr : (0 : ℝ) < n := by exact_mod_cast (hm.trans_le hmn)
  have hAm₀ : 0 ≤ A m := Finset.sum_nonneg fun _ _ => (wordIndicator_bounds _ _ _).1
  have hAm₁ : A m ≤ m := by
    simpa using Finset.sum_le_sum (s := Finset.range m) (g := fun _ => (1 : ℝ))
      (fun _ _ => (wordIndicator_bounds _ _ _).2)
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have he : A n / n - A m / m =
      ((A n - A m) - (A m / m) * ((n : ℝ) - m)) / n := by field_simp; ring
  change |A n / n - A m / m| ≤ _
  rw [he, abs_div, abs_of_pos hnr]
  apply div_le_div_of_nonneg_right _ hnr.le
  have hprod₀ := mul_nonneg (div_nonneg hAm₀ hmr.le) (sub_nonneg.mpr hmn')
  have hprod₁ : (A m / m) * ((n : ℝ) - m) ≤ (n : ℝ) - m :=
    (mul_le_mul_of_nonneg_right ((div_le_one₀ hmr).mpr hAm₁) (sub_nonneg.mpr hmn')).trans_eq (one_mul _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem full_of_square_frequency {k : ℕ} (w : Fin k → Bool) (b : ℕ → Bool)
    (start : ℕ → ℕ) {p : ℝ}
    (h : Tendsto (fun n : ℕ => wordFrequency b start w (n ^ 2)) atTop (𝓝 p)) :
    Tendsto (wordFrequency b start w) atTop (𝓝 p) := by
  have hs : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro a
    exact ⟨a ^ 2, fun n hn => Nat.le_sqrt'.mpr hn⟩
  have hi : Tendsto (fun n : ℕ => 3 * ((Nat.sqrt n : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (3 : ℝ))).mul
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hs))
  have hb : ∀ᶠ n : ℕ in atTop,
      dist (wordFrequency b start w n) (wordFrequency b start w (n.sqrt ^ 2)) ≤
        3 * ((n.sqrt : ℝ)⁻¹) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hs0 : 0 < n.sqrt := Nat.sqrt_pos.mpr (by omega)
    have hs1 : (1 : ℝ) ≤ n.sqrt := by exact_mod_cast hs0
    have hle := Nat.sqrt_le' n
    have hlt := Nat.lt_succ_sqrt' n
    have hrle : (n.sqrt : ℝ) ^ 2 ≤ n := by exact_mod_cast hle
    have hrlt : (n : ℝ) < ((n.sqrt : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
    have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [Real.dist_eq]
    apply (frequency_close (by positivity : 0 < n.sqrt ^ 2) hle b start w).trans
    push_cast
    rw [← div_eq_mul_inv, div_le_div_iff₀ hnr (by positivity)]
    nlinarith [mul_nonneg (show 0 ≤ (n.sqrt : ℝ) - 1 by linarith)
        (show 0 ≤ (n.sqrt : ℝ) ^ 2 by positivity),
      mul_nonneg (show 0 ≤ (n.sqrt : ℝ) by positivity) (sub_nonneg.mpr hrle),
      mul_pos (show 0 < (n.sqrt : ℝ) by positivity)
        (show 0 < ((n.sqrt : ℝ) + 1) ^ 2 - n by linarith)]
  have hd : Tendsto (fun n => dist (wordFrequency b start w n)
      (wordFrequency b start w (n.sqrt ^ 2))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
      (Eventually.of_forall fun _ => dist_nonneg) hb
  apply (h.comp hs).congr_dist
  simpa only [Function.comp_apply, dist_comm] using hd

theorem ordinaryFairWordsAE : ordinaryFairWordsAEStatement := by
  unfold ordinaryFairWordsAEStatement HasFairWords
  refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun w => ?_
  have h : ∀ᵐ ξ ∂fairLabelLaw,
      Tendsto (fun n : ℕ => wordFrequency ξ ordinaryStart w (n ^ 2)) atTop
        (𝓝 ((1 / 2 : ℝ) ^ k)) := by
    apply ae_tendsto_of_squareMoment (fun n ξ => wordFrequency ξ ordinaryStart w n) _ (2 * (k : ℝ) + 1)
    · exact fun N => memLp_frequency w (fun ξ => ξ) (fun n => measurable_pi_apply n) ordinaryStart N
    · intro n hn
      apply (ordinary_centered (by positivity : 0 < n ^ 2) w).trans
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (squareInverse_bound hn) (by positivity)
  exact h.mono fun ξ hξ => full_of_square_frequency w ξ ordinaryStart hξ

private theorem oddFairWordsAE_for (first second : Bool) (start : ℕ → ℕ)
    (hs : Function.Injective start) (hlo : ∀ i, i + 1 ≤ start i)
    (hhi : ∀ i, start i ≤ 2 * i + 2) :
    ∀ᵐ ξ ∂fairLabelLaw, HasFairWords (oddBitSequence first second ξ) start := by
  unfold HasFairWords
  refine ae_all_iff.mpr fun k => ae_all_iff.mpr fun w => ?_
  obtain ⟨C, hC, h⟩ := odd_centered_log k
  have hsq : ∀ᵐ ξ ∂fairLabelLaw,
      Tendsto (fun n : ℕ => wordFrequency (oddBitSequence first second ξ) start w (n ^ 2))
        atTop (𝓝 ((1 / 2 : ℝ) ^ k)) := by
    apply ae_tendsto_of_squareMoment (fun n ξ => wordFrequency (oddBitSequence first second ξ) start w n) _ (C * 5)
    · exact fun N => memLp_frequency w (oddBitSequence first second)
        (measurable_oddBitSequence first second) start N
    · intro n hn
      apply (h first second start hs hlo hhi w (n ^ 2) (by positivity)).trans
      rw [mul_div_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (squareLog_bound hn) hC
  exact hsq.mono fun ξ hξ => full_of_square_frequency w _ start hξ

theorem oddFairWordsAE : oddFairWordsAEStatement := by
  intro first second
  have h := oddFairWordsAE_for first second ordinaryStart
    (fun _ _ h => Nat.add_right_cancel h) (fun _ => le_rfl) (fun i => by
      unfold ordinaryStart
      omega)
  have hp := ae_all_iff.mpr fun r =>
    oddFairWordsAE_for first second (parityStart r) (parityStart_injective r)
      (parityStart_lower r) (parityStart_upper r)
  exact h.and hp

theorem existsOrdinaryFairBits : existsOrdinaryFairBitsStatement :=
  ordinaryFairWordsAE.exists

theorem existsOddFairBits : existsOddFairBitsStatement := by
  intro first second
  obtain ⟨ξ, ho, hp⟩ := (oddFairWordsAE first second).exists
  exact ⟨ξ, oddBitSequence first second ξ, rfl, by simp [oddBitSequence],
    by simp [oddBitSequence], ho, hp, oddBitSequenceDilation first second ξ⟩


private theorem parityStart_image (r : Fin 2) (N : ℕ) :
    (Finset.range ((N + r.val) / 2)).image (parityStart r) =
      (Finset.Icc 1 N).filter (fun n => n % 2 = r.val) := by
  ext n
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
  have hr := r.isLt
  constructor
  · rintro ⟨i, hi, rfl⟩
    unfold parityStart
    omega
  · rintro ⟨⟨h1, hN⟩, hp⟩
    refine ⟨(n + r.val) / 2 - 1, by omega, ?_⟩
    unfold parityStart
    omega

private theorem parityPrefix_card (r : Fin 2) (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => n % 2 = r.val)).card = (N + r.val) / 2 := by
  rw [← parityStart_image, Finset.card_image_of_injective _ (parityStart_injective r),
    Finset.card_range]

theorem parityPrefixFrequency_eq : parityPrefixFrequency_eqStatement := by
  intro b r k w N
  dsimp [parityPrefixFrequency, wordFrequency]
  rw [parityPrefix_card, ← parityStart_image, Finset.sum_image]
  exact (parityStart_injective r).injOn

theorem oddPrefixWordVariance : oddPrefixWordVarianceStatement := by
  intro k
  obtain ⟨C, hC, hv⟩ := oddWordVariance k
  refine ⟨3 * C, by positivity, fun first second r w N hN => ?_⟩
  rw [show (fun ξ => parityPrefixFrequency (oddBitSequence first second ξ) r w N) =
      (fun ξ => wordFrequency (oddBitSequence first second ξ) (parityStart r) w
        ((N + r.val) / 2)) from funext fun ξ => parityPrefixFrequency_eq _ r k w N]
  let M := (N + r.val) / 2
  have hr := r.isLt
  have hM : 0 < M := by dsimp [M]; omega
  have hMN : M ≤ N := by dsimp [M]; omega
  have hNM : N ≤ 3 * M := by dsimp [M]; omega
  apply (hv first second r w M hM).trans
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hNr : 0 < (N : ℝ) := by positivity
  have hNMr : (N : ℝ) ≤ 3 * M := by exact_mod_cast hNM
  have hMNr : (M : ℝ) ≤ N := by exact_mod_cast hMN
  have hlog : Real.log (2 * M) ≤ Real.log (2 * N) :=
    Real.log_le_log (by positivity) (by linarith)
  calc
    _ ≤ C * Real.log (2 * N) / M :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC) hMr.le
    _ ≤ _ := by
      rw [div_le_div_iff₀ hMr hNr]
      have hlogN : 0 ≤ Real.log (2 * N) :=
        Real.log_nonneg (by
          have : (2 : ℝ) ≤ N := by exact_mod_cast hN
          linarith)
      calc
        _ ≤ (C * Real.log (2 * N)) * (3 * M) :=
          mul_le_mul_of_nonneg_left hNMr (mul_nonneg hC hlogN)
        _ = _ := by ring

theorem parityPrefixFairWords : parityPrefixFairWordsStatement := by
  intro b r h k w
  have hc : Tendsto (fun N : ℕ => (N + r.val) / 2) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    exact fun a => ⟨2 * a, fun _ h => by omega⟩
  exact ((h k w).comp hc).congr (fun N => (parityPrefixFrequency_eq b r k w N).symm)

private theorem tendsto_parity_card_ratio (r : Fin 2) :
    Tendsto (fun N : ℕ => (((N + r.val) / 2 : ℕ) : ℝ) / N) atTop (𝓝 (1 / 2)) := by
  have hr := r.isLt
  have hi : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h₁ : ∀ᶠ N : ℕ in atTop, 1 / 2 - (N : ℝ)⁻¹ ≤
      (((N + r.val) / 2 : ℕ) : ℝ) / N := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hp : 0 < (N : ℝ) := by exact_mod_cast hN
    have hnat : N ≤ 2 * ((N + r.val) / 2) + 1 := by omega
    have hreal : (N : ℝ) ≤ 2 * (((N + r.val) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    rw [le_div_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne']
    linarith
  have h₂ : ∀ᶠ N : ℕ in atTop, (((N + r.val) / 2 : ℕ) : ℝ) / N ≤
      1 / 2 + (N : ℝ)⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hp : 0 < (N : ℝ) := by exact_mod_cast hN
    have hnat : 2 * ((N + r.val) / 2) ≤ N + 1 := by omega
    have hreal : 2 * (((N + r.val) / 2 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast hnat
    rw [div_le_iff₀ hp, add_mul, inv_mul_cancel₀ hp.ne']
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hi)
    (by simpa using tendsto_const_nhds.add hi) h₁ h₂

theorem jointParityFairWords : jointParityFairWordsStatement := by
  intro b r h k w
  have ht := (tendsto_parity_card_ratio r).mul (parityPrefixFairWords b r h k w)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have hM : 0 < (N + r.val) / 2 := by omega
  have hMr : (0 : ℝ) < (((N + r.val) / 2 : ℕ) : ℝ) := by exact_mod_cast hM
  dsimp [parityPrefixFrequency]
  rw [parityPrefix_card]
  field_simp

end

end ArithmeticShiftLaws
