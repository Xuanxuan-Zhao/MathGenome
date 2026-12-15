import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Nonmultiplicative
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.RandomCorrelation
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.BToU
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.DyadicWindows
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PredictionDefs

namespace OrdinaryV89.Nonmultiplicative

open Filter MeasureTheory
open RandomCorrelation (correlationMean randomSign shiftProduct)
open Specs.OrdinaryV89.ApSampling
open NonmultiplicativeSpec
open scoped Topology ENNReal

noncomputable section

private theorem ae_fourth_power {k : ℕ} (h : Fin (k + 1) → ℕ)
    (hh : Function.Injective h) :
    ∀ᵐ x ∂unitLaw, Tendsto (fun j : ℕ => correlationMean h (j ^ 4) x) atTop (𝓝 0) := by
  let : IsProbabilityMeasure unitLaw := ⟨by simp [unitLaw, Real.volume_Ico]⟩
  let f (j : ℕ) (x : ℝ) := |correlationMean h (j ^ 4) x| ^ 2
  have hm (j : ℕ) : Measurable (f j) := by
    simp only [f, correlationMean, RandomCorrelationSpec.correlationMean]
    exact (continuous_abs.measurable.comp ((Finset.measurable_sum _ fun n _ =>
      RandomCorrelation.measurable_randomSign (shiftProduct h n)).div_const _)).pow_const _
  have hb (N : ℕ) (x : ℝ) : |correlationMean h N x| ≤ 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [RandomCorrelationSpec.correlationMean]
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [correlationMean, RandomCorrelationSpec.correlationMean]
    rw [abs_div, abs_of_pos hNr, div_le_one hNr]
    calc
      |∑ n ∈ Finset.Icc 1 N, randomSign (shiftProduct h n) x| ≤
          ∑ n ∈ Finset.Icc 1 N, |randomSign (shiftProduct h n) x| := Finset.abs_sum_le_sum_abs ..
      _ = N := by simp [RandomCorrelation.abs_randomSign, Nat.card_Icc]
  have hi (j : ℕ) : Integrable (f j) unitLaw := by
    refine (integrable_const (1 : ℝ)).mono (hm j).aestronglyMeasurable ?_
    exact ae_of_all _ fun x => by
      simp only [f, Real.norm_eq_abs, abs_pow, abs_abs, abs_one]
      nlinarith [hb (j ^ 4) x, abs_nonneg (correlationMean h (j ^ 4) x)]
  have hsum : (∫⁻ x, ∑' j, ENNReal.ofReal (f j x) ∂unitLaw) ≠ ∞ := by
    rw [lintegral_tsum (fun j => (hm j).ennreal_ofReal.aemeasurable)]
    simp_rw [← ofReal_integral_eq_lintegral_ofReal (hi _) (ae_of_all _ fun x => sq_nonneg _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun j => integral_nonneg (fun x => sq_nonneg _))
      (RandomCorrelation.summable_fourth_power_moments h hh)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun j => (hm j).ennreal_ofReal.aemeasurable)
    hsum] with x hx
  have hs : Summable (fun j => f j x) := by
    have hhx : (∑' j, ((f j x).toNNReal : ℝ≥0∞)) ≠ ∞ := hx.ne
    have hs := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hhx
    simpa only [Real.coe_toNNReal _ (show 0 ≤ f _ x from sq_nonneg _)] using hs
  have ht := hs.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  obtain ⟨J, hJ⟩ := ht (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨J, fun j hj => ?_⟩
  have hhj := hJ j hj
  rw [Real.dist_eq, sub_zero] at hhj ⊢
  rw [abs_of_nonneg (show 0 ≤ f j x from sq_nonneg _)] at hhj
  dsimp [f] at hhj
  nlinarith [abs_nonneg (correlationMean h (j ^ 4) x)]

private theorem sum_positive_eq_range {R : Type*} [AddCommMonoid R]
    (v : ℕ → R) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, v n) = ∑ i ∈ Finset.range N, v (i + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel]
  simp only [Nat.add_comm 1]

/-- Bounded summands fill the gaps between consecutive fourth powers. -/
private theorem fourth_power_to_full (v : ℕ → ℝ) (hv : ∀ n, |v n| ≤ 1)
    (h : Tendsto (fun j : ℕ => (∑ i ∈ Finset.range (j ^ 4), v i) / (j ^ 4 : ℕ))
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (∑ i ∈ Finset.range N, v i) / N) atTop (𝓝 0) := by
  have hInv : Tendsto (fun j : ℕ => (j : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hErr : Tendsto (fun j : ℕ => (1 + (j : ℝ)⁻¹) ^ 4 - 1) atTop (𝓝 0) := by
    simpa using ((hInv.const_add (1 : ℝ)).pow 4).sub_const 1
  have hbound : Tendsto (fun j : ℕ =>
      |(∑ i ∈ Finset.range (j ^ 4), v i) / (j ^ 4 : ℕ)| +
        ((1 + (j : ℝ)⁻¹) ^ 4 - 1)) atTop (𝓝 0) := by
    simpa using h.abs.add hErr
  rw [Metric.tendsto_atTop] at hbound ⊢
  intro ε hε
  obtain ⟨J, hJ⟩ := hbound ε hε
  refine ⟨(max J 1) ^ 4, fun N hN => ?_⟩
  have hex : ∃ j : ℕ, N < (j + 1) ^ 4 := ⟨N, (Nat.lt_succ_self N).trans_le (le_self_pow (by omega) (by decide))⟩
  let j := Nat.find hex
  have hj₂ : N < (j + 1) ^ 4 := Nat.find_spec hex
  have hj₁ : j ^ 4 ≤ N := by
    rcases Nat.eq_zero_or_pos j with hz | hp
    · simp [hz]
    have hh := Nat.find_min hex (show j - 1 < j by omega)
    simpa [Nat.sub_add_cancel hp] using Nat.le_of_not_gt hh
  have hj : max J 1 ≤ j := by
    by_contra! hh
    exact (not_lt_of_ge (le_trans (Nat.pow_le_pow_left (by omega : j + 1 ≤ max J 1) 4) hN)) hj₂
  have hjp : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have ha : (0 : ℝ) < (j ^ 4 : ℕ) := by push_cast; positivity
  have hNj : ((j ^ 4 : ℕ) : ℝ) ≤ N := by exact_mod_cast hj₁
  have hNp := ha.trans_le hNj
  have htail : |∑ i ∈ Finset.Ico (j ^ 4) N, v i| ≤ (N : ℝ) - (j ^ 4 : ℕ) := by
    calc
      _ ≤ ∑ i ∈ Finset.Ico (j ^ 4) N, |v i| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _i ∈ Finset.Ico (j ^ 4) N, (1 : ℝ) := Finset.sum_le_sum fun i _ => hv i
      _ = _ := by simp [Nat.card_Ico, Nat.cast_sub hj₁]
  have hg : ((N : ℝ) - (j ^ 4 : ℕ)) / N ≤ (1 + (j : ℝ)⁻¹) ^ 4 - 1 := by
    calc
      _ ≤ ((N : ℝ) - (j ^ 4 : ℕ)) / (j ^ 4 : ℕ) :=
        div_le_div_of_nonneg_left (sub_nonneg.mpr hNj) ha hNj
      _ ≤ ((((j + 1) ^ 4 : ℕ) : ℝ) - (j ^ 4 : ℕ)) / (j ^ 4 : ℕ) :=
        div_le_div_of_nonneg_right (sub_le_sub_right (by exact_mod_cast hj₂.le) _) ha.le
      _ = _ := by
        push_cast
        field_simp
  have hh := hJ j (le_trans (le_max_left _ _) hj)
  rw [Real.dist_eq, sub_zero] at hh ⊢
  apply lt_of_le_of_lt _ (le_abs_self _ |>.trans_lt hh)
  rw [← Finset.sum_range_add_sum_Ico v hj₁, add_div]
  calc
    _ ≤ |(∑ i ∈ Finset.range (j ^ 4), v i) / (N : ℝ)| +
        |(∑ i ∈ Finset.Ico (j ^ 4) N, v i) / (N : ℝ)| := abs_add_le ..
    _ ≤ _ := by
      simp only [abs_div, abs_of_pos hNp, abs_of_pos ha]
      exact add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) ha hNj)
        ((div_le_div_of_nonneg_right htail hNp.le).trans hg)

private theorem ae_all_correlations :
    ∀ᵐ x ∂unitLaw, ∀ (k : ℕ) (h : Fin (k + 1) → ℕ), Function.Injective h →
      Tendsto (fun N => correlationMean h N x) atTop (𝓝 0) := by
  rw [ae_all_iff]
  intro k
  rw [ae_all_iff]
  intro h
  by_cases hh : Function.Injective h
  · filter_upwards [ae_fourth_power h hh] with x hx _
    simp only [correlationMean, RandomCorrelationSpec.correlationMean, sum_positive_eq_range] at hx ⊢
    exact fourth_power_to_full _ (fun n => (RandomCorrelation.abs_randomSign _ _).le) hx
  · exact ae_of_all _ (fun _ h' => (hh h').elim)

private theorem exists_random_signs :
    ∃ x : ℝ, binaryDigit 2 x = false ∧ binaryDigit 3 x = false ∧
      binaryDigit 7 x = true ∧
      ∀ (k : ℕ) (h : Fin (k + 1) → ℕ), Function.Injective h →
        Tendsto (fun N => correlationMean h N x) atTop (𝓝 0) := by
  let p₂ : PrimeIndex := ⟨2, by decide⟩
  let p₃ : PrimeIndex := ⟨3, by decide⟩
  let p₇ : PrimeIndex := ⟨7, by decide⟩
  let s : Finset PrimeIndex := {p₂, p₃, p₇}
  let w : s → Bool := fun p => decide (p.val.val = 7)
  have hpos : unitLaw {x | ∀ p : s, binaryDigit p.val.val x = w p} ≠ 0 := by
    rw [RandomCorrelation.finitePrimeLaw s w]
    exact pow_ne_zero _ (by norm_num)
  have hf := (frequently_ae_iff.mpr hpos).and_eventually ae_all_correlations
  obtain ⟨x, hx, hgood⟩ := hf.exists
  have h₂ := hx ⟨p₂, by simp [s]⟩
  have h₃ := hx ⟨p₃, by simp [s]⟩
  have h₇ := hx ⟨p₇, by simp [s]⟩
  exact ⟨x, by simpa [p₂, w] using h₂, by simpa [p₃, w] using h₃,
    by simpa [p₇, w] using h₇, hgood⟩


private theorem prefix_nat (v : ArithmeticSequence) (N : ℕ) :
    prefixAverage (N : ℝ) v = (∑ i ∈ Finset.range N, v (i + 1)) / (N : ℂ) := by
  simp [prefixAverage, prefixIndices, LocalUniformity.initialSegment, sum_positive_eq_range]

private theorem cancel_translated {v w : ArithmeticSequence} (D : ℕ)
    (hw : ∀ n : ℕ, v (D + n + 1) = w (n + 1))
    (h : Tendsto (fun N : ℕ => prefixAverage (N : ℝ) w) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => prefixAverage (N : ℝ) v) atTop (𝓝 0) := by
  let S := ∑ i ∈ Finset.range D, v (i + 1)
  have hinvR : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun N : ℕ => (N : ℂ)⁻¹) atTop (𝓝 0) := by
    have ht := (Complex.continuous_ofReal.tendsto 0).comp hinvR
    change Tendsto (fun N : ℕ => (↑((N : ℝ)⁻¹) : ℂ)) atTop (𝓝 (↑(0 : ℝ))) at ht
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_zero] using ht
  have hden : Tendsto (fun N : ℕ => 1 + (D : ℂ) * (N : ℂ)⁻¹) atTop (𝓝 1) := by
    simpa using (hinv.const_mul (D : ℂ)).const_add 1
  have ht : Tendsto (fun N : ℕ =>
      (S * (N : ℂ)⁻¹ + prefixAverage (N : ℝ) w) /
        (1 + (D : ℂ) * (N : ℂ)⁻¹)) atTop (𝓝 0) := by
    have hnum : Tendsto (fun N : ℕ => S * (N : ℂ)⁻¹ + prefixAverage (N : ℝ) w)
        atTop (𝓝 0) := by simpa using (hinv.const_mul S).add h
    have hdiv := hnum.div hden one_ne_zero
    change Tendsto (fun N : ℕ => (S * (N : ℂ)⁻¹ + prefixAverage (N : ℝ) w) /
      (1 + (D : ℂ) * (N : ℂ)⁻¹)) atTop (𝓝 ((0 : ℂ) / 1)) at hdiv
    simpa only [zero_div] using hdiv
  apply (tendsto_add_atTop_iff_nat D).mp
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.add_comm N D, prefix_nat, prefix_nat, Finset.sum_range_add, Nat.cast_add]
  simp_rw [hw]
  dsimp [S]
  field_simp [hn]
  ring

private def NatShiftCancellation (b : ArithmeticSequence) : Prop :=
  ∀ (k : ℕ) (h : Fin (k + 1) → ℕ), Function.Injective h →
    Tendsto (fun N : ℕ => prefixAverage (N : ℝ)
      (fun n => ∏ i, b (n + h i))) atTop (𝓝 0)

private theorem signed_cancellation {b : ArithmeticSequence}
    (hb : NatShiftCancellation b) : ShiftCancellation b := by
  intro k h hh
  let D := ∑ i, (-(h i)).toNat
  have hD (i : Fin (k + 1)) : (-(h i)).toNat ≤ D :=
    Finset.single_le_sum (f := fun i => (-(h i)).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let a (i : Fin (k + 1)) := ((D : ℤ) + h i).toNat
  have ha (i : Fin (k + 1)) : (a i : ℤ) = D + h i := by
    rw [Int.toNat_of_nonneg]
    have hi : ((-(h i)).toNat : ℤ) ≤ D := by exact_mod_cast hD i
    have hj := Int.self_le_toNat (-(h i))
    omega
  have hai : Function.Injective a := by
    intro i j hij
    apply hh
    have hij' := congrArg (fun n : ℕ => (n : ℤ)) hij
    rw [ha, ha] at hij'
    omega
  apply cancel_translated D _ (hb k a hai)
  intro n
  apply Finset.prod_congr rfl
  intro i _
  have hz : 0 < ((D + n + 1 : ℕ) : ℤ) + h i := by
    have hi := ha i
    omega
  rw [zeroExtend_positive _ _ hz]
  congr 1
  have hi := ha i
  omega

private theorem real_sign_cancellation (x : ℝ)
    (hg : CompletelyMultiplicative (fun n => (randomSign n x : ℂ)))
    (hx : ∀ (k : ℕ) (h : Fin (k + 1) → ℕ), Function.Injective h →
      Tendsto (fun N => correlationMean h N x) atTop (𝓝 0)) :
    NatShiftCancellation (fun n => (randomSign n x : ℂ)) := by
  intro k h hh
  have hprod (t : Finset (Fin (k + 1))) (n : ℕ) (hn : 0 < n) :
      (randomSign (∏ i ∈ t, (n + h i)) x : ℂ) =
        ∏ i ∈ t, (randomSign (n + h i) x : ℂ) := by
    classical
    induction t using Finset.induction_on with
    | empty => simpa using hg.1
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, ← ih]
      exact hg.2 _ _ (by omega) (Finset.prod_pos fun i _ => by omega)
  have ht := (Complex.continuous_ofReal.tendsto 0).comp (hx k h hh)
  rw [Complex.ofReal_zero] at ht
  refine ht.congr' (Eventually.of_forall fun N => ?_)
  change (↑(correlationMean h N x) : ℂ) = _
  simp only [correlationMean, RandomCorrelationSpec.correlationMean,
    Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast,
    prefixAverage, prefixIndices, Nat.floor_natCast, LocalUniformity.initialSegment]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  exact hprod Finset.univ n (by have := (Finset.mem_Icc.mp hn).1; omega)

private theorem signs_oneBounded {b : ArithmeticSequence} (hb : Signs b) : OneBounded b := by
  intro n hn
  rcases hb n hn with h | h <;> simp [h]

private theorem balanced_of_signs {b : ArithmeticSequence} (hb : Signs b)
    (hc : ShiftCancellation b) : B b := by
  intro s _ h hh
  let α := LocalUniformity.CubeVertex s
  let d := Fintype.card α
  have hd : 0 < d := Fintype.card_pos_iff.mpr ⟨∅⟩
  let e : Fin (d - 1 + 1) ≃ α :=
    (finCongr (Nat.sub_add_cancel hd)).trans (Fintype.equivFin α).symm
  let a := LocalUniformity.CubeSpec.position (0 : ℤ) h ∘ e
  have ha : Function.Injective a := hh.comp e.injective
  refine (hc (d - 1) a ha).congr' (Eventually.of_forall fun N => ?_)
  congr 1
  funext n
  unfold cubeCorrelation LocalUniformity.CubeSpec.cornerProduct
  calc
    _ = ∏ ω : α, zeroExtend b ((n : ℤ) + LocalUniformity.CubeSpec.position 0 h ω) :=
      e.prod_comp _
    _ = _ := by
      apply Finset.prod_congr rfl
      intro ω _
      simp only [LocalUniformity.CubeSpec.position, zero_add,
        LocalUniformity.CubeSpec.conjugateAt]
      let z := (n : ℤ) + ∑ i ∈ ω, h i
      change zeroExtend b z = if Even ω.card then zeroExtend b z else _
      by_cases hz : 0 < z
      · rw [zeroExtend_positive _ _ hz]
        rcases hb z.toNat (by omega) with hb' | hb' <;> simp [hb', LocalUniformity.conjugate]
      · rw [zeroExtend_nonpositive _ _ (by omega)]
        simp [LocalUniformity.conjugate]

private theorem prediction_counterexample {g u : ArithmeticSequence} (hg : OneBounded g)
    (hm : CompletelyMultiplicative g) (heq : ∀ n : ℕ, 0 < n → u n = g (n + 1))
    (hu : ∀ n : ℕ, 0 < n → u n * g (n + 1) = 1) :
    (∃ F : ExternalObservations 1, (F.forms 0).a = 1 ∧ (F.forms 0).c = 1 ∧
      F.factors 0 = g ∧ ∀ n : ℕ, 0 < n → (F.point (n : ℤ) 0 : ℂ) = u n) ∧ ¬ P u := by
  let F : ExternalObservations 1 :=
    { forms := fun _ => ⟨1, 1, by decide⟩
      factors := fun _ => g
      oneBounded := fun _ => hg
      multiplicative := fun _ => ⟨hm.1, fun m n hp hq _ => hm.2 m n hp hq⟩ }
  have hpoint (n : ℕ) : (F.point (n : ℤ) 0 : ℂ) = g (n + 1) := by
    change zeroExtend g ((1 : ℤ) * n + 1) = _
    rw [one_mul, zeroExtend_positive _ _ (by omega)]
    simp
  refine ⟨⟨F, rfl, rfl, rfl, fun n hn => (hpoint n).trans (heq n hn).symm⟩, ?_⟩
  let Φ : C(Fin 1 → ↥K, ℂ) :=
    ⟨fun z => (z 0 : ℂ), continuous_subtype_val.comp (continuous_apply 0)⟩
  intro hp
  have hlim := hp 1 F (fun _ => by change (1 : ℤ) ≠ 0; decide) Φ
  have he : (fun N : ℕ =>
      (∑ n ∈ LocalUniformity.initialSegment N, u n * Φ (F.point (n : ℤ))) / (N : ℂ))
        =ᶠ[atTop] (fun _ => 1) := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hs (n : ℕ) (hn : n ∈ LocalUniformity.initialSegment N) :
        u n * Φ (F.point (n : ℤ)) = 1 := by
      have hn' : 0 < n := (Finset.mem_Icc.mp hn).1
      change u n * (F.point (n : ℤ) 0 : ℂ) = 1
      rw [hpoint]
      exact hu n hn'
    rw [Finset.sum_congr rfl hs]
    simp [LocalUniformity.initialSegment, Nat.card_Icc,
      show (N : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega)]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (hlim.congr' he))

theorem counterexample : counterexampleStatement := by
  obtain ⟨x, h₂, h₃, h₇, hx⟩ := exists_random_signs
  let g (n : ℕ) : ℂ := randomSign n x
  let u (n : ℕ) : ℂ := g (n + 1)
  obtain ⟨hm, hp, hs⟩ := RandomCorrelation.extension (fun p => binaryDigit p x)
  have hg : Signs g := by
    intro n hn
    rcases hs n hn with hn' | hn' <;> simp [g, RandomCorrelationSpec.randomSign, hn']
  have hg₂ : g 2 = 1 := by
    simp [g, RandomCorrelationSpec.randomSign, hp 2 (by decide), h₂,
      RandomCorrelationSpec.signValue]
  have hg₃ : g 3 = 1 := by
    simp [g, RandomCorrelationSpec.randomSign, hp 3 (by decide), h₃,
      RandomCorrelationSpec.signValue]
  have hg₇ : g 7 = -1 := by
    simp [g, RandomCorrelationSpec.randomSign, hp 7 (by decide), h₇,
      RandomCorrelationSpec.signValue]
  have hgn := real_sign_cancellation x hm hx
  have hun : NatShiftCancellation u := by
    intro k h hh
    have hi : Function.Injective (fun i => h i + 1) := fun _ _ hij => hh (Nat.add_right_cancel hij)
    simpa only [u, Nat.add_assoc] using hgn k (fun i => h i + 1) hi
  have hu : Signs u := fun n _ => hg (n + 1) (by omega)
  have huc := signed_cancellation hun
  have hU := b_to_u u (signs_oneBounded hu) (balanced_of_signs hu huc)
  have hC := DyadicWindows.ordinaryImpliesLogarithmic u (signs_oneBounded hu) hU
  have hne : u 2 * u 3 ≠ u 6 := by
    change g 3 * g (2 * 2) ≠ g 7
    have hmul : g (2 * 2) = g 2 * g 2 := hm.2 2 2 (by decide) (by decide)
    rw [hg₃, hmul, hg₂, hg₇]
    norm_num
  have hnot : ¬ Multiplicative u := by
    intro h
    exact hne (h.2 2 3 (by decide) (by decide) (by decide)).symm
  have hone (n : ℕ) (_ : 0 < n) : u n * g (n + 1) = 1 := by
    dsimp [u]
    rcases hg (n + 1) (by omega) with hh | hh <;> simp [hh]
  exact ⟨g, u, hm, hg, signed_cancellation hgn, hg₂, hg₃, hg₇, fun _ _ => rfl,
    hu, huc, hU, hC, hne, hnot, hone,
    prediction_counterexample (signs_oneBounded hg) hm (fun _ _ => rfl) hone⟩

end

end OrdinaryV89.Nonmultiplicative
