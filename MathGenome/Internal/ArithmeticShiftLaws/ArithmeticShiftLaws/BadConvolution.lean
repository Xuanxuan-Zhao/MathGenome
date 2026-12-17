import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BadConvolution
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.OddBits
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Erasure
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.WindowConvergence
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology BigOperators
open ShiftLimits.ProcessSpec
open ArithmeticShiftLaws.ErasureSufficesSpecs

namespace ArithmeticShiftLaws

noncomputable section

abbrev letter := BadConvolutionSpec.letter
abbrev pairCode := BadConvolutionSpec.pairCode
abbrev pairRow := BadConvolutionSpec.pairRow
abbrev filterKernel := BadConvolutionSpec.filterKernel
abbrev convolutionRow := BadConvolutionSpec.convolutionRow
abbrev convolutionCode := BadConvolutionSpec.convolutionCode
abbrev fairBit := BadConvolutionSpec.fairBit
abbrev bitLaw := BadConvolutionSpec.bitLaw
abbrev markedBitLaw := BadConvolutionSpec.markedBitLaw
abbrev pairLaw := BadConvolutionSpec.pairLaw
abbrev convolutionLaw := BadConvolutionSpec.convolutionLaw

open OddBitsSpec (HasFairWords ordinaryStart parityStart)
open BadConvolutionSpec (evenAt PairGeneratesBitSystem KernelMultiplicative ConvolutionValues
  ConvolutionRecovery)

private def lowBit (a : Fin 4) : Bool := decide (a.val % 2 = 1)
private def highBit (a : Fin 4) : Bool := decide (2 ≤ a.val)

@[simp] private theorem low_letter (a b : Bool) : lowBit (letter a b) = a := by
  cases a <;> cases b <;> decide
@[simp] private theorem high_letter (a b : Bool) : highBit (letter a b) = b := by
  cases a <;> cases b <;> decide

private theorem measurable_pairCode : Measurable pairCode :=
  measurable_pi_iff.mpr fun j => by
    exact (measurable_of_finite (Function.uncurry letter)).comp
      ((measurable_pi_apply (j + 1) : Measurable (fun x : Path Bool => x (j + 1))).prodMk
        (measurable_pi_apply j))

private theorem measurable_convolutionCode : Measurable convolutionCode :=
  measurable_pi_iff.mpr fun j => by
    exact (measurable_of_finite (fun q : Bool × Bool × Bool =>
      letter q.2.1 (evenAt q.1 j && q.2.2))).comp
      (measurable_fst.prodMk (((measurable_pi_apply (X := fun _ : ℤ => Bool) j).comp measurable_snd).prodMk
        ((measurable_pi_apply (j - 2)).comp measurable_snd)))

theorem pairGeneratesBitSystem : PairGeneratesBitSystem := by
  refine ⟨fun y j => highBit (y j), measurable_pairCode,
    measurable_pi_iff.mpr (fun j => (measurable_of_finite highBit).comp (measurable_pi_apply j)),
    ?_, ?_, ?_⟩
  · intro x
    funext j
    exact high_letter _ _
  · intro x
    funext j
    rfl
  · intro y
    rfl

private theorem filter_formula (n : ℕ) :
    filterKernel n = if n = 1 then 1 else if n = 2 then 2 else 0 := by
  by_cases h : n = 1
  · subst n
    decide
  · by_cases h₂ : n = 2 <;> simp [BadConvolutionSpec.filterKernel, CoreSpec.pointMass, h, h₂]

theorem kernelMultiplicative : KernelMultiplicative := by
  refine ⟨by decide, ?_⟩
  intro m n hm hn hc
  by_cases h₁ : m = 1
  · subst m
    simp [filter_formula]
  by_cases h₂ : n = 1
  · subst n
    simp [filter_formula]
  have hmn : 4 ≤ m * n := Nat.mul_le_mul (by omega : 2 ≤ m) (by omega : 2 ≤ n)
  have hcop : ¬ (m = 2 ∧ n = 2) := by
    rintro ⟨rfl, rfl⟩
    exact (by decide : ¬ Nat.Coprime 2 2) hc
  simp only [filter_formula, h₁, h₂, show m * n ≠ 1 by omega,
    show m * n ≠ 2 by omega, ite_false]
  rcases not_and_or.mp hcop with hm' | hn'
  · simp [hm']
  · simp [hn']

theorem convolutionValues : ConvolutionValues := by
  classical
  intro b n hn
  have hmem (d : ℕ) : d ∈ n.divisors ↔ d ∣ n := by simp [Nat.mem_divisors, hn.ne']
  have hsum : CoreSpec.dirichletConvolution filterKernel (fun k => (b k).toNat) n =
      (b n).toNat + (if 2 ∣ n then 2 * (b (n / 2)).toNat else 0) := by
    unfold CoreSpec.dirichletConvolution
    simp [BadConvolutionSpec.filterKernel, CoreSpec.pointMass, add_mul,
      Finset.sum_add_distrib, ite_mul, mul_ite, hmem]
  change (Fin.ofNat 4 _).val = _ ∧ Fin.ofNat 4 _ = _
  rw [hsum]
  generalize b n = a
  generalize b (n / 2) = c
  by_cases h : 2 ∣ n <;> cases a <;> cases c <;>
    simp [h] <;> decide

open private fair_coin_singleton from MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.OddBits

private theorem fairBit_singleton (b : Bool) : (fairBit : Measure Bool) {b} = 1 / 2 := by
  exact fair_coin_singleton b

private theorem bitLaw_word {ι : Type*} [Fintype ι] (f : ι → ℤ)
    (hf : Function.Injective f) (w : ι → Bool) :
    (bitLaw : Measure (Path Bool)) {x | ∀ i, x (f i) = w i} =
      (1 / 2 : ℝ≥0∞) ^ Fintype.card ι := by
  classical
  let s : Finset ℤ := Finset.univ.image f
  let t (a : ℤ) : Set Bool := {b | ∀ i, f i = a → b = w i}
  have hs : {x : Path Bool | ∀ i, x (f i) = w i} = (s : Set ℤ).pi t := by
    ext x
    constructor
    · intro h a _ i hi
      simpa [← hi] using h i
    · intro h i
      exact h (f i) (by simp [s]) i rfl
  change Measure.infinitePi (fun _ : ℤ => (fairBit : Measure Bool)) _ = _
  rw [hs, Measure.infinitePi_pi _ (fun _ _ => Set.toFinite _ |>.measurableSet)]
  rw [Finset.prod_congr rfl (g := fun _ => (1 / 2 : ℝ≥0∞)), Finset.prod_const,
    Finset.card_image_of_injective _ hf, Finset.card_univ]
  intro a ha
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
  have he : t (f i) = {w i} := by
    ext b
    exact ⟨fun h => h i rfl, fun h j hj => hf hj ▸ h⟩
  rw [he, fairBit_singleton]

open private stationary_map from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy

private theorem stationary_pairLaw : Stationary pairLaw := by
  exact stationary_map (ShiftLimits.stationary_iid fairBit) measurable_pairCode
    (Eventually.of_forall (fun _ => rfl))

private theorem fairBit_flip : MeasurePreserving Bool.not (fairBit : Measure Bool) fairBit := by
  refine ⟨measurable_of_finite _, ?_⟩
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have h : Bool.not ⁻¹' ({b} : Set Bool) = {!b} := by
    ext a
    cases a <;> cases b <;> simp
  rw [h, fairBit_singleton, fairBit_singleton]

private theorem stationary_convolutionLaw : Stationary convolutionLaw := by
  let T (p : Bool × Path Bool) : Bool × Path Bool := (!p.1, shift p.2)
  have hshift := (ShiftLimits.stationary_iff_measurePreserving bitLaw).mp
    (ShiftLimits.stationary_iid fairBit)
  have hT : MeasurePreserving T (markedBitLaw : Measure (Bool × Path Bool)) markedBitLaw := by
    refine ⟨(measurable_of_finite Bool.not).comp measurable_fst |>.prodMk
      (hshift.measurable.comp measurable_snd), ?_⟩
    change Measure.map (Prod.map Bool.not shift) ((fairBit : Measure Bool).prod (bitLaw : Measure (Path Bool))) = _
    rw [← Measure.map_prod_map _ _ fairBit_flip.measurable hshift.measurable,
      fairBit_flip.map_eq, hshift.map_eq]
    rfl
  have he : shift ∘ convolutionCode = convolutionCode ∘ T := by
    funext p j
    have hj : (j + 1) % 2 = 0 ↔ j % 2 ≠ 0 := by omega
    have hpar : evenAt p.1 (j + 1) = evenAt (!p.1) j := by
      by_cases h : j % 2 = 0 <;> simp [evenAt, hj, h]
    have hidx : j + 1 - 2 = j - 2 + 1 := by omega
    simp [shift, BadConvolutionSpec.convolutionCode, T, hpar, hidx]
  apply Subtype.ext
  change Measure.map shift (Measure.map convolutionCode (markedBitLaw : Measure (Bool × Path Bool))) =
    Measure.map convolutionCode (markedBitLaw : Measure (Bool × Path Bool))
  rw [Measure.map_map ShiftLimits.measurable_shift measurable_convolutionCode, he,
    ← Measure.map_map measurable_convolutionCode hT.measurable, hT.map_eq]

private theorem ae_even_past_bit :
    ∀ᵐ x ∂(bitLaw : Measure (Path Bool)), ∃ k : ℕ, x (-2 * ((k : ℤ) + 2)) = true := by
  rw [ae_iff]
  apply le_antisymm _ bot_le
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := 1 / 2) (by norm_num)) (fun k => ?_)
  have hm := bitLaw_word (fun i : Fin k => -2 * ((i.val : ℤ) + 2))
    (by intro a b hab; apply Fin.ext; dsimp at hab; omega) (fun _ => false)
  rw [Fintype.card_fin] at hm
  rw [← hm]
  apply measure_mono
  intro x hx i
  change ¬ (∃ k : ℕ, x (-2 * ((k : ℤ) + 2)) = true) at hx
  have h := fun ht => hx ⟨i.val, ht⟩
  cases hi : x (-2 * ((i.val : ℤ) + 2)) <;> simp_all

private def pastParity (y : Set.Iio (0 : ℤ) → Fin 4) : Bool := by
  classical
  exact decide (∃ k : ℕ, highBit (y ⟨-2 * ((k : ℤ) + 1), by change -2 * ((k : ℤ) + 1) < 0; omega⟩) = true)

private theorem measurable_pastParity : Measurable pastParity := by
  classical
  have h : pastParity ⁻¹' ({true} : Set Bool) =
      ⋃ k : ℕ, (fun y : Set.Iio (0 : ℤ) → Fin 4 =>
        highBit (y ⟨-2 * ((k : ℤ) + 1), by change -2 * ((k : ℤ) + 1) < 0; omega⟩)) ⁻¹' {true} := by
    ext y
    simp [pastParity]
  have hm : MeasurableSet (pastParity ⁻¹' ({true} : Set Bool)) := by
    rw [h]
    apply MeasurableSet.iUnion
    intro k
    let j : Set.Iio (0 : ℤ) := ⟨-2 * ((k : ℤ) + 1), by change -2 * ((k : ℤ) + 1) < 0; omega⟩
    exact ((measurable_of_finite highBit).comp (measurable_pi_apply j)) (.singleton _)
  apply measurable_to_countable'
  intro b
  cases b
  · convert hm.compl using 1
    ext y
    cases h : pastParity y <;> simp [h]
  · exact hm

private theorem pastParity_ae :
    ∀ᵐ p ∂(markedBitLaw : Measure (Bool × Path Bool)),
      pastParity (restrictSites (Set.Iio 0) (convolutionCode p)) = p.1 := by
  classical
  have hspec : MeasurePreserving Prod.snd (markedBitLaw : Measure (Bool × Path Bool))
      (bitLaw : Measure (Path Bool)) := by
    exact measurePreserving_snd
  filter_upwards [hspec.quasiMeasurePreserving.ae ae_even_past_bit] with p hp
  change (∃ k : ℕ, p.2 (-2 * ((k : ℤ) + 2)) = true) at hp
  have he (k : ℕ) : (-2 * ((k : ℤ) + 1)) % 2 = 0 := by omega
  have hi (k : ℕ) : -2 * ((k : ℤ) + 1) - 2 = -2 * ((k : ℤ) + 2) := by omega
  rcases p with ⟨r, x⟩
  have hletter (k : ℕ) :
      highBit (convolutionCode (r, x) (-2 * ((k : ℤ) + 1))) =
        (r && x (-2 * ((k : ℤ) + 2))) := by
    simp only [BadConvolutionSpec.convolutionCode, high_letter, evenAt, he, ite_true, hi]
  cases r
  · unfold pastParity
    apply decide_eq_false
    rintro ⟨k, hk⟩
    change highBit (convolutionCode (false, x) (-2 * ((k : ℤ) + 1))) = true at hk
    rw [hletter] at hk
    contradiction
  · unfold pastParity
    apply decide_eq_true
    obtain ⟨k, hk⟩ := hp
    refine ⟨k, ?_⟩
    change highBit (convolutionCode (true, x) (-2 * ((k : ℤ) + 1))) = true
    rw [hletter]
    exact hk

private theorem convolution_odd_branch (x y : Path Bool) (h : ∀ j ≠ 0, x j = y j)
    (j : ℤ) (hj : j ≠ 0) :
    convolutionCode (false, x) j = convolutionCode (false, y) j := by
  simp only [BadConvolutionSpec.convolutionCode]
  rw [h j hj]
  by_cases hj' : j - 2 = 0
  · have he : j = 2 := by omega
    simp [he, evenAt]
  · rw [h _ hj']

theorem convolutionRecovery : ConvolutionRecovery := by
  refine ⟨pastParity, measurable_pastParity, pastParity_ae,
    ⟨lowBit, measurable_of_finite _, fun p j => low_letter _ _⟩,
    ⟨highBit, measurable_of_finite _, ?_⟩, ?_⟩
  · intro x
    simp [BadConvolutionSpec.convolutionCode, evenAt]
  · exact convolution_odd_branch

open private conditionalEntropy_pullback posterior_of_setLIntegral from
  MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.KernelEntropy
open OrdinaryV89.ApEntropyDefsSpec (conditionalLaw entropy)
open ShiftLimits.EntropySpec (conditionalEntropyBits)

private def flipBit (i : ℤ) (x : Path Bool) : Path Bool :=
  fun j => if j = i then !x j else x j

private theorem measurable_flipBit (i : ℤ) : Measurable (flipBit i) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases h : j = i
  · have hm : Measurable (fun x : Path Bool => !x j) :=
      (measurable_of_finite Bool.not).comp (measurable_pi_apply j)
    simpa [flipBit, h] using hm
  · simpa [flipBit, h] using (measurable_pi_apply (X := fun _ : ℤ => Bool) j)

private theorem preserving_flipBit (i : ℤ) :
    MeasurePreserving (flipBit i) (bitLaw : Measure (Path Bool)) bitLaw := by
  refine ⟨measurable_flipBit i, ?_⟩
  have he : flipBit i =
      (fun x : Path Bool => fun j => (if j = i then Bool.not else id) (x j)) := by
    funext x j
    by_cases h : j = i <;> simp [flipBit, h]
  rw [he]
  change Measure.map _ (Measure.infinitePi (fun _ : ℤ => (fairBit : Measure Bool))) =
    Measure.infinitePi _
  rw [Measure.infinitePi_map_pi _ (fun _ => measurable_of_finite _)]
  congr 1
  funext j
  split_ifs
  · exact fairBit_flip.map_eq
  · exact Measure.map_id

private def markedFlip (always : Bool) (p : Bool × Path Bool) : Bool × Path Bool :=
  (p.1, if always || !p.1 then flipBit 0 p.2 else p.2)

private theorem preserving_markedFlip (always : Bool) :
    MeasurePreserving (markedFlip always) (markedBitLaw : Measure (Bool × Path Bool))
      markedBitLaw := by
  have hf (r : Bool) : MeasurePreserving
      (fun x : Path Bool => if always || !r then flipBit 0 x else x)
      (bitLaw : Measure (Path Bool)) bitLaw := by
    split_ifs
    · exact preserving_flipBit 0
    · exact MeasurePreserving.id _
  have hm : Measurable (markedFlip always) := by
    apply measurable_from_prod_countable_right
    intro r
    exact measurable_const.prodMk (hf r).measurable
  refine ⟨hm, ?_⟩
  ext s hs
  change (Measure.map (markedFlip always) ((fairBit : Measure Bool).prod
    (bitLaw : Measure (Path Bool)))) s = _
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  change _ = ((fairBit : Measure Bool).prod (bitLaw : Measure (Path Bool))) s
  rw [Measure.prod_apply hs]
  congr 1
  funext r
  conv_rhs => rw [← (hf r).map_eq, Measure.map_apply (hf r).measurable (measurable_prodMk_left hs)]
  rfl

private def twoPointMass (a b z : Fin 4) : ℝ≥0∞ :=
  (if a = z then 1 / 2 else 0) + (if b = z then 1 / 2 else 0)

private theorem half_add_half_ennreal : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
  rw [← mul_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private theorem twoPointEntropy (a b : Fin 4) :
    entropy (fun z => (twoPointMass a b z).toReal) =
      if a = b then 0 else ENNReal.ofReal (Real.log 2) := by
  have h : (2 : ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hlog : 0 ≤ Real.log 2 / 2 := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hhalf : Real.log (1 / 2) * (-1 / 2) = Real.log 2 / 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one]
    ring
  have hsum : ENNReal.ofReal (Real.log 2 / 2) * 2 = ENNReal.ofReal (Real.log 2) := by
    rw [mul_two, ← ENNReal.ofReal_add hlog hlog, add_halves]
  fin_cases a <;> fin_cases b <;>
    norm_num [entropy, tsum_fintype, Fin.sum_univ_succ, twoPointMass, Real.negMulLog] <;>
    simp [h, hhalf, hsum, ← add_mul, half_add_half_ennreal]

private theorem entropy_by_flip {Ω Y : Type*} [m : MeasurableSpace Ω] [MeasurableSpace Y]
    (P : ProbabilityMeasure Ω) (o : Ω → Y) (ho : Measurable o) (X : Ω → Fin 4)
    (hX : Measurable X) (T : Ω → Ω) (hT : MeasurePreserving T (P : Measure Ω) P)
    (hobs : o ∘ T = o) (a b : Y → Fin 4) (ha : Measurable a) (hb : Measurable b)
    (hread : ∀ᵐ x ∂(P : Measure Ω),
      twoPointMass (a (o x)) (b (o x)) = twoPointMass (X x) (X (T x))) :
    conditionalEntropyBits (P : Measure Ω) (MeasurableSpace.comap o inferInstance) X =
      (P : Measure Ω).real {x | X x ≠ X (T x)} := by
  let G := MeasurableSpace.comap o ‹MeasurableSpace Y›
  letI : MeasurableSpace Ω := m
  let q (x : Ω) := twoPointMass (a (o x)) (b (o x))
  have hq (z : Fin 4) : Measurable[G] (fun x => q x z) :=
    (measurable_of_finite (fun v : Fin 4 × Fin 4 => twoPointMass v.1 v.2 z)).comp
      ((ha.prodMk hb).comp (comap_measurable o))
  have hp := posterior_of_setLIntegral (m := m) (G := G) (P := (P : Measure Ω)) ho.comap_le hX hq (by
    intro z s hs
    have hs₀ : MeasurableSet s := ho.comap_le s hs
    obtain ⟨v, hv, rfl⟩ := hs
    let A := o ⁻¹' v ∩ X ⁻¹' {z}
    have hA : MeasurableSet A := (ho hv).inter (hX (.singleton _))
    have hA' : MeasurableSet (T ⁻¹' A) := hT.measurable hA
    have hpre : (P : Measure Ω) (T ⁻¹' A) = (P : Measure Ω) A := by
      rw [← Measure.map_apply hT.measurable hA, hT.map_eq]
    calc
      (∫⁻ x in o ⁻¹' v, q x z ∂(P : Measure Ω)) =
          ∫⁻ x, A.indicator (fun _ => 1 / 2) x +
            (T ⁻¹' A).indicator (fun _ => 1 / 2) x ∂(P : Measure Ω) := by
        rw [← lintegral_indicator (ho hv)]
        apply lintegral_congr_ae
        filter_upwards [hread] with x hx
        simp only [Set.indicator]
        rw [show q x z = twoPointMass (X x) (X (T x)) z from congrFun hx z]
        have he : o (T x) = o x := congrFun hobs x
        by_cases hvx : o x ∈ v <;> by_cases hx₀ : X x = z <;>
          by_cases hx₁ : X (T x) = z <;>
          simp [A, twoPointMass, hvx, hx₀, hx₁, he]
      _ = (P : Measure Ω) A := by
        rw [lintegral_add_left (measurable_const.indicator hA), lintegral_indicator hA,
          lintegral_indicator hA', lintegral_const, lintegral_const,
          Measure.restrict_apply_univ, Measure.restrict_apply_univ, hpre, ← add_mul]
        rw [one_div, half_add_half_ennreal, one_mul])
  change (∫⁻ x, entropy (conditionalLaw (P : Measure Ω) G X x) ∂(P : Measure Ω)).toReal /
    Real.log 2 = _
  have hD : MeasurableSet {x | X x ≠ X (T x)} :=
    (measurableSet_eq_fun hX (hX.comp hT.measurable)).compl
  have he : (fun x => entropy (conditionalLaw (P : Measure Ω) G X x)) =ᵐ[(P : Measure Ω)]
      ({x | X x ≠ X (T x)} : Set Ω).indicator (fun _ => ENNReal.ofReal (Real.log 2)) := by
    filter_upwards [hp, hread] with x hx hr
    rw [hx, show q x = twoPointMass (X x) (X (T x)) from hr, twoPointEntropy]
    by_cases h : X x = X (T x) <;> simp [h]
  rw [lintegral_congr_ae he, lintegral_indicator hD, lintegral_const,
    Measure.restrict_apply_univ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.log_nonneg (by norm_num))]
  rw [measureReal_def]
  field_simp [Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0 : ℝ) < 2) (by norm_num)]

private theorem entropy_path_by_flip {Ω : Type*} [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (F : Ω → Path (Fin 4)) (hF : Measurable F)
    (J : Set ℤ) (T : Ω → Ω) (hT : MeasurePreserving T (P : Measure Ω) P)
    (hobs : (restrictSites J ∘ F) ∘ T = restrictSites J ∘ F)
    (a b : (J → Fin 4) → Fin 4) (ha : Measurable a) (hb : Measurable b)
    (hread : ∀ᵐ x ∂(P : Measure Ω),
      twoPointMass (a (restrictSites J (F x))) (b (restrictSites J (F x))) =
        twoPointMass (F x 0) (F (T x) 0)) :
    conditionalEntropyBits ((P.map F : ProcessLaw (Fin 4)) : Measure (Path (Fin 4)))
      (siteField J) (fun x => x 0) = (P : Measure Ω).real {x | F x 0 ≠ F (T x) 0} := by
  have hR : Measurable (restrictSites (A := Fin 4) J) :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply j.val
  have hmap : MeasurePreserving F (P : Measure Ω)
      ((P.map F : ProcessLaw (Fin 4)) : Measure (Path (Fin 4))) :=
    ⟨hF, (ProbabilityMeasure.toMeasure_map P).symm⟩
  unfold siteField
  rw [← conditionalEntropy_pullback hmap hR.comap_le (measurable_pi_apply 0)]
  change conditionalEntropyBits (P : Measure Ω)
    ((MeasurableSpace.comap (restrictSites J) inferInstance).comap F) _ = _
  rw [MeasurableSpace.comap_comp]
  exact entropy_by_flip P _ (hR.comp hF) _ ((measurable_pi_apply 0).comp hF) T hT
    hobs a b ha hb hread

private theorem twoPointMass_swap (a b : Fin 4) : twoPointMass a b = twoPointMass b a := by
  funext z
  exact add_comm _ _

private theorem pair_prediction : BadConvolutionSpec.prediction pairLaw = 1 := by
  let a (r : Set.Iio (0 : ℤ) → Fin 4) := letter false (lowBit (r ⟨-1, by decide⟩))
  let b (r : Set.Iio (0 : ℤ) → Fin 4) := letter true (lowBit (r ⟨-1, by decide⟩))
  have ha : Measurable a := (measurable_of_finite (fun z : Fin 4 => letter false (lowBit z))).comp
    (measurable_pi_apply (⟨-1, by decide⟩ : Set.Iio (0 : ℤ)))
  have hb : Measurable b := (measurable_of_finite (fun z : Fin 4 => letter true (lowBit z))).comp
    (measurable_pi_apply (⟨-1, by decide⟩ : Set.Iio (0 : ℤ)))
  change conditionalEntropyBits ((bitLaw.map pairCode : ProcessLaw (Fin 4)) :
    Measure (Path (Fin 4))) (siteField (Set.Iio 0)) (fun x => x 0) = 1
  rw [entropy_path_by_flip bitLaw pairCode measurable_pairCode
    (Set.Iio 0) (flipBit 1) (preserving_flipBit 1) _ a b ha hb]
  · rw [show {x | pairCode x 0 ≠ pairCode (flipBit 1 x) 0} = Set.univ by
      ext x
      simpa [BadConvolutionSpec.pairCode, flipBit] using
        (show letter (x 1) (x 0) ≠ letter (!x 1) (x 0) by
          intro h
          have := congrArg lowBit h
          cases hx : x 1 <;> simp [hx] at this)]
    simp
  · apply Eventually.of_forall
    intro x
    cases hx : x 1 <;>
      simp [a, b, restrictSites, BadConvolutionSpec.pairCode, flipBit, hx, twoPointMass_swap]
  · funext x j
    have hj : (j : ℤ) < 0 := j.property
    simp [restrictSites, BadConvolutionSpec.pairCode, flipBit,
      show (j : ℤ) + 1 ≠ 1 by omega, show (j : ℤ) ≠ 1 by omega]

private theorem pair_erasure : BadConvolutionSpec.erasure pairLaw = 0 := by
  let a (r : ({0}ᶜ : Set ℤ) → Fin 4) :=
    letter (highBit (r ⟨1, by decide⟩)) (lowBit (r ⟨-1, by decide⟩))
  have ha : Measurable a := by
    let j : ({0}ᶜ : Set ℤ) := ⟨1, by decide⟩
    let i : ({0}ᶜ : Set ℤ) := ⟨-1, by decide⟩
    exact (measurable_of_finite (fun z : Fin 4 × Fin 4 =>
      letter (highBit z.1) (lowBit z.2))).comp
      ((measurable_pi_apply (X := fun _ : ({0}ᶜ : Set ℤ) => Fin 4) j).prodMk
        (measurable_pi_apply i))
  change conditionalEntropyBits ((bitLaw.map pairCode : ProcessLaw (Fin 4)) :
    Measure (Path (Fin 4))) (siteField ({0}ᶜ)) (fun x => x 0) = 0
  rw [entropy_path_by_flip bitLaw pairCode measurable_pairCode
    ({0}ᶜ) id (MeasurePreserving.id _) rfl a a ha ha]
  · simp
  · exact Eventually.of_forall fun x => by simp [a, restrictSites, BadConvolutionSpec.pairCode]

theorem pairEntropies : BadConvolutionSpec.PairEntropies :=
  ⟨stationary_pairLaw, pair_prediction, pair_erasure⟩

private def conditioningSites (past : Bool) : Set ℤ :=
  if past then Set.Iio 0 else {0}ᶜ

private theorem past_subset_conditioning (past : Bool) :
    Set.Iio (0 : ℤ) ⊆ conditioningSites past := by
  cases past
  · intro j hj
    exact (ne_of_lt hj : j ≠ 0)
  · exact Set.Subset.rfl

private def pastFrom {J : Set ℤ} (h : Set.Iio (0 : ℤ) ⊆ J)
    (v : J → Fin 4) (j : Set.Iio (0 : ℤ)) : Fin 4 :=
  v ⟨j.val, h j.property⟩

private theorem measurable_pastFrom {J : Set ℤ} (h : Set.Iio (0 : ℤ) ⊆ J) :
    Measurable (pastFrom h) :=
  measurable_pi_iff.mpr fun j => measurable_pi_apply (⟨j.val, h j.property⟩ : J)

private def decodedFiltered (past : Bool) (fallback : Bool)
    (v : conditioningSites past → Fin 4) : Fin 4 :=
  let r := pastParity (pastFrom (past_subset_conditioning past) v)
  let hi := r && lowBit (v ⟨-2, past_subset_conditioning past (by decide)⟩)
  let lo := if h : past = false ∧ r = true then
    highBit (v ⟨2, by simp [conditioningSites, h.1]⟩)
    else fallback
  letter lo hi

private theorem measurable_decodedFiltered (past fallback : Bool) :
    Measurable (decodedFiltered past fallback) := by
  have hr := measurable_pastParity.comp (measurable_pastFrom (past_subset_conditioning past))
  let j : conditioningSites past := ⟨-2, past_subset_conditioning past (by decide)⟩
  have hh : Measurable (fun v : conditioningSites past → Fin 4 => lowBit (v j)) :=
    (measurable_of_finite lowBit).comp (measurable_pi_apply j)
  cases past
  · let i : conditioningSites false := ⟨2, by simp [conditioningSites]⟩
    have hm : Measurable (fun v : conditioningSites false → Fin 4 => highBit (v i)) :=
      (measurable_of_finite highBit).comp (measurable_pi_apply i)
    have hmeas := (measurable_of_finite (fun p : Bool × Bool × Bool =>
      letter (if p.1 then p.2.1 else fallback) (p.1 && p.2.2))).comp
      (hr.prodMk (hm.prodMk hh))
    convert hmeas using 1
    funext v
    by_cases hp : pastParity (pastFrom (past_subset_conditioning false) v) = true <;>
      simp [decodedFiltered, Function.comp_def, i, j, hp]
  · exact (measurable_of_finite (fun p : Bool × Bool => letter fallback (p.1 && p.2))).comp
      (hr.prodMk hh)

private theorem convolution_entropy (past : Bool) :
    conditionalEntropyBits (convolutionLaw : Measure (Path (Fin 4)))
      (siteField (conditioningSites past)) (fun x => x 0) =
        if past then 1 else 1 / 2 := by
  let a := decodedFiltered past false
  let b := decodedFiltered past true
  rw [show convolutionLaw = markedBitLaw.map convolutionCode from rfl,
    entropy_path_by_flip markedBitLaw convolutionCode measurable_convolutionCode
      (conditioningSites past) (markedFlip past) (preserving_markedFlip past) _
      a b (measurable_decodedFiltered _ _) (measurable_decodedFiltered _ _)]
  · have he : {p | convolutionCode p 0 ≠ convolutionCode (markedFlip past p) 0} =
        {p : Bool × Path Bool | (past || !p.1) = true} := by
      ext p
      by_cases h : (past || !p.1) = true
      · simp only [Set.mem_ofPred_eq, h, iff_true]
        intro he
        have hl := congrArg lowBit he
        simp [BadConvolutionSpec.convolutionCode, markedFlip, h, flipBit] at hl
      · simp only [Set.mem_ofPred_eq]
        rw [show markedFlip past p = p by
          unfold markedFlip
          rw [ite_eq_right h]]
        simp [h]
    rw [he]
    cases past
    · change ((fairBit : Measure Bool).prod (bitLaw : Measure (Path Bool))).real
        {p | (false || !p.1) = true} = _
      rw [show {p : Bool × Path Bool | (false || !p.1) = true} =
        ({false} : Set Bool) ×ˢ (Set.univ : Set (Path Bool)) by
          ext p; cases p.1 <;> simp_all]
      simp [measureReal_def, Measure.prod_prod, fairBit_singleton]
    · simp
  · filter_upwards [pastParity_ae] with p hp
    have hp' : pastParity (pastFrom (past_subset_conditioning past)
        (restrictSites (conditioningSites past) (convolutionCode p))) = p.1 := hp
    rcases p with ⟨r, x⟩
    cases past <;> cases r <;> cases h0 : x 0 <;>
      simp [a, b, decodedFiltered, hp', restrictSites, BadConvolutionSpec.convolutionCode,
        evenAt, markedFlip, flipBit, h0, twoPointMass_swap]
  · funext p j
    rcases p with ⟨r, x⟩
    cases past
    · have hj : (j : ℤ) ≠ 0 := j.property
      cases r
      · exact ((convolution_odd_branch x (flipBit 0 x)
          (fun i hi => by simp [flipBit, hi]) j.val hj)).symm
      · rfl
    · have hj : (j : ℤ) < 0 := j.property
      simp [restrictSites, BadConvolutionSpec.convolutionCode, markedFlip, flipBit,
        show (j : ℤ) ≠ 0 by omega, show (j : ℤ) - 2 ≠ 0 by omega]

theorem convolutionEntropies : BadConvolutionSpec.ConvolutionEntropies :=
  ⟨stationary_convolutionLaw, convolution_entropy true, convolution_entropy false⟩

open private integral_uniformPrefix_eq_sum from
  MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits

private def prefixMean (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ i ∈ Finset.range N, f (i + 1)) / N

private theorem prefixMean_unshift (f : ℕ → ℝ) (d : ℕ) {L : ℝ}
    (h : Tendsto (prefixMean (fun n => f (n + d))) atTop (𝓝 L)) :
    Tendsto (prefixMean f) atTop (𝓝 L) := by
  apply (tendsto_add_atTop_iff_nat d).mp
  let C := ∑ i ∈ Finset.range d, f (i + 1)
  have hsum := (tendsto_add_atTop_iff_nat d).mpr
    (tendsto_const_div_atTop_nhds_zero_nat C)
  have hrat : Tendsto (fun N : ℕ => (N : ℝ) / (N + (d : ℝ))) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop _
  refine (show Tendsto _ atTop (𝓝 L) from by simpa using hsum.add (h.mul hrat)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [prefixMean, Nat.cast_add, C]
  rw [Nat.add_comm N d, Finset.sum_range_add]
  simp_rw [show ∀ i : ℕ, d + i + 1 = i + 1 + d by omega]
  rw [add_div]
  congr 1
  have hd : (N : ℝ) + d ≠ 0 := by positivity
  field_simp

private theorem integral_limit_of_frequencies {Ω V : Type*} [MeasurableSpace Ω]
    [MeasurableSpace V] [MeasurableSingletonClass V] [Fintype V] [DecidableEq V]
    (P : ProbabilityMeasure Ω) (q : Ω → V) (hq : Measurable q) (u : ℕ → V)
    (h : ∀ v, Tendsto (prefixMean (fun n => if u n = v then 1 else 0)) atTop
      (𝓝 ((P : Measure Ω).real (q ⁻¹' {v})))) (g : V → ℝ) :
    Tendsto (prefixMean (g ∘ u)) atTop (𝓝 (∫ x, g (q x) ∂(P : Measure Ω))) := by
  classical
  rw [← integral_map hq.aemeasurable (measurable_of_finite g).aestronglyMeasurable]
  have hi : Integrable g ((P : Measure Ω).map q) :=
    Integrable.of_finite
  rw [integral_fintype hi]
  simp only [measureReal_def, Measure.map_apply hq (measurableSet_singleton _), smul_eq_mul]
  have ht := tendsto_finsetSum Finset.univ (fun v _ => (h v).mul_const (g v))
  apply ht.congr
  intro N
  simp only [prefixMean, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [ite_mul]

private theorem fullShiftLimit_of_windows {E Ω : Type*} [MeasurableSpace E]
    [TopologicalSpace E] [PolishSpace E] [BorelSpace E] [MeasurableSpace Ω]
    (P : ProbabilityMeasure Ω) (F : Ω → Path E) (hF : Measurable F)
    (default : E) (row : ℕ → E)
    (h : ∀ H : Finset ℤ, ∀ g : BoundedContinuousFunction (H → E) ℝ,
      Tendsto (prefixMean (fun n =>
        g (finiteProjection H (shiftedRow (CoreSpec.signedExtension default row) n))))
        atTop (𝓝 (∫ x, g (finiteProjection H (F x)) ∂(P : Measure Ω)))) :
    BadConvolutionSpec.fullShiftLimit default row (P.map F) := by
  unfold BadConvolutionSpec.fullShiftLimit
  apply (ComplexShiftLimits.WindowConvergence.weakConverges_path_iff _ _).mpr
  intro H
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro g
  have hpr : Measurable (finiteProjection (E := E) H) := Finset.measurable_restrict H
  have hf : Measurable (shiftedRow (CoreSpec.signedExtension default row)) :=
    measurable_of_countable _
  simp only [finiteMarginal, ShiftLawSpec.ordinaryEmpiricalLaw, empiricalLaw,
    ProbabilityMeasure.toMeasure_map]
  let t (x : Path E) := g (finiteProjection H x)
  have ht : Measurable t := g.continuous.measurable.comp hpr
  have hmodel : (∫ y, g y ∂Measure.map (finiteProjection H) (Measure.map F (P : Measure Ω))) =
      ∫ x, g (finiteProjection H (F x)) ∂(P : Measure Ω) :=
    (integral_map hpr.aemeasurable g.continuous.aestronglyMeasurable).trans
      (integral_map hF.aemeasurable ht.aestronglyMeasurable)
  rw [hmodel]
  apply ((tendsto_add_atTop_iff_nat 1).mpr (h H g)).congr
  intro N
  let cutoff : ℕ+ := ⟨N + 1, Nat.succ_pos N⟩
  change prefixMean _ (N + 1) =
    ∫ y, g y ∂Measure.map (finiteProjection H)
      (Measure.map (shiftedRow (CoreSpec.signedExtension default row)) (uniformPrefix cutoff : Measure ℕ))
  exact ((integral_map hpr.aemeasurable g.continuous.aestronglyMeasurable).trans
    ((integral_map hf.aemeasurable ht.aestronglyMeasurable).trans
      (integral_uniformPrefix_eq_sum cutoff _))).symm

private theorem choose_window (H : Finset ℤ) :
    ∃ d k : ℕ, ∀ j : H, 5 ≤ (d : ℤ) + j.val ∧ (d : ℤ) + j.val + 1 < (k : ℤ) := by
  let M := H.sup Int.natAbs
  refine ⟨M + 5, 2 * M + 7, ?_⟩
  intro j
  have hM : j.val.natAbs ≤ M := Finset.le_sup j.property
  omega

private def windowIndex {H : Finset ℤ} {d k : ℕ}
    (h : ∀ j : H, 5 ≤ (d : ℤ) + j.val ∧ (d : ℤ) + j.val + 1 < (k : ℤ))
    (j : H) (i : ℤ) (hi₀ : -2 ≤ i) (hi₁ : i ≤ 1) : Fin k :=
  ⟨((d : ℤ) + j.val + i).toNat, by obtain ⟨_, _⟩ := h j; omega⟩

private theorem windowIndex_spec {H : Finset ℤ} {d k : ℕ}
    (h : ∀ j : H, 5 ≤ (d : ℤ) + j.val ∧ (d : ℤ) + j.val + 1 < (k : ℤ))
    (j : H) (i : ℤ) (hi₀ : -2 ≤ i) (hi₁ : i ≤ 1) :
    ((windowIndex h j i hi₀ hi₁).val : ℤ) = (d : ℤ) + j.val + i := by
  change (((((d : ℤ) + j.val + i).toNat) : ℕ) : ℤ) = _
  obtain ⟨_, _⟩ := h j
  omega

private def sampleWord (b : ℕ → Bool) (k n : ℕ) : Fin k → Bool :=
  fun i => b (n + i.val)

private def modelWord (d k : ℕ) (x : Path Bool) : Fin k → Bool :=
  fun i => x ((i.val : ℤ) - d)

private theorem modelWord_measurable (d k : ℕ) : Measurable (modelWord d k) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply ((i.val : ℤ) - d)

private theorem prefix_words (b : ℕ → Bool) (h : HasFairWords b ordinaryStart) (d k : ℕ) :
    ∀ w, Tendsto (prefixMean (fun n => if sampleWord b k n = w then 1 else 0)) atTop
      (𝓝 ((bitLaw : Measure (Path Bool)).real (modelWord d k ⁻¹' {w}))) := by
  classical
  intro w
  rw [measureReal_def, show modelWord d k ⁻¹' {w} =
    {x | ∀ i : Fin k, x ((i.val : ℤ) - d) = w i} by
      ext x; simp [modelWord, funext_iff],
    bitLaw_word _ (by intro a c he; apply Fin.ext; dsimp at he; omega), Fintype.card_fin]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  apply (h k w).congr
  intro N
  simp only [prefixMean, OddBitsSpec.wordFrequency, OddBitsSpec.ordinaryStart,
    OddBitsSpec.wordIndicator, sampleWord, funext_iff]
  congr 1

private theorem plainShiftLimits (b : ℕ → Bool) (h : HasFairWords b ordinaryStart) :
    (∀ default, BadConvolutionSpec.fullShiftLimit default b bitLaw) ∧
    (∀ default, BadConvolutionSpec.fullShiftLimit default (pairRow b) pairLaw) := by
  constructor
  · intro default
    rw [show bitLaw = bitLaw.map id by apply Subtype.ext; exact Measure.map_id.symm]
    apply fullShiftLimit_of_windows bitLaw id measurable_id
    intro H g
    obtain ⟨d, k, hw⟩ := choose_window H
    let encode (w : Fin k → Bool) (j : H) := w (windowIndex hw j 0 (by decide) (by decide))
    have he := integral_limit_of_frequencies bitLaw (modelWord d k) (modelWord_measurable d k)
      (sampleWord b k) (prefix_words b h d k) (g ∘ encode)
    have hmodel (x : Path Bool) : encode (modelWord d k x) = finiteProjection H x := by
      funext j
      simp [encode, modelWord, finiteProjection, windowIndex_spec]
    simp only [Function.comp_apply, hmodel] at he
    apply prefixMean_unshift _ d
    apply he.congr
    intro N
    unfold prefixMean
    congr 1
    refine Finset.sum_congr rfl fun n _ => congrArg g ?_
    funext j
    have hp := (hw j).1
    have hidx := windowIndex_spec hw j 0 (by decide) (by decide)
    simp only [encode, sampleWord, finiteProjection, shiftedRow]
    rw [CoreSpec.signedExtension, ite_eq_left (by omega)]
    congr 1
    omega
  · intro default
    apply fullShiftLimit_of_windows bitLaw pairCode measurable_pairCode
    intro H g
    obtain ⟨d, k, hw⟩ := choose_window H
    let encode (w : Fin k → Bool) (j : H) :=
      letter (w (windowIndex hw j 1 (by decide) (by decide)))
        (w (windowIndex hw j 0 (by decide) (by decide)))
    have he := integral_limit_of_frequencies bitLaw (modelWord d k) (modelWord_measurable d k)
      (sampleWord b k) (prefix_words b h d k) (g ∘ encode)
    have hmodel (x : Path Bool) : encode (modelWord d k x) = finiteProjection H (pairCode x) := by
      funext j
      simp only [encode, modelWord, finiteProjection, BadConvolutionSpec.pairCode, windowIndex_spec]
      congr 2 <;> omega
    simp only [Function.comp_apply, hmodel] at he
    apply prefixMean_unshift _ d
    apply he.congr
    intro N
    unfold prefixMean
    congr 1
    refine Finset.sum_congr rfl fun n _ => congrArg g ?_
    funext j
    have hp := (hw j).1
    have hi₀ := windowIndex_spec hw j 0 (by decide) (by decide)
    have hi₁ := windowIndex_spec hw j 1 (by decide) (by decide)
    simp only [encode, sampleWord, finiteProjection, shiftedRow]
    rw [CoreSpec.signedExtension, ite_eq_left (by omega)]
    change _ = letter (b (_ + 1)) (b _)
    congr 2 <;> omega

theorem pairShiftLimit : BadConvolutionSpec.PairShiftLimit := by
  intro b h
  exact (plainShiftLimits b h).2

private def sampledParity (n : ℕ) : Bool := decide (2 ∣ n)

private def centeredParity (r : Bool) (d : ℤ) : Bool := evenAt r d

private theorem centeredParity_involutive (d : ℤ) :
    Function.Involutive (fun r => centeredParity r d) := by
  intro r
  by_cases h : d % 2 = 0 <;> simp [centeredParity, evenAt, h]

private theorem centeredParity_add (r : Bool) (d j : ℤ) :
    evenAt (centeredParity r d) j = evenAt r (d + j) := by
  have h : (d + j) % 2 = 0 ↔ (d % 2 = 0 ↔ j % 2 = 0) := by omega
  by_cases hd : d % 2 = 0 <;> by_cases hj : j % 2 = 0 <;>
    simp [centeredParity, evenAt, h, hd, hj]

private theorem parity_sample_add (n : ℕ) (j : ℤ) (hj : 0 ≤ (n : ℤ) + j) :
    sampledParity ((n : ℤ) + j).toNat = evenAt (sampledParity n) j := by
  have h : (2 ∣ ((n : ℤ) + j).toNat) ↔ (2 ∣ n ↔ j % 2 = 0) := by omega
  by_cases hd : 2 ∣ n <;> by_cases hj' : j % 2 = 0 <;>
    simp [sampledParity, evenAt, h, hd, hj']

private def markedModelWord (d k : ℕ) (p : Bool × Path Bool) : Bool × (Fin k → Bool) :=
  (centeredParity p.1 d, modelWord d k p.2)

private theorem measurable_markedModelWord (d k : ℕ) : Measurable (markedModelWord d k) :=
  ((measurable_of_finite (fun r => centeredParity r d)).comp measurable_fst).prodMk
    ((modelWord_measurable d k).comp measurable_snd)

private theorem prefix_markedWords (b : ℕ → Bool)
    (h : ∀ r, HasFairWords b (parityStart r)) (d k : ℕ) (v : Bool × (Fin k → Bool)) :
    Tendsto (prefixMean (fun n => if (sampledParity n, sampleWord b k n) = v then 1 else 0))
      atTop (𝓝 ((markedBitLaw : Measure (Bool × Path Bool)).real (markedModelWord d k ⁻¹' {v}))) := by
  classical
  obtain ⟨r, w⟩ := v
  have ha : markedModelWord d k ⁻¹' {(r, w)} =
      {centeredParity r d} ×ˢ (modelWord d k ⁻¹' {w}) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, markedModelWord, Prod.mk.injEq,
      Set.mem_prod]
    have he : centeredParity p.1 d = r ↔ p.1 = centeredParity r d :=
      ⟨fun h₀ => by rw [← h₀]; exact (centeredParity_involutive d p.1).symm,
        fun h₀ => by rw [h₀]; exact centeredParity_involutive d r⟩
    exact and_congr_left' he
  rw [measureReal_def, ha]
  change Tendsto _ _ (𝓝 (((fairBit : Measure Bool).prod (bitLaw : Measure (Path Bool)))
    ({centeredParity r d} ×ˢ (modelWord d k ⁻¹' {w}))).toReal)
  rw [Measure.prod_prod, fairBit_singleton, show modelWord d k ⁻¹' {w} =
    {x | ∀ i : Fin k, x ((i.val : ℤ) - d) = w i} by
      ext x; simp [modelWord, funext_iff],
    bitLaw_word _ (by intro a c he; apply Fin.ext; dsimp at he; omega), Fintype.card_fin]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofNat]
  let r' : Fin 2 := if r then 0 else 1
  have hpar (n : ℕ) : sampledParity n = r ↔ n % 2 = r'.val := by
    cases r <;> simp [sampledParity, r'] <;> omega
  apply (jointParityFairWords b r' (h r') k w).congr
  intro N
  unfold prefixMean
  congr 1
  rw [Finset.sum_filter, show Finset.Icc 1 N = Finset.Ico 1 (N + 1) by ext n; simp,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Nat.add_comm 1 n, Prod.mk.injEq, hpar, OddBitsSpec.wordIndicator,
    sampleWord, funext_iff]
  split_ifs <;> simp_all

theorem convolutionShiftLimit : BadConvolutionSpec.ConvolutionShiftLimit := by
  intro b hw hd default
  apply fullShiftLimit_of_windows markedBitLaw convolutionCode measurable_convolutionCode
  intro H g
  obtain ⟨d, k, hwin⟩ := choose_window H
  let encode (v : Bool × (Fin k → Bool)) (j : H) :=
    letter (v.2 (windowIndex hwin j 0 (by decide) (by decide)))
      (evenAt v.1 ((d : ℤ) + j.val) &&
        v.2 (windowIndex hwin j (-2) (by decide) (by decide)))
  have he := integral_limit_of_frequencies markedBitLaw (markedModelWord d k)
    (measurable_markedModelWord d k) (fun n => (sampledParity n, sampleWord b k n))
    (prefix_markedWords b hw d k) (g ∘ encode)
  have hmodel (p : Bool × Path Bool) :
      encode (markedModelWord d k p) = finiteProjection H (convolutionCode p) := by
    funext j
    simp only [encode, markedModelWord, modelWord, finiteProjection,
      BadConvolutionSpec.convolutionCode, windowIndex_spec, centeredParity_add]
    have heven : evenAt p.1 ((d : ℤ) + ((d : ℤ) + j.val)) = evenAt p.1 j.val := by
      have hm : ((d : ℤ) + ((d : ℤ) + j.val)) % 2 = j.val % 2 := by omega
      simp [evenAt, hm]
    rw [heven, show (d : ℤ) + j.val + 0 - d = j.val by omega,
      show (d : ℤ) + j.val + -2 - d = j.val - 2 by omega]
  simp only [Function.comp_apply, hmodel] at he
  apply prefixMean_unshift _ d
  apply he.congr
  intro N
  unfold prefixMean
  congr 1
  refine Finset.sum_congr rfl fun n _ => congrArg g ?_
  funext j
  have hp := (hwin j).1
  have h₀ := windowIndex_spec hwin j 0 (by decide) (by decide)
  have h₂ := windowIndex_spec hwin j (-2) (by decide) (by decide)
  let m := (((n + 1 + d : ℕ) : ℤ) + j.val).toNat
  have hm : 4 < m := by dsimp [m]; omega
  have ha : n + 1 + (windowIndex hwin j 0 (by decide) (by decide)).val = m := by
    dsimp [m]; omega
  have hb : n + 1 + (windowIndex hwin j (-2) (by decide) (by decide)).val = m - 2 := by
    dsimp [m]; omega
  have hr : sampledParity m = evenAt (sampledParity (n + 1)) ((d : ℤ) + j.val) := by
    rw [← parity_sample_add (n + 1) ((d : ℤ) + j.val) (by omega)]
    congr 2
    omega
  simp only [encode, sampleWord, finiteProjection, shiftedRow]
  rw [CoreSpec.signedExtension, ite_eq_left (by omega), ha, hb, ← hr]
  change letter (b m) (sampledParity m && b (m - 2)) = convolutionRow b m
  rw [show convolutionRow b m = letter (b m) (decide (2 ∣ m) && b (m / 2)) from
    (convolutionValues b m (by omega)).2]
  by_cases hx : 2 ∣ m
  · rw [hd m hm hx]
    rfl
  · simp [sampledParity, hx]

theorem badConvolution : BadConvolutionSpec.BadConvolution := by
  intro first second
  obtain ⟨ξ, b, _, h₁, h₂, hw, hp, hd⟩ := existsOddFairBits first second
  have hne : ¬ ErasureEquality convolutionLaw := by
    change BadConvolutionSpec.prediction convolutionLaw ≠ BadConvolutionSpec.erasure convolutionLaw
    rw [convolutionEntropies.2.1, convolutionEntropies.2.2]
    norm_num
  exact ⟨b, h₁, h₂, (plainShiftLimits b hw).1, convolutionShiftLimit b hp hd, hne,
    fun h => hne (Erasure.necessary convolutionLaw h)⟩

end
end ArithmeticShiftLaws
