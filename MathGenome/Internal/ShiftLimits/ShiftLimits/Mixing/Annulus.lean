import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.Annulus
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.SmallCube
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.ModelError
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.NonzeroModel
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.WordAverage
import Batteries.Tactic.OpenPrivate

open Filter Finset OrdinaryV89
open LocalUniformity hiding ArithmeticSequence IntegerSequence zeroExtend OneBounded CompletelyMultiplicative
open scoped Topology BigOperators
open LocalUniformity.CubeSpec (intervalGowers)

namespace ShiftLimits.Mixing.Annulus

noncomputable section

open private gowers_le_one
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LocalInverse
open private eventually_remainder_le_three integerMean_le_three from MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.ModelError
open private tendsto_scale from MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.NonzeroModel

private theorem block_index {m : ℕ} {i : ℤ} (hi : i ∈ (blockInterval m).integers) :
    0 ≤ i ∧ i < (m : ℤ) := by
  have hfloor : ⌊(-1 : ℝ)⌋ = (-1 : ℤ) := by norm_num
  have hend : (-1 : ℝ) + m = ((m : ℤ) - 1 : ℤ) := by push_cast; ring
  simp only [blockInterval, LocalUniformity.ShortInterval.integers, hfloor, hend, Int.floor_intCast,
    Finset.mem_Ioc] at hi
  omega

private def word (u : ℕ) (f : ArithmeticSequence) : IntegerSequence :=
  fun i ↦ f ((u : ℤ) + i).toNat

private def localMean (s m X : ℕ) (f : ArithmeticSequence) : ℝ :=
  𝔼 u ∈ Ioc X (2 * X), blockGowers s m (word u f)

private theorem gowers_eq_word (s m : ℕ) (hs : 0 < s) {u : ℕ} (hu : 0 < u)
    (f : ArithmeticSequence) : A s m f u = blockGowers s m (word u f) := by
  apply (AffineCubeNorm.intervalSeminorm (blockInterval m) hs).2
  intro i hi
  exact OrdinaryV89.zeroExtend_positive _ _ (by have := (block_index hi).1; omega)

private theorem card_annulus (X : ℕ) : (Ioc X (2 * X)).card = X := by
  rw [Nat.card_Ioc]
  omega

private theorem floor_two_mul (X : ℕ) : ⌊(2 : ℝ) * (X : ℝ)⌋₊ = 2 * X := by
  rw [show (2 : ℝ) * (X : ℝ) = ((2 * X : ℕ) : ℝ) by simp, Nat.floor_natCast]

private theorem mean_eq (s m X : ℕ) (hs : 0 < s) (f : ArithmeticSequence) :
    dyadicCubeAverage s m f (X : ℝ) = localMean s m X f := by
  simp only [dyadicCubeAverage, floor_two_mul, Nat.floor_natCast, localMean,
    expect_eq_sum_div_card, card_annulus]
  congr 1
  exact sum_congr rfl fun u hu ↦ gowers_eq_word s m hs (by
    have := (mem_Ioc.mp hu).1
    omega) f

private theorem annulus_expect (X : ℕ) {K : Type*}
    [AddCommMonoid K] [Module ℚ≥0 K] (f : ℕ → K) :
    (𝔼 u ∈ Ioc X (2 * X), f u) = 𝔼 i ∈ range X, f (X + 1 + i) := by
  symm
  apply expect_nbij (fun i : ℕ ↦ X + 1 + i)
  · intro i hi
    simp only [mem_range] at hi
    simp only [mem_Ioc]
    omega
  · intros
    rfl
  · intro i _ j _ hij
    change X + 1 + i = X + 1 + j at hij
    omega
  · intro u hu
    simp only [coe_Ioc, Set.mem_Ioc] at hu
    exact ⟨u - (X + 1), mem_range.mpr (by omega), by dsimp; omega⟩

private theorem intervalMean_eq (X : ℕ) (f : ArithmeticSequence) :
    SmallPrimeModel.intervalMean (X : ℝ) f = 𝔼 u ∈ Ioc X (2 * X), f u := by
  simp only [SmallPrimeModel.intervalMean, floor_two_mul, Nat.floor_natCast,
    expect_eq_sum_div_card, card_annulus, Complex.ofReal_natCast]

private theorem phase_norm (f : Phase) (n : ℕ) : ‖f.toArithmeticSequence n‖ = 1 :=
  Circle.norm_coe _

private theorem intervalMean_norm (X : ℕ) (f : Phase) :
    ‖SmallPrimeModel.intervalMean (X : ℝ) f.toArithmeticSequence‖ ≤ 1 := by
  rw [intervalMean_eq]
  by_cases hX : X = 0
  · simp [hX]
  have hne : (Ioc X (2 * X)).Nonempty :=
    card_pos.mp (by rw [card_annulus]; omega)
  exact (RCLike.norm_expect_le (K := ℂ)).trans (by simp [expect_const hne])

private theorem word_le {s m : ℕ} (hs : 0 < s) (v : IntegerSequence)
    {B : ℝ} (hB : 0 < B) (hv : ∀ i ∈ (blockInterval m).integers, ‖v i‖ ≤ B) :
    blockGowers s m v ≤ B := by
  let w : IntegerSequence := fun i ↦ if i ∈ (blockInterval m).integers then
    (B : ℂ)⁻¹ * v i else 0
  have hw (i : ℤ) : ‖w i‖ ≤ 1 := by
    by_cases hi : i ∈ (blockInterval m).integers
    · simp only [w, ite_eq_left hi, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hB.le]
      rw [← div_eq_inv_mul, div_le_iff₀ hB]
      simpa using hv i hi
    · simp [w, hi]
  obtain ⟨⟨_, _, hsmul, _, _⟩, hcongr⟩ :=
    AffineCubeNorm.intervalSeminorm (blockInterval m) hs
  change intervalGowers s (blockInterval m) v ≤ B
  rw [hcongr v ((B : ℂ) • w) (fun i hi ↦ by
    have hBc : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
    simp [w, hi, mul_inv_cancel_left₀ hBc]),
    hsmul, Complex.norm_real, Real.norm_of_nonneg hB.le]
  exact mul_le_of_le_one_right hB.le (gowers_le_one s hs _ w hw)

private theorem localMean_add (s m X : ℕ) (hs : 0 < s) (f g : ArithmeticSequence) :
    localMean s m X (fun n ↦ f n + g n) ≤ localMean s m X f + localMean s m X g := by
  rw [localMean, localMean, localMean, ← expect_add_distrib]
  exact expect_le_expect fun u _ ↦
    (AffineCubeNorm.intervalSeminorm (blockInterval m) hs).1.2.2.2.1 (word u f) (word u g)

private theorem localMean_mul (s m X : ℕ) (hs : 0 < s) (a : ℂ) (f : ArithmeticSequence) :
    localMean s m X (fun n ↦ a * f n) = ‖a‖ * localMean s m X f := by
  rw [localMean, localMean, mul_expect]
  exact expect_congr rfl fun u _ ↦
    (AffineCubeNorm.intervalSeminorm (blockInterval m) hs).1.2.2.1 a (word u f)

private theorem localMean_le (s m X : ℕ) (hs : 0 < s) (f : ArithmeticSequence)
    {B : ℝ} (hB : 0 < B) (hf : ∀ n, X < n → n ≤ 2 * X + m → ‖f n‖ ≤ B) :
    localMean s m X f ≤ B := by
  by_cases hX : X = 0
  · simp [localMean, hX, hB.le]
  have hne : (Ioc X (2 * X)).Nonempty :=
    card_pos.mp (by rw [card_annulus]; omega)
  rw [localMean, ← expect_const hne B]
  apply expect_le_expect
  intro u hu
  apply word_le hs _ hB
  intro i hi
  have hi' := block_index hi
  have hu' := mem_Ioc.mp hu
  exact hf _ (by omega) (by omega)

private theorem replace_centre {C : ℝ} {s : ℕ} (hs : 2 ≤ s)
    (hmean : ∀ (a : ℤ) (n m : ℕ), 0 < n → 0 < m → ∀ (f : IntegerSequence) (B : ℝ),
      0 ≤ B → (∀ k ∈ range (n + m - 1), ‖f (a + (k : ℤ))‖ ≤ B) →
      ‖finiteAverage (range n) (fun i => f (a + (i : ℤ)))‖ ≤
        C * finiteAverage (range n) (fun i =>
          blockGowers s m (fun j => f (a + (i : ℤ) + j))) +
        (2 * ((m - 1 : ℕ) : ℝ) / (n : ℝ)) * B)
    {m X : ℕ} (hm : 0 < m) (hX : 0 < X) (f : Phase) (b : ℂ) (hb : ‖b‖ ≤ 2) :
    localMean s m X (fun n ↦ f.toArithmeticSequence n -
        SmallPrimeModel.intervalMean (X : ℝ) f.toArithmeticSequence) ≤
      (1 + C) * localMean s m X (fun n ↦ f.toArithmeticSequence n - b) +
        (2 * ((m - 1 : ℕ) : ℝ) / (X : ℝ)) * 3 := by
  let A := SmallPrimeModel.intervalMean (X : ℝ) f.toArithmeticSequence
  let d : ArithmeticSequence := fun n ↦ f.toArithmeticSequence n - b
  have hd (n : ℕ) : ‖d n‖ ≤ 3 := by
    exact (norm_sub_le _ _).trans (by rw [phase_norm]; linarith)
  have h := hmean ((X + 1 : ℕ) : ℤ) X m hX hm
    (fun i ↦ d i.toNat) 3 (by norm_num) (fun k _ ↦ hd _)
  simp only [finiteAverage, ← Nat.cast_add, Int.toNat_natCast] at h
  simp only [← annulus_expect] at h
  have havg : (𝔼 u ∈ Ioc X (2 * X), d u) = A - b := by
    have hne : (Ioc X (2 * X)).Nonempty :=
      card_pos.mp (by rwa [card_annulus])
    simp only [d, A, expect_sub_distrib, expect_const hne, intervalMean_eq]
  rw [havg] at h
  change ‖A - b‖ ≤ C *
    (𝔼 i ∈ range X, blockGowers s m (word (X + 1 + i) d)) + _ at h
  rw [← annulus_expect X (fun u ↦ blockGowers s m (word u d))] at h
  change ‖A - b‖ ≤ C * localMean s m X d + _ at h
  have herr : localMean s m X (fun _ ↦ b - A) ≤ ‖A - b‖ := by
    apply le_of_forall_pos_le_add
    intro ε hε
    apply localMean_le s m X (by omega) _ (by positivity)
    intro n hn hn'
    rw [norm_sub_rev]
    linarith
  have heq : (fun n ↦ f.toArithmeticSequence n - A) = (fun n ↦ d n + (b - A)) := by
    funext n
    simp only [d]
    ring
  change localMean s m X (fun n ↦ f.toArithmeticSequence n - A) ≤ _
  rw [heq]
  linarith [localMean_add s m X (by omega) d (fun _ ↦ b - A)]

private theorem eventual_model_error (select : ModelErrorSpec.TieRule)
    (hselect : ModelErrorSpec.IsTieRule select) {s m : ℕ} (hs : 2 ≤ s) (hm : 0 < m)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ f : Phase,
      localMean s m X (ModelSpec.remainder f.toArithmeticSequence (X : ℝ)
        (select f X)) ≤ ModelErrorSpec.delta select s m + ε := by
  have hbounded := (ModelError.delta_finite_nonnegative select hselect s m hs hm).1
  have hsmall : ∀ᶠ X : ℕ in atTop, (⨆ f : Phase, ModelErrorSpec.integerMean select s m X f) <
      ModelErrorSpec.delta select s m + ε :=
    eventually_lt_of_limsup_lt (by
      change ModelErrorSpec.delta select s m < _
      linarith) hbounded
  filter_upwards [eventually_remainder_le_three select hselect, hsmall] with X hX hlim f
  have hB : BddAbove (Set.range (ModelErrorSpec.integerMean select s m X)) := by
    exact ⟨3, by rintro _ ⟨k, rfl⟩; exact integerMean_le_three select s m X hs k (hX k)⟩
  rw [← mean_eq s m X (by omega)]
  have heq : dyadicCubeAverage s m
      (ModelSpec.remainder f.toArithmeticSequence (X : ℝ) (select f X)) (X : ℝ) =
      ModelErrorSpec.integerMean select s m X f := by
    simp only [dyadicCubeAverage, ModelErrorSpec.integerMean, floor_two_mul, Nat.floor_natCast]
  rw [heq]
  exact (le_ciSup hB f).trans hlim.le

private theorem row_subsequence {N : ℕ → ℕ} {f : ℕ → Phase} (hf : Phase.RowConditions N f)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Phase.RowConditions (N ∘ φ) (f ∘ φ) := by
  obtain ⟨hpos, hN, hp, C, hC⟩ := hf
  exact ⟨fun j ↦ hpos (φ j), hN.comp hφ, fun p hp' ↦ (hp p hp').comp hφ,
    C, fun j ↦ hC (φ j)⟩

theorem centred_bound : AnnulusSpec.centredBound := by
  intro select hselect s hs
  obtain ⟨K, hK, hsmallCube⟩ := SmallCube.centred_bound s hs
  obtain ⟨C, hC, hword⟩ := WordAverage.intervalMeanBound s hs
  let L : ℝ := (1 + C) * max 1 (2 * K)
  have hL : 0 < L := mul_pos (by linarith) (zero_lt_one.trans_le (le_max_left _ _))
  have hspos : 0 < s := by omega
  refine ⟨L, hL, ?_, ?_⟩
  · have hp : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(2 ^ s : ℝ)⁻¹)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    simpa only [zero_add, mul_zero] using
      tendsto_const_nhds.mul ((ModelError.delta_tendsto_zero select hselect s hs).add hp)
  intro N f α hα hf m hm
  let X (j : ℕ) := NonzeroModelSpec.scale α (N j)
  let a (j : ℕ) := select (f j) (X j : ℝ)
  let c (j : ℕ) := ModelSpec.coefficient (f j).toArithmeticSequence (X j : ℝ) (a j)
  let g (j : ℕ) := ModelSpec.model (f j).toArithmeticSequence (X j : ℝ) (a j)
  let w (j : ℕ) := NonzeroModelSpec.retained (f j) (X j) (a j).tau
  let d (j : ℕ) := ModelSpec.remainder (f j).toArithmeticSequence (X j : ℝ) (a j)
  let F (j : ℕ) := (f j).toArithmeticSequence
  let v (j : ℕ) := localMean s m (X j)
    (fun n ↦ F j n - SmallPrimeModel.intervalMean (X j : ℝ) (F j))
  let D := ModelErrorSpec.delta select s m
  let R := (m : ℝ) ^ (-(2 ^ s : ℝ)⁻¹)
  have hD : 0 ≤ D := (ModelError.delta_finite_nonnegative select hselect s m hs hm).2
  have hR : 0 ≤ R := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hX : Tendsto X atTop atTop := tendsto_scale hf.2.1 hα
  have hXr : Tendsto (fun j ↦ (X j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hX
  have ha : ∀ᶠ j in atTop, ModelSpec.IsChoice (F j) (X j : ℝ) (a j) :=
    (hXr.eventually (eventually_ge_atTop (Real.exp 1))).mono fun j hj ↦ hselect (f j) _ hj
  have hc : ∀ᶠ j in atTop, ‖c j‖ ≤ 2 := by
    have hcoef := Simultaneous.simultaneousApproximation.1 1 one_pos
    filter_upwards [hXr.eventually hcoef, ha] with j hj haj
    obtain ⟨hcm, hb, _⟩ := Phase.arithmeticSequence_properties (f j)
    simpa only [one_add_one_eq_two] using
      hj (F j) (a j) hb (fun n r hn hr _ ↦ hcm.2 n r hn hr) haj
  have hmodel (j n : ℕ) (hn : 0 < n) : ‖g j n‖ ≤ 1 :=
    (OrdinaryV89.ModelDefs.model_one_bounded (F j) (X j : ℝ) (a j)
      (Phase.arithmeticSequence_properties (f j)).2.1).1 n hn
  have hscale : (1 + C) * (D + 2 * (K * R)) ≤ L * (D + R) := by
    dsimp only [L]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    rw [mul_add]
    exact add_le_add
      (by simpa using mul_le_mul_of_nonneg_right (le_max_left 1 (2 * K)) hD)
      (by simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right (le_max_right 1 (2 * K)) hR)
  have hv_nonneg (j : ℕ) : 0 ≤ v j := by
    apply Finset.expect_nonneg
    intro u _
    exact (AffineCubeNorm.intervalSeminorm (blockInterval m) hspos).1.1 _
  have herror : Tendsto (fun j ↦ (2 * ((m - 1 : ℕ) : ℝ) / (X j : ℝ)) * 3)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun j ↦ (X j : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hXr
    simpa only [div_eq_mul_inv, mul_zero, zero_mul] using
      (hinv.const_mul (2 * ((m - 1 : ℕ) : ℝ))).mul_const (3 : ℝ)
  change limsup (fun j ↦ dyadicCubeAverage s m _ (X j : ℝ)) atTop ≤ L * (D + R)
  conv_lhs =>
    arg 1
    intro j
    rw [mean_eq s m _ hspos]
  change limsup v atTop ≤ _
  by_contra! hbad
  let ε := (limsup v atTop - L * (D + R)) / (4 * (1 + C) + 2)
  have hε : 0 < ε := div_pos (sub_pos.mpr hbad) (by linarith)
  let T := L * (D + R) + (4 * (1 + C) + 1) * ε
  have hT : T < limsup v atTop := by
    have he : ε * (4 * (1 + C) + 2) = limsup v atTop - L * (D + R) :=
      div_mul_cancel₀ _ (by linarith)
    dsimp only [T]
    linarith
  have hfreq : ∃ᶠ j in atTop, T < v j :=
    frequently_lt_of_lt_limsup
      (IsCoboundedUnder.of_frequently_ge (Eventually.of_forall hv_nonneg).frequently) hT
  have herrors : ∀ᶠ j in atTop, localMean s m (X j) (d j) ≤ D + ε :=
    (hX.eventually (eventual_model_error select hselect hs hm ε hε)).mono
      fun j hj ↦ hj (f j)
  have hend : ∀ᶠ j in atTop, (2 * ((m - 1 : ℕ) : ℝ) / (X j : ℝ)) * 3 < ε :=
    herror.eventually (gt_mem_nhds hε)
  have hlow : ∀ᶠ j in atTop, T < v j → ε < ‖c j‖ := by
    filter_upwards [herrors, hend, hX.eventually_gt_atTop 0] with j hd he hXj hj
    by_contra! hclow
    have hpiece : localMean s m (X j) (fun n ↦ c j * g j n) ≤ ε := by
      apply localMean_le s m _ hspos _ hε
      intro n hn _
      exact (norm_mul _ _).trans_le
        ((mul_le_of_le_one_right (norm_nonneg _) (hmodel j n (hXj.trans hn))).trans hclow)
    have hsum := localMean_add s m (X j) hspos (d j) (fun n ↦ c j * g j n)
    have heq : (fun n ↦ d j n + c j * g j n) = F j := by
      funext n
      simp [d, g, c, F, ModelSpec.remainder]
    rw [heq] at hsum
    have hh := replace_centre hs hword hm hXj (f j) 0 (by simp)
    simp only [sub_zero] at hh
    change v j ≤ (1 + C) * localMean s m (X j) (F j) + _ at hh
    dsimp only [T] at hj
    have := mul_le_mul_of_nonneg_left (show localMean s m (X j) (F j) ≤ D + 2 * ε by
      linarith) (show 0 ≤ 1 + C by linarith)
    have := mul_nonneg (show 0 ≤ 1 + C by linarith)
      (mul_nonneg (show 0 ≤ 2 * K by positivity) hR)
    nlinarith
  obtain ⟨φ, hφ, hbadφ⟩ := extraction_of_frequently_atTop (hfreq.and_eventually hlow)
  have hφt := hφ.tendsto_atTop
  have hcφ : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, δ ≤ ‖c (φ j)‖ :=
    ⟨ε, hε, Eventually.of_forall fun j ↦ ((hbadφ j).2 (hbadφ j).1).le⟩
  obtain ⟨_, _, hw, hp, _, happrox⟩ := NonzeroModel.nonzero_model
    (N ∘ φ) (f ∘ φ) α (a ∘ φ) hα (row_subsequence hf hφt) (hφt.eventually ha) hcφ
  have hsmall := hsmallCube (X ∘ φ) (w ∘ φ) (hX.comp hφt) hw hp m hm
  let W (j : ℕ) := (w j).toArithmeticSequence
  let β (j : ℕ) := SmallPrimeModel.intervalMean (X j : ℝ) (W j)
  let q (j : ℕ) : ℂ := (Phase.twist (a j).tau (X j) : ℂ)
  let b (j : ℕ) := (c j * q j) * β j
  have hq (j : ℕ) : ‖q j‖ = 1 := Circle.norm_coe _
  have hsmall' : limsup (fun j ↦ localMean s m (X (φ j))
      (fun n ↦ W (φ j) n - β (φ j))) atTop ≤ K * R := by
    simpa only [Function.comp_apply, mean_eq s m _ hspos] using hsmall
  have hwBound (j : ℕ) : localMean s m (X j) (fun n ↦ W j n - β j) ≤ 2 := by
    apply localMean_le s m _ hspos _ (by norm_num)
    intro n _ _
    exact (norm_sub_le _ _).trans (by
      change ‖(w j).toArithmeticSequence n‖ + ‖β j‖ ≤ 2
      rw [phase_norm]
      linarith [intervalMean_norm (X j) (w j)])
  have hsmallEventually : ∀ᶠ j in atTop, localMean s m (X (φ j))
      (fun n ↦ W (φ j) n - β (φ j)) < K * R + ε :=
    eventually_lt_of_limsup_lt (hsmall'.trans_lt (lt_add_of_pos_right _ hε))
      (isBoundedUnder_of_eventually_le (Eventually.of_forall fun j ↦ hwBound (φ j)))
  have hcomp : ∀ᶠ j in atTop, v (φ j) ≤ T := by
    filter_upwards [hφt.eventually herrors, hφt.eventually hc, hφt.eventually hend,
      hφt.eventually (hX.eventually_ge_atTop m), hsmallEventually,
      happrox (ε / 2) (by positivity)] with j hd hcj he hXm hsmallj hap
    let i := φ j
    change m ≤ X i at hXm
    change ∀ n : ℕ, X i < n → n ≤ 3 * X i →
      ‖g i n - q i * W i n‖ < ε / 2 at hap
    have hXi : 0 < X i := hm.trans hXm
    have hb : ‖b i‖ ≤ 2 := by
      simp only [b, norm_mul, hq, mul_one]
      exact (mul_le_of_le_one_right (norm_nonneg _) (intervalMean_norm (X i) (w i))).trans hcj
    have hdiff : localMean s m (X i) (fun n ↦ c i * (g i n - q i * W i n)) ≤ ε := by
      apply localMean_le s m _ hspos _ hε
      intro n hn hn'
      rw [norm_mul]
      have hloc : ‖g i n - q i * W i n‖ < ε / 2 := hap n hn (by omega)
      calc
        _ ≤ 2 * (ε / 2) := mul_le_mul hcj hloc.le (norm_nonneg _) (by norm_num)
        _ = ε := by ring
    have hterm : localMean s m (X i) (fun n ↦ (c i * q i) * (W i n - β i)) ≤
        2 * (K * R + ε) := by
      rw [localMean_mul s m _ hspos, norm_mul, hq, mul_one]
      calc
        _ ≤ ‖c i‖ * (K * R + ε) :=
          mul_le_mul_of_nonneg_left hsmallj.le (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right hcj (by positivity)
    have heq : (fun n ↦ F i n - b i) = (fun n ↦ d i n +
        (c i * (g i n - q i * W i n) + (c i * q i) * (W i n - β i))) := by
      funext n
      simp only [d, g, c, F, b, ModelSpec.remainder]
      ring
    have hall : localMean s m (X i) (fun n ↦ F i n - b i) ≤ D + 2 * (K * R) + 4 * ε := by
      rw [heq]
      linarith [localMean_add s m (X i) hspos (d i)
          (fun n ↦ c i * (g i n - q i * W i n) + (c i * q i) * (W i n - β i)),
        localMean_add s m (X i) hspos (fun n ↦ c i * (g i n - q i * W i n))
          (fun n ↦ (c i * q i) * (W i n - β i))]
    have hh := replace_centre hs hword hm hXi (f i) (b i) hb
    change v i ≤ _ at hh
    dsimp only [T]
    linarith [mul_le_mul_of_nonneg_left hall (show 0 ≤ 1 + C by linarith)]
  obtain ⟨j, hj⟩ := hcomp.exists
  exact (not_lt_of_ge hj) (hbadφ j).1

end
end ShiftLimits.Mixing.Annulus
