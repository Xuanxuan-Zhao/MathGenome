import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.FactorSeparation
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.TruncCube
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RealCube
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BigOperators Topology ENNReal PadicInt

namespace LocalUniformity.FactorSeparation

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open TruncCubeSpec CubeDataSpec FactorSeparationSpec
open CubePhaseSpec (realFactor phase)

set_option allowUnsafeReducibility true in
attribute [local reducible] CubePhaseSpec.oscillationType CubePhaseSpec.phaseType
  CubePhaseSpec.realFactorType CubeSpec.conjugateAtType CubeSpec.positionType
  RealCubeSpec.progressionAverageType

open private positive_lift congruent_unique_mod measurable_congruent
  residue_lower prod_cutoff_factorization
  local_product_measurable padic_trunc_measurable shift_measurable
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.TruncCube

open private twist_cancel from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Padic

private theorem divisorCutoff_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, modelDivisorCutoff X ≤ X ^ δ := by
  have h := Real.tendsto_log_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop 4 (s := 1) (by norm_num)).bound hδ)
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with X hX h1
  have hp : 0 < X := zero_lt_one.trans_le h1
  have hl : 0 ≤ Real.log X := Real.log_nonneg h1
  rw [modelDivisorCutoff, Real.rpow_def_of_pos hp, Real.exp_le_exp]
  rw [Real.rpow_one, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hX
  exact (le_abs_self _).trans (by simpa [modelLogLog, modelLog, abs_of_nonneg hl, mul_comm] using hX)

private theorem log_subpower (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, modelLog X ^ C ≤ X ^ δ := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop C hδ).bound (show (0 : ℝ) < 1 by norm_num),
    eventually_ge_atTop (1 : ℝ)] with X hX h1
  simpa [modelLog, abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h1) _)] using
    (le_abs_self (Real.log X ^ C)).trans hX

private theorem scale_subpower (C : ℝ) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, modelLog X ^ C * modelDivisorCutoff X ^ k ≤ X ^ δ := by
  let η : ℝ := δ / (k + 1)
  have hη : 0 < η := by positivity
  filter_upwards [log_subpower C hη, divisorCutoff_subpower hη,
    eventually_ge_atTop (1 : ℝ)] with X hL hD hX
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  calc
    _ ≤ X ^ η * (X ^ η) ^ k :=
      mul_le_mul hL (pow_le_pow_left₀ (Real.exp_pos _).le hD _)
        (by positivity) (Real.rpow_nonneg hX₀ _)
    _ = X ^ δ := by
      rw [← Real.rpow_mul_natCast hX₀, ← Real.rpow_add (zero_lt_one.trans_le hX)]
      congr 1
      dsimp [η]
      field_simp
      ring

private theorem residue_shift_of_dvd {R : ℝ} {d D n : ℕ}
    (hD : D ≠ 0) (hdD : d ∣ D) {x : PrimeCoordinates R}
    (hx : congruent D x n) (a : ℕ) :
    congruent d (shift x a) (n + a) := by
  intro p
  letI : Fact p.val.val.Prime := ⟨p.val.property⟩
  have he : d.factorization p.val.val ≤ D.factorization p.val.val :=
    (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero hD hdD) hD).mpr hdD p.val.val
  have h := residue_lower p.val.val he (y := (n : ℤ_[p.val.val]))
    ((hx p).trans (map_natCast _ _).symm)
  change Compatible.residue p.val.val _ (x p + (a : ℤ_[p.val.val])) = _
  simp only [map_add, h, Nat.cast_add, map_natCast]

private theorem cylinder_mass {R : ℝ} {D : ℕ} (hD : D ∈ smoothNumbers R) (r : ℕ) :
    Compatible.primeLaw (PadicSpec.cutoffPrimes R) {x | congruent D x r} = (D : ℝ≥0∞)⁻¹ := by
  unfold congruent
  rw [Compatible.Results.primeCylinders, ← ENNReal.prod_inv_distrib
    (fun i j _ _ _ => Or.inr (by finiteness))]
  congr 1
  exact_mod_cast prod_cutoff_factorization hD

private theorem congruent_mod {R : ℝ} {D n : ℕ} {x : PrimeCoordinates R}
    (h : congruent D x n) : congruent D x (n % D) := by
  intro p
  letI : Fact p.val.val.Prime := ⟨p.val.property⟩
  refine (h p).trans ((ZMod.natCast_eq_natCast_iff _ _ _).mpr ?_)
  exact (Nat.mod_modEq n D).symm.of_dvd (Nat.ordProj_dvd D p.val.val)

private theorem cylinder_integral {R : ℝ} {D : ℕ} (hD : D ∈ smoothNumbers R)
    (F : PrimeCoordinates R → ℂ) (w : ℕ → ℂ)
    (hF : ∀ x r, congruent D x r → F x = w r) :
    (∫ x, F x ∂Compatible.primeLaw (PadicSpec.cutoffPrimes R)) =
      (∑ r ∈ Finset.range D, w r) / (D : ℂ) := by
  let μ := Compatible.primeLaw (PadicSpec.cutoffPrimes R)
  let S (r : ℕ) : Set (PrimeCoordinates R) := {x | congruent D x r}
  have hpoint : F = fun x => ∑ r ∈ Finset.range D, (S r).indicator (fun _ => w r) x := by
    funext x
    obtain ⟨n, _, hn⟩ := positive_lift x (fun p => D.factorization p.val.val)
    have hr := congruent_mod (show congruent D x n from hn)
    rw [Finset.sum_eq_single (n % D)]
    · exact (hF x _ hr).trans (Set.indicator_of_mem (show x ∈ S (n % D) from hr) (fun _ => w (n % D))).symm
    · intro r hrange hne
      refine Set.indicator_of_notMem (fun hr' => hne ?_) _
      have hh := congruent_unique_mod hD.1.ne' hD.2 hr' hr
      exact (Nat.mod_eq_of_lt (Finset.mem_range.mp hrange)).symm.trans
        (hh.trans (Nat.mod_modEq n D))
    · exact fun hb => (hb (Finset.mem_range.mpr (Nat.mod_lt n hD.1))).elim
  haveI : IsFiniteMeasure μ := by
    letI (p : PadicSpec.cutoffPrimes R) :
        IsProbabilityMeasure (@Compatible.haar p.val.val ⟨p.val.property⟩) :=
      @Compatible.Results.haarProbability p.val.val ⟨p.val.property⟩
    dsimp [μ, Compatible.primeLaw]
    infer_instance
  rw [hpoint, integral_finsetSum]
  · rw [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    have hm : MeasurableSet (S r) := measurable_congruent D r
    rw [integral_indicator hm, setIntegral_const]
    change (μ (S r)).toReal • w r = _
    rw [cylinder_mass hD, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast, mul_comm]
  · intro r _
    exact (integrable_const _).indicator (measurable_congruent _ _)

private theorem mem_centers {X : ℝ} (hX : 0 ≤ X) (n : ℕ) :
    n ∈ centers X ↔ X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := by
  simp [centers, Nat.floor_lt hX, Nat.le_floor_iff (by positivity : 0 ≤ 2 * X)]

private theorem progression_on_centers {j : ℕ} {X τ : ℝ} (hX : 0 ≤ X)
    (c : CubeTuple j) (D r : ℕ) :
    RealCubeSpec.progressionAverage X τ c D (r : ℤ) =
      (X : ℂ)⁻¹ * ∑ n ∈ (centers X).filter (fun n => n ≡ r [MOD D]), CubePhaseSpec.oscillation τ c n := by
  unfold RealCubeSpec.progressionAverage
  congr 1
  symm
  refine Finset.sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, mem_centers hX] at hn
    rw [Finset.mem_filter, LocalUniformity.mem_integers]
    exact ⟨by simpa [ShortInterval.points, two_mul] using hn.1, Int.natCast_modEq_iff.mpr hn.2⟩
  · intros
    omega
  · intro n hn
    rw [Finset.mem_filter, LocalUniformity.mem_integers] at hn
    have hn₀ : 0 ≤ n := by
      have h : X < (n : ℝ) := hn.1.1
      exact_mod_cast hX.trans h.le
    refine ⟨n.toNat, ?_, Int.toNat_of_nonneg hn₀⟩
    rw [Finset.mem_filter, mem_centers hX]
    have he : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn₀
    rw [he]
    refine ⟨by simpa [ShortInterval.points, two_mul] using hn.1, Int.natCast_modEq_iff.mp ?_⟩
    simpa only [Int.toNat_of_nonneg hn₀] using hn.2
  · intros
    simp

private theorem weighted_progression {j : ℕ} {X τ : ℝ} (hX : 0 ≤ X)
    (c : CubeTuple j) {D : ℕ} (hD : 0 < D) (w : ℕ → ℂ)
    (hw : ∀ n, w (n % D) = w n) :
    (X : ℂ)⁻¹ * (∑ n ∈ centers X, CubePhaseSpec.oscillation τ c n * w n) =
      ∑ r ∈ Finset.range D, RealCubeSpec.progressionAverage X τ c D (r : ℤ) * w r := by
  have he (r : ℕ) : RealCubeSpec.progressionAverage X τ c D (r : ℤ) * w r =
      (X : ℂ)⁻¹ * ∑ n ∈ centers X, if n ≡ r [MOD D] then
        CubePhaseSpec.oscillation τ c n * w r else 0 := by
    rw [progression_on_centers hX, mul_assoc, Finset.sum_mul, Finset.sum_filter]
  simp only [he, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  symm
  rw [Finset.sum_eq_single (n % D)]
  · rw [ite_eq_left (Nat.mod_modEq n D).symm, hw]
  · intro r hr hne
    apply ite_eq_right
    intro hm
    exact hne ((Nat.mod_eq_of_lt (Finset.mem_range.mp hr)).symm.trans hm.symm)
  · exact fun hb => (hb (Finset.mem_range.mpr (Nat.mod_lt n hD))).elim

private theorem weighted_error {j : ℕ} {X τ E : ℝ} (hX : 0 ≤ X)
    (c : CubeTuple j) {D : ℕ} (hD : 0 < D) (w : ℕ → ℂ)
    (hw : ∀ n, w (n % D) = w n) {B : ℝ} (hwB : ∀ n, ‖w n‖ ≤ B)
    (hp : ∀ r : ℕ, ‖RealCubeSpec.progressionAverage X τ c D (r : ℤ) -
      realFactor X τ c / (D : ℂ)‖ ≤ E) :
    ‖(X : ℂ)⁻¹ * (∑ n ∈ centers X, CubePhaseSpec.oscillation τ c n * w n) -
         realFactor X τ c * ((∑ r ∈ Finset.range D, w r) / (D : ℂ))‖ ≤ D * (E * B) := by
  rw [weighted_progression hX c hD w hw, ← mul_div_assoc, Finset.mul_sum,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ r ∈ Finset.range D, E * B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => by
        rw [← div_mul_eq_mul_div, ← sub_mul, norm_mul]
        exact mul_le_mul (hp r) (hwB r) (norm_nonneg _) ((norm_nonneg _).trans (hp r)))
    _ = _ := by simp

private theorem conjugateAt_twist {j : ℕ} (ω : CubeVertex j) (τ : ℝ) (m : ℕ) :
    CubeSpec.conjugateAt ω (archimedeanTwist τ m) =
      Complex.exp (Complex.I * ((τ * (-1 : ℝ) ^ ω.card * Real.log (m : ℝ) : ℝ) : ℂ)) := by
  unfold CubeSpec.conjugateAt archimedeanTwist
  rw [neg_one_pow_eq_ite]
  by_cases h : Even ω.card
  · simp [h]
    ring_nf
  · rw [ite_eq_right h, ite_eq_right h]
    change (starRingEnd ℂ) (Complex.exp _) = _
    rw [← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_one]
    ring

private theorem phase_on_cube {j : ℕ} (τ : ℝ) (c : CubeTuple j) (n : ℕ)
    (ha : ∀ ω : CubeVertex j, 0 ≤ CubeSpec.position c.1 c.2 ω) :
    (∏ ω : CubeVertex j, CubeSpec.conjugateAt ω
      (archimedeanTwist τ (n + (CubeSpec.position c.1 c.2 ω).toNat))) = CubePhaseSpec.oscillation τ c n := by
  unfold CubePhaseSpec.oscillation phase
  simp only [conjugateAt_twist, ← Complex.exp_sum, Complex.ofReal_mul,
    Finset.mul_sum, Complex.ofReal_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro ω _
  have h := Int.toNat_of_nonneg (ha ω)
  have he : (((CubeSpec.position c.1 c.2 ω).toNat : ℕ) : ℝ) =
      (CubeSpec.position (G := ℤ) c.1 c.2 ω : ℝ) := by exact_mod_cast h
  rw [Nat.cast_add, he]
  push_cast
  ring

private theorem conjugateAt_mul {j : ℕ} (ω : CubeVertex j) (u v : ℂ) :
    CubeSpec.conjugateAt ω (u * v) = CubeSpec.conjugateAt ω u * CubeSpec.conjugateAt ω v := by
  unfold CubeSpec.conjugateAt
  split_ifs <;> simp [conjugate]

private theorem model_cube_eq {j q : ℕ} [NeZero q] (R τ : ℝ)
    (ξ : DirichletCharacter ℂ q) (f : ArithmeticSequence) (c : CubeTuple j) (n : ℕ)
    (ha : ∀ ω : CubeVertex j, 0 ≤ CubeSpec.position c.1 c.2 ω) :
    (∏ ω : CubeVertex j, CubeSpec.conjugateAt ω
      (modelSequence R f ξ τ (n + (CubeSpec.position c.1 c.2 ω).toNat))) =
      CubePhaseSpec.oscillation τ c n * (∏ ω : CubeVertex j, CubeSpec.conjugateAt ω
        (localModel R ξ f τ (n + (CubeSpec.position c.1 c.2 ω).toNat))) := by
  rw [← phase_on_cube τ c n ha, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro ω _
  rw [← conjugateAt_mul]
  congr 1
  rw [localModel]
  rw [← mul_assoc, mul_comm (archimedeanTwist τ _) (modelSequence _ _ _ _ _), mul_assoc]
  rw [twist_cancel, mul_one]

private theorem norm_conjugateAt {j : ℕ} (ω : CubeVertex j) (u : ℂ) :
    ‖CubeSpec.conjugateAt ω u‖ = ‖u‖ := by
  by_cases he : Even ω.card <;> simp [CubeSpec.conjugateAt, he, conjugate]

private theorem coefficient_le {q d : ℕ} [NeZero q] (R τ : ℝ)
    (ξ : DirichletCharacter ℂ q) (f : ArithmeticSequence) (hf : OneBounded f) (hd : 0 < d) :
    ‖coefficient R ξ f τ d‖ ≤ d := by
  refine ((TruncCube.integer_conv R ξ f hf τ).2.2.2.1 d).trans ?_
  exact_mod_cast (calc
    (2 : ℕ) ^ d.primeFactors.card = ∏ p ∈ d.primeFactors, (2 : ℕ) := by simp
    _ ≤ ∏ p ∈ d.primeFactors, p :=
      Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ d := Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d))

private theorem smooth_mul {R : ℝ} {d e : ℕ} (hd : d ∈ smoothNumbers R)
    (he : e ∈ smoothNumbers R) : d * e ∈ smoothNumbers R := by
  refine ⟨Nat.mul_pos hd.1 he.1, ?_⟩
  rw [Nat.primeFactors_mul hd.1.ne' he.1.ne']
  exact fun p hp => (Finset.mem_union.mp hp).elim (hd.2 p) (he.2 p)

private theorem smooth_prod {ι : Type*} {R : ℝ} (s : Finset ι) (d : ι → ℕ)
    (hd : ∀ i ∈ s, d i ∈ smoothNumbers R) : (∏ i ∈ s, d i) ∈ smoothNumbers R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ModelData.one_smooth R
  | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact smooth_mul (hd i (Finset.mem_insert_self _ _))
        (ih fun t ht => hd t (Finset.mem_insert_of_mem ht))

private def divisorSet (X : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 ⌊modelDivisorCutoff X⌋₊).filter (· ∈ smoothNumbers (modelCutoff X))

private theorem divisorSet_card (X : ℝ) : ((divisorSet X).card : ℝ) ≤ modelDivisorCutoff X := by
  classical
  calc
    _ ≤ (⌊modelDivisorCutoff X⌋₊ : ℝ) := by
      unfold divisorSet
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    _ ≤ _ := Nat.floor_le (Real.exp_pos _).le

private theorem term_measurable {R : ℝ} {q : ℕ} [NeZero q] (ξ : DirichletCharacter ℂ q) (d : ℕ) :
    Measurable (padicTerm (R := R) ξ d) := by
  classical
  have he (x : PrimeCoordinates R) : ∃ n, congruent (d*q) x n := by
    obtain ⟨n, _, hn⟩ := positive_lift x (fun p => (d*q).factorization p.val.val)
    exact ⟨n, hn⟩
  unfold padicTerm
  apply (measurable_of_countable (term ξ d)).comp
  have h_eq : (representative (R := R) (d*q)) = fun x => Nat.find (he x) := by
    funext x
    exact dite_eq_left (he x)
  rw [h_eq]
  exact measurable_find he (measurable_congruent (d*q))

private theorem measurable_conjugateAt {j : ℕ} (ω : CubeVertex j) :
    Measurable (CubeSpec.conjugateAt ω) := by
  by_cases he : Even ω.card
  · have heq : CubeSpec.conjugateAt ω = (id : ℂ → ℂ) := by
      funext z
      exact ite_eq_left he
    rw [heq]
    exact measurable_id
  · have heq : CubeSpec.conjugateAt ω = (starRingEnd ℂ : ℂ → ℂ) := by
      funext z
      exact ite_eq_right he
    rw [heq]
    exact Complex.continuous_conj.measurable

private theorem conjugateAt_sum {j : ℕ} (ω : CubeVertex j) {ι : Type*}
    (s : Finset ι) (f : ι → ℂ) :
    CubeSpec.conjugateAt ω (∑ i ∈ s, f i) = ∑ i ∈ s, CubeSpec.conjugateAt ω (f i) := by
  by_cases he : Even ω.card <;> simp [CubeSpec.conjugateAt, he, conjugate]

private theorem tuple_weight_bound {j q : ℕ} [NeZero q] (X τ : ℝ)
    (ξ : DirichletCharacter ℂ q) (f : ArithmeticSequence) (hf : OneBounded f)
    (d : CubeVertex j → divisorSet X) (t : CubeVertex j → ℂ) (ht : ∀ ω, ‖t ω‖ ≤ 1) :
    ‖∏ ω, CubeSpec.conjugateAt ω
      (coefficient (modelCutoff X) ξ f τ (d ω) * t ω)‖ ≤
        modelDivisorCutoff X ^ Fintype.card (CubeVertex j) := by
  classical
  rw [norm_prod]
  calc
    _ ≤ ∏ _ω : CubeVertex j, modelDivisorCutoff X := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro ω _
      have hd := (Finset.mem_filter.mp (d ω).property)
      rw [norm_conjugateAt, norm_mul]
      refine ((mul_le_mul_of_nonneg_left (ht ω) (norm_nonneg _)).trans_eq (mul_one _)).trans ?_
      exact (coefficient_le _ _ ξ f hf hd.2.1).trans
        ((Nat.cast_le.mpr (Finset.mem_Icc.mp hd.1).2).trans (Nat.floor_le (Real.exp_pos _).le))
    _ = _ := by simp

open private padic_norm_term from MathGenome.Internal.LocalUniformity.LocalUniformity2026.TruncCube

private theorem truncated_error {j q : ℕ} [NeZero q] {X τ E Q : ℝ}
    (hX : 0 ≤ X) (ξ : DirichletCharacter ℂ q) (f : ArithmeticSequence) (hf : OneBounded f)
    (hq : q ∈ smoothNumbers (modelCutoff X)) (hQ : (q : ℝ) ≤ Q)
    (c : CubeTuple j) (a : CubeVertex j → ℕ)
    (hp : ∀ D : ℕ, 0 < D → (D : ℝ) ≤ Q * modelDivisorCutoff X ^ Fintype.card (CubeVertex j) →
      ∀ r : ℕ, ‖RealCubeSpec.progressionAverage X τ c D (r : ℤ) -
      realFactor X τ c / (D : ℂ)‖ ≤ E) :
    ‖(X : ℂ)⁻¹ * (∑ n ∈ centers X, CubePhaseSpec.oscillation τ c n *
        (∏ ω, CubeSpec.conjugateAt ω (truncated X ξ f τ (n + a ω)))) -
      realFactor X τ c * (∫ x : PrimeCoordinates (modelCutoff X),
        ∏ ω, CubeSpec.conjugateAt ω (padicTruncated X ξ f τ (shift x (a ω)))
        ∂Compatible.primeLaw (PadicSpec.cutoffPrimes (modelCutoff X)))‖ ≤
      E * (Q * modelDivisorCutoff X ^ (3 * Fintype.card (CubeVertex j))) := by
  classical
  let R := modelCutoff X
  let μ := Compatible.primeLaw (PadicSpec.cutoffPrimes R)
  let k := Fintype.card (CubeVertex j)
  let B := modelDivisorCutoff X
  let T := CubeVertex j → divisorSet X
  let w (d : T) (n : ℕ) := ∏ ω, CubeSpec.conjugateAt ω
    (coefficient R ξ f τ (d ω) * term ξ (d ω) (n + a ω))
  let F (d : T) (x : PrimeCoordinates R) := ∏ ω, CubeSpec.conjugateAt ω
    (coefficient R ξ f τ (d ω) * padicTerm ξ (d ω) (shift x (a ω)))
  have h₁ (n : ℕ) : (∏ ω, CubeSpec.conjugateAt ω (truncated X ξ f τ (n + a ω))) = ∑ d, w d n := by
    simp only [truncated, conjugateAt_sum]
    change (∏ ω, ∑ d ∈ divisorSet X, _) = _
    simp_rw [← Finset.sum_coe_sort (divisorSet X)]
    exact Fintype.prod_sum (κ := fun _ : CubeVertex j => divisorSet X) _
  have h₂ (x : PrimeCoordinates R) :
      (∏ ω, CubeSpec.conjugateAt ω (padicTruncated X ξ f τ (shift x (a ω)))) = ∑ d, F d x := by
    simp only [padicTruncated, conjugateAt_sum]
    change (∏ ω, ∑ d ∈ divisorSet X, _) = _
    simp_rw [← Finset.sum_coe_sort (divisorSet X)]
    exact Fintype.prod_sum (κ := fun _ : CubeVertex j => divisorSet X) _
  letI (p : PadicSpec.cutoffPrimes R) :
        IsProbabilityMeasure (@Compatible.haar p.val.val ⟨p.val.property⟩) :=
    @Compatible.Results.haarProbability p.val.val ⟨p.val.property⟩
  haveI : IsFiniteMeasure μ := by
    dsimp [μ, Compatible.primeLaw]
    infer_instance
  have hFi (d : T) : Integrable (F d) μ := by
    refine Integrable.of_bound ?_ (B ^ k)
      (Eventually.of_forall fun x => tuple_weight_bound X τ ξ f hf d _ (fun ω => padic_norm_term ξ _ _))
    exact (Finset.measurable_prod _ fun ω _ =>
      (measurable_conjugateAt ω).comp
        (measurable_const.mul ((term_measurable ξ _).comp (shift_measurable _)))).aestronglyMeasurable
  have hQ₀ : 0 ≤ Q := (Nat.cast_nonneg q).trans hQ
  have hBk : 0 ≤ B ^ k := pow_nonneg (Real.exp_pos _).le _
  have hE : 0 ≤ E := (norm_nonneg _).trans (hp q hq.1
    (hQ.trans (le_mul_of_one_le_right hQ₀ (one_le_pow₀ (Real.one_le_exp (by positivity))))) 0)
  change ‖_ - realFactor X τ c * (∫ x, _ ∂μ)‖ ≤ _
  simp_rw [h₁, h₂, Finset.mul_sum]
  rw [integral_finsetSum _ (fun d _ => hFi d), Finset.mul_sum, Finset.sum_comm,
    ← Finset.sum_sub_distrib]
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ _d : T, (Q * B ^ k) * (E * B ^ k) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
      let D := q * ∏ ω, (d ω : ℕ)
      have hd (ω : CubeVertex j) : (d ω : ℕ) ∈ smoothNumbers R :=
        (Finset.mem_filter.mp (d ω).property).2
      have hD : D ∈ smoothNumbers R := smooth_mul hq (smooth_prod _ _ fun ω _ => hd ω)
      have hDle : (D : ℝ) ≤ Q * B ^ k := by
        dsimp [D]
        push_cast
        refine mul_le_mul hQ ?_ (by positivity) hQ₀
        rw [show B ^ k = ∏ _ : CubeVertex j, B by simp [k]]
        exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun ω _ =>
          (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp (d ω).property).1).2).trans
            (Nat.floor_le (Real.exp_pos _).le)
      have hF : ∀ x n, congruent D x n → F d x = w d n := by
        intro x n hx
        apply Finset.prod_congr rfl
        intro ω _
        have hv : (d ω : ℕ) * q ∣ D := by
          rw [mul_comm]
          exact Nat.mul_dvd_mul_left _ (Finset.dvd_prod_of_mem _ (Finset.mem_univ ω))
        rw [TruncCube.padic_term_eq ξ (hd ω).1.ne' (smooth_mul (hd ω) hq).2
          (residue_shift_of_dvd hD.1.ne' hv hx (a ω))]
      have hw (n : ℕ) : w d (n % D) = w d n := by
        have hc : congruent D (diagonal R n) n := fun p => map_natCast _ _
        exact (hF _ _ (congruent_mod hc)).symm.trans (hF _ _ hc)
      have hwB (n : ℕ) : ‖w d n‖ ≤ B ^ k :=
        tuple_weight_bound X τ ξ f hf d _ fun ω => by
          unfold term
          split_ifs
          · exact ξ.norm_le_one _
          · simp
      rw [cylinder_integral hD (F d) (w d) hF]
      exact (weighted_error hX c hD.1 (w d) hw hwB (hp D hD.1 hDle)).trans
        (mul_le_mul_of_nonneg_right hDle (mul_nonneg hE hBk))
    _ ≤ B ^ k * ((Q * B ^ k) * (E * B ^ k)) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (mul_nonneg hQ₀ hBk) (mul_nonneg hE hBk))
      dsimp [T]
      rw [Fintype.card_fun, Nat.cast_pow, Fintype.card_coe]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (divisorSet_card X) _
    _ = _ := by rw [mul_comm (3 : ℕ), pow_mul]; ring

open private local_product_norm from MathGenome.Internal.LocalUniformity.LocalUniformity2026.TruncCube

private theorem local_integral_factorization {j q : ℕ} [NeZero q] (R τ : ℝ)
    (ξ : DirichletCharacter ℂ q) (f : ArithmeticSequence) (z : ℕ → ℂ)
    (c : CubeTuple j) (ha : ∀ ω : CubeVertex j, 0 ≤ CubeSpec.position c.1 c.2 ω) :
    (∫ x : PrimeCoordinates R,
      ∏ ω : CubeVertex j, CubeSpec.conjugateAt ω
        (localProduct ξ f τ z (shift x (CubeSpec.position c.1 c.2 ω).toNat))
      ∂Compatible.primeLaw (PadicSpec.cutoffPrimes R)) =
      ∏ p : PadicSpec.cutoffPrimes R,
        @PadicSpec.localCubeIntegral j p.val.val ⟨p.val.property⟩
          (@PadicSpec.localFactor q ξ f τ p.val.val ⟨p.val.property⟩ (z p.val.val)) c := by
  classical
  let S := PadicSpec.cutoffPrimes R
  let b (p : S) := @PadicSpec.localFactor q ξ f τ p.val.val ⟨p.val.property⟩ (z p.val.val)
  let g (p : S) := @PadicSpec.localCubeIntegrand j p.val.val ⟨p.val.property⟩ (b p) c
  letI (p : S) : IsProbabilityMeasure (@Compatible.haar p.val.val ⟨p.val.property⟩) :=
    @Compatible.Results.haarProbability p.val.val ⟨p.val.property⟩
  change (∫ x, _ ∂Compatible.primeLaw S) = ∏ p : S, _
  rw [show (fun x : PrimeCoordinates R => ∏ ω : CubeVertex j, CubeSpec.conjugateAt ω
    (localProduct ξ f τ z (shift x (CubeSpec.position c.1 c.2 ω).toNat))) =
    (fun x => ∏ p : S, g p (x p)) from ?_]
  · exact integral_fintype_prod_eq_prod g
  · funext x
    have hprod (ω : CubeVertex j) (v : S → ℂ) :
        CubeSpec.conjugateAt ω (∏ p, v p) = ∏ p, CubeSpec.conjugateAt ω (v p) := by
      by_cases he : Even ω.card <;> simp [CubeSpec.conjugateAt, he, conjugate]
    trans ∏ ω : CubeVertex j, ∏ p : S, CubeSpec.conjugateAt ω
      (b p (shift x (CubeSpec.position c.1 c.2 ω).toNat p))
    · exact Finset.prod_congr rfl fun ω _ => hprod ω _
    rw [Finset.prod_comm]
    apply Finset.prod_congr rfl
    intro p _
    unfold g PadicSpec.localCubeIntegrand
    apply Finset.prod_congr rfl
    intro ω _
    congr 2
    letI : Fact p.val.val.Prime := ⟨p.val.property⟩
    change x p + ((CubeSpec.position c.1 c.2 ω).toNat : ℤ_[p.val.val]) = _
    apply congrArg (fun t : ℤ_[p.val.val] => x p + t)
    exact_mod_cast Int.toNat_of_nonneg (ha ω)

private theorem norm_center_error {X : ℝ} (hX : 0 < X) (F G u : ℕ → ℂ)
    (hu : ∀ n, ‖u n‖ = 1) :
    ‖(X : ℂ)⁻¹ * (∑ n ∈ centers X, u n * F n) -
      (X : ℂ)⁻¹ * (∑ n ∈ centers X, u n * G n)‖ ≤
      (∑ n ∈ centers X, ‖F n - G n‖) / X := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hX, div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hX.le)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by
    rw [← mul_sub, norm_mul, hu, one_mul])

theorem separation : separationStatement := by
  classical
  intro j hj A C ε hε
  let k := Fintype.card (CubeVertex j)
  let bound (X : ℝ) := modelLog X ^ C * modelDivisorCutoff X ^ (3*k)
  have hb : ∀ δ : ℝ, 0 < δ → ∃ Y : ℝ, ∀ X ≥ Y, bound X ≤ X ^ δ :=
    fun δ hδ => eventually_atTop.mp (scale_subpower C (3*k) hδ)
  obtain ⟨s, K, X₀, hs, hK, hX₀, hp⟩ := RealCube.progression_bound j hj A bound hb
  have ht : Tendsto (fun X : ℝ => K * X ^ (-(s/2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show 0 < s/2 by positivity)).const_mul K
  filter_upwards [eventually_ge_atTop X₀, scale_subpower C (3*k) (show 0 < s/2 by positivity),
    ht.eventually_le_const (show 0 < ε/3 by positivity),
    ModelData.cutoff_eventually_gt C, TruncCube.truncation k (ε/3) (by positivity)]
    with X hX hbound hdecay hcut htrunc
  intro q _ ξ hξ hq f hf hmul h1 τ hτ z hz N c hN hc
  have hXpos : 0 < X := zero_lt_one.trans_le (hX₀.trans hX)
  let R := modelCutoff X
  have hqR : q ∈ smoothNumbers R :=
    ⟨Nat.pos_of_ne_zero (NeZero.ne _), fun p hp =>
      (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q))
        (Nat.dvd_of_mem_primeFactors hp))).trans (hq.trans hcut.le)⟩
  let a (ω : CubeVertex j) := (CubeSpec.position c.1 c.2 ω).toNat
  have ha₀ (ω : CubeVertex j) : 0 ≤ CubeSpec.position c.1 c.2 ω :=
    zero_le_one.trans ((CubeData.mem_cubes.mp hc) ω).1
  have ha (ω : CubeVertex j) : 1 ≤ a ω ∧ (a ω : ℝ) ≤ X + 1 := by
    obtain ⟨hl, hu⟩ := (CubeData.mem_cubes.mp hc) ω
    have he := Int.toNat_of_nonneg (ha₀ ω)
    have hval : (a ω : ℤ) = CubeSpec.position c.1 c.2 ω := he
    have hal : (1 : ℤ) ≤ (a ω : ℤ) := hval.symm ▸ hl
    have hau : (a ω : ℤ) ≤ (N : ℤ) := hval.symm ▸ hu
    exact ⟨by exact_mod_cast hal, (by exact_mod_cast hau : (a ω : ℝ) ≤ N).trans hN⟩
  let e : Fin k ≃ CubeVertex j := (Fintype.equivFin _).symm
  have hprod (v : CubeVertex j → ℂ) :
      productTerm (fun i : Fin k => decide (¬ Even (e i).card)) (fun i => v (e i)) =
        ∏ ω, CubeSpec.conjugateAt ω (v ω) := by
    unfold productTerm
    trans ∏ i : Fin k, CubeSpec.conjugateAt (e i) (v (e i))
    · apply Finset.prod_congr rfl
      intro i _
      by_cases he : Even (e i).card <;> simp [he, CubeSpec.conjugateAt]
    · exact e.prod_comp (fun ω => CubeSpec.conjugateAt ω (v ω))
  obtain ⟨hZ, hH⟩ := htrunc ξ hξ hqR.2 f hf hmul ⟨1, by norm_num, by simp [h1]⟩
    τ z hz (a ∘ e) (fun i => ha (e i)) (fun i => decide (¬ Even (e i).card))
  simp only [Function.comp_apply] at hZ hH
  have hza (n : ℕ) := hprod (fun ω => localModel (modelCutoff X) ξ f τ (n + a ω))
  have hzb (n : ℕ) := hprod (fun ω => truncated X ξ f τ (n + a ω))
  have hha (x : PrimeCoordinates (modelCutoff X)) :=
    hprod (fun ω => localProduct ξ f τ z (shift x (a ω)))
  have hhb (x : PrimeCoordinates (modelCutoff X)) :=
    hprod (fun ω => padicTruncated X ξ f τ (shift x (a ω)))
  simp only [hza, hzb] at hZ
  simp only [hha, hhb] at hH
  let Q := modelLog X ^ C
  let B := modelDivisorCutoff X
  have hB : 1 ≤ B := Real.one_le_exp (by positivity)
  have hQ : 0 ≤ Q := (Nat.cast_nonneg q).trans hq
  have htuple := truncated_error hXpos.le ξ f hf hqR hq c a
    (E := K * X ^ (-s)) (fun D hD hDle r => hp X τ N D r c hX hτ hN hc hD
      (hDle.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) hQ)))
  have hsmall : K * X ^ (-s) * (Q * B ^ (3*k)) ≤ ε / 3 := by
    refine (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ K * X ^ (-s))).trans ?_
    rw [mul_assoc, ← Real.rpow_add hXpos, show -s + s/2 = -(s/2) by ring]
    exact hdecay
  let μ := Compatible.primeLaw (PadicSpec.cutoffPrimes R)
  let U (x : PrimeCoordinates R) :=
    ∏ ω, CubeSpec.conjugateAt ω (localProduct ξ f τ z (shift x (a ω)))
  let V (x : PrimeCoordinates R) :=
    ∏ ω, CubeSpec.conjugateAt ω (padicTruncated X ξ f τ (shift x (a ω)))
  letI (p : PadicSpec.cutoffPrimes R) :
        IsProbabilityMeasure (@Compatible.haar p.val.val ⟨p.val.property⟩) :=
    @Compatible.Results.haarProbability p.val.val ⟨p.val.property⟩
  haveI : IsFiniteMeasure μ := by
    dsimp [μ, Compatible.primeLaw]
    infer_instance
  have hUi : Integrable U μ := by
    refine Integrable.of_bound (Finset.measurable_prod _ (fun ω _ =>
      (measurable_conjugateAt ω).comp
        ((local_product_measurable ξ f τ z).comp (shift_measurable _)))).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun ω _ =>
      (norm_conjugateAt ω _).trans_le (local_product_norm ξ f τ hf z hz _)
  have hVi : Integrable V μ := by
    refine Integrable.of_bound (Finset.measurable_prod _ (fun ω _ =>
      (measurable_conjugateAt ω).comp
        ((padic_trunc_measurable ξ f τ X).comp (shift_measurable _)))).aestronglyMeasurable
      (((divisorSet X).card * B) ^ k) (Eventually.of_forall fun x => ?_)
    rw [norm_prod, show (((divisorSet X).card : ℝ) * B) ^ k =
      ∏ _ : CubeVertex j, ((divisorSet X).card : ℝ) * B by simp [k]]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro ω _
    rw [norm_conjugateAt]
    refine (norm_sum_le _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro d hd
    have hm := Finset.mem_filter.mp hd
    rw [norm_mul]
    refine ((mul_le_mul_of_nonneg_left (padic_norm_term ξ d _) (norm_nonneg _)).trans_eq (mul_one _)).trans ?_
    exact (coefficient_le R τ ξ f hf hm.2.1).trans
      ((Nat.cast_le.mpr (Finset.mem_Icc.mp hm.1).2).trans (Nat.floor_le (Real.exp_pos _).le))
  have hH' : ‖realFactor X τ c * (∫ x, V x ∂μ) -
      realFactor X τ c * (∫ x, U x ∂μ)‖ ≤ ε/3 := by
    rw [← mul_sub, norm_mul]
    refine (mul_le_mul_of_nonneg_right (CubePhase.norm_realFactor_le_one hXpos hc τ)
      (norm_nonneg _)).trans ?_
    rw [one_mul, norm_sub_rev, ← integral_sub hUi hVi]
    exact (norm_integral_le_integral_norm _).trans hH
  have hm : (∑ n ∈ centers X, ∏ ω : CubeVertex j, CubeSpec.conjugateAt ω
        (modelSequence R f ξ τ (n + a ω))) =
      ∑ n ∈ centers X, CubePhaseSpec.oscillation τ c n *
        ∏ ω : CubeVertex j, CubeSpec.conjugateAt ω (localModel R ξ f τ (n + a ω)) :=
    Finset.sum_congr rfl fun n _ => model_cube_eq R τ ξ f c n ha₀
  rw [hm, ← local_integral_factorization R τ ξ f z c ha₀]
  let F (n : ℕ) := ∏ ω, CubeSpec.conjugateAt ω (localModel R ξ f τ (n+a ω))
  let G (n : ℕ) := ∏ ω, CubeSpec.conjugateAt ω (truncated X ξ f τ (n+a ω))
  let M (g : ℕ → ℂ) := (X : ℂ)⁻¹ * ∑ n ∈ centers X, CubePhaseSpec.oscillation τ c n * g n
  change ‖M F - realFactor X τ c * (∫ x, U x ∂μ)‖ ≤ ε
  have hZ' : ‖M F - M G‖ ≤ ε/3 :=
    (norm_center_error hXpos F G _ (fun n => by
      unfold CubePhaseSpec.oscillation
      rw [Complex.norm_exp]
      simp [Complex.mul_re])).trans hZ
  have hmid : ‖M G - realFactor X τ c * (∫ x, V x ∂μ)‖ ≤ ε/3 := htuple.trans hsmall
  calc
    _ ≤ ‖M F - M G‖ + ‖M G - realFactor X τ c * (∫ x, V x ∂μ)‖ +
        ‖realFactor X τ c * (∫ x, V x ∂μ) - realFactor X τ c * (∫ x, U x ∂μ)‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) le_rfl)
    _ ≤ _ := by linarith

end
end LocalUniformity.FactorSeparation
