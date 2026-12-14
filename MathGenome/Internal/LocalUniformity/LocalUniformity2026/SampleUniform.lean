import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SampleUniform
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Responses
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bern
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Net
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace LocalUniformity.SampleUniform

open ResponsesSpec SampleUniformSpec

noncomputable section

private theorem clipped_mem {primes : Finset ℕ} {m N : ℕ} {s : Sample primes m}
    {ρ : Residues primes} {W : ℕ → ℝ} {a : Rows primes} {D₀ D₁ : ℝ}
    (h₀ : 1 ≤ D₀) (h₁ : 1 ≤ D₁)
    (q : Label primes) (r : Fin q.val) (S : Set IntegerSequence) :
    clippedResponse N s ρ W a D₀ D₁ q r S ∈ Set.Icc 0 (8 * D₀ * D₁) := by
  unfold clippedResponse massConstant
  have hk : 0 ≤ 4 * 2 * D₀ * D₁ := by positivity
  refine ⟨le_min hk ?_, by norm_num⟩
  let T := (fun B => ‖empiricalResponse N s ρ W a q r B‖) '' S
  change 0 ≤ sSup T
  by_cases hb : BddAbove T
  · by_cases he : T.Nonempty
    · obtain ⟨v, B, hB, rfl⟩ := he
      exact (norm_nonneg _).trans (le_csSup hb ⟨B, hB, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp he, Real.sSup_empty]
  · rw [csSup_of_not_bddAbove hb, Real.sSup_empty]

private theorem average_mem {n : ℕ} {f : Fin n → ℝ} {U : ℝ} (hn : 0 < n)
    (hf : ∀ r, f r ∈ Set.Icc 0 U) :
    (n : ℝ)⁻¹ * ∑ r, f r ∈ Set.Icc 0 U := by
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => (hf r).1), ?_⟩
  calc
    _ ≤ (n : ℝ)⁻¹ * ∑ _ : Fin n, U :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => (hf r).2) (by positivity)
    _ = U := by
      simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt (Nat.cast_pos.mpr hn : (0:ℝ) < n)]

private theorem integral_uniform_fin {n : ℕ} (f : Fin n → ℝ) :
    ∫ r, f r ∂uniformOn (Set.univ : Set (Fin n)) = (n : ℝ)⁻¹ * ∑ r, f r := by
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp [Measure.real, uniformOn_univ, div_eq_mul_inv]

private theorem joined_sampled {primes : Finset ℕ} {m : ℕ} (s : Sample primes m)
    (x : InsideResidues s) (y y' : OutsideResidues s) (j : Fin m) :
    joinResidues x y (s j) = joinResidues x y' (s j) := by
  have hj : ¬ absent s (s j) := fun hh => hh ⟨j, rfl⟩
  simp [joinResidues, hj]

theorem conditional : conditionalStatement := by
  classical
  intro primes P ν hband m N s W a D₀ D₁ ξ h₀ h₁ hξ hξ₁ tests x
  have hp : ∀ q : Label primes, 0 < q.val := fun q => (hband.2 q.val q.prop).1.pos
  have : ∀ q : Outside s, Nonempty (Fin q.val.val) := fun q => ⟨⟨0, hp q.val⟩⟩
  let μ := outsideMeasure s
  have : IsProbabilityMeasure μ := by
    dsimp [μ, outsideMeasure]
    infer_instance
  let M : ℝ := primes.card
  have hM : 0 < M := by
    change 0 < (primes.card : ℝ)
    apply Nat.cast_pos.mpr
    by_contra! hh
    have hempty := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hh)
    have hs := hband.1.2
    rw [hempty, Finset.sum_empty] at hs
    norm_num at hs
  let d := D₀ * D₁
  let b := 16 * d / M
  let v := M * b ^ 2
  have hd : 1 ≤ d := one_le_mul_of_one_le_of_one_le h₀ h₁
  have hb : 0 < b := by dsimp [b]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  let y₀ : OutsideResidues s := fun q => ⟨0, hp q.val⟩
  let Z := fun (q : Outside s) (r : Fin q.val.val) =>
    clippedResponse N s (joinResidues x y₀) W a D₀ D₁ q.val r (tests q.val r)
  have hZ (y : OutsideResidues s) (q : Outside s) (r : Fin q.val.val) :
      clippedResponse N s (joinResidues x y) W a D₀ D₁ q.val r (tests q.val r) = Z q r := by
    unfold Z clippedResponse
    simp only [Responses.empiricalResponse_congr primes m N s (joinResidues x y)
      (joinResidues x y₀) a a W q.val r _ (joined_sampled s x y y₀) (fun _ => rfl)]
  let avg := fun q : Outside s => (q.val.val : ℝ)⁻¹ * ∑ r, Z q r
  let f := fun (q : Outside s) (r : Fin q.val.val) => ν q.val.val * (Z q r - avg q)
  let Y := fun (q : Outside s) (y : OutsideResidues s) => f q (y q)
  have hmeas (q : Outside s) : Measurable (f q) := measurable_of_finite _
  have hind : iIndepFun Y μ := iIndepFun_pi fun q => (hmeas q).aemeasurable
  have hmean (q : Outside s) : ∫ y, Y q y ∂μ = 0 := by
    calc
      _ = ∫ r, f q r ∂uniformOn (Set.univ : Set (Fin q.val.val)) :=
        integral_comp_eval (μ := fun q : Outside s => uniformOn (Set.univ : Set (Fin q.val.val)))
          (i := q) (hmeas q).aestronglyMeasurable
      _ = 0 := by
        dsimp [f]
        rw [integral_const_mul, integral_sub Integrable.of_finite (integrable_const _),
          integral_uniform_fin, integral_const]
        simp [avg]
  have hY (q : Outside s) (y : OutsideResidues s) : ‖Y q y‖ ≤ b := by
    have hz (r : Fin q.val.val) : Z q r ∈ Set.Icc 0 (8 * D₀ * D₁) :=
      clipped_mem h₀ h₁ q.val r _
    have ha := average_mem (hp q.val) hz
    have hν := hband.1.1 q.val.val q.val.prop
    have hu := (hband.2 q.val.val q.val.prop).2.2.2.2
    have hdiff : |Z q (y q) - avg q| ≤ 8 * D₀ * D₁ :=
      abs_le.mpr ⟨by linarith [(hz (y q)).1, ha.2], by linarith [(hz (y q)).2, ha.1]⟩
    change ‖ν q.val.val * (Z q (y q) - avg q)‖ ≤ b
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hν]
    calc
      _ ≤ (2 / M) * (8 * D₀ * D₁) :=
        mul_le_mul hu hdiff (abs_nonneg _) (by positivity)
      _ = b := by dsimp [b, d]; ring
  have hvar : (∑ q : Outside s, ∫ y, ‖Y q y‖ ^ 2 ∂μ) ≤ v := by
    calc
      _ ≤ ∑ _q : Outside s, b ^ 2 := by
        apply Finset.sum_le_sum
        intro q _
        calc
          _ ≤ ∫ _y, b ^ 2 ∂μ := integral_mono Integrable.of_finite (integrable_const _) fun y =>
            pow_le_pow_left₀ (norm_nonneg _) (hY q y) _
          _ = b ^ 2 := by simp
      _ ≤ v := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, v]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        have hc := Fintype.card_le_of_injective
          (fun q : Outside s => q.val) Subtype.val_injective
        rw [Fintype.card_coe] at hc
        change (Fintype.card (Outside s) : ℝ) ≤ (primes.card : ℝ)
        exact_mod_cast hc
  have hbern := Bern.real μ Y hind (fun q => measurable_of_finite _) hmean
    b v ξ hb.le hv.le hξ ⟨fun q => Filter.Eventually.of_forall (hY q), hvar⟩
  have hsum (y : OutsideResidues s) :
      discrepancy N ν s (joinResidues x y) W a D₀ D₁ tests = ∑ q, Y q y := by
    unfold discrepancy
    apply Finset.sum_congr rfl
    intro q _
    simp only [hZ, Y, f, avg, joinResidues, dite_eq_left q.prop]
  simp_rw [hsum]
  change μ.real _ ≤ _
  refine hbern.trans ?_
  have hmin : ξ ^ 2 / v ≤ ξ / b := by
    have heq : M * b = 16 * d := by dsimp [b]; field_simp
    rw [div_le_div_iff₀ hv hb]
    change ξ ^ 2 * b ≤ ξ * (M * b ^ 2)
    rw [pow_two b, ← mul_assoc M b b, heq]
    have hh : ξ ≤ 16 * d := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (mul_nonneg hξ.le hb.le)]
  rw [BernSpec.tailBound, ite_eq_right (not_or_intro hb.ne' hv.ne'), min_eq_left hmin, tail]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  apply le_of_eq
  dsimp [v, b, d, M] at *
  field_simp
  ring

theorem residueMeasure_singleton {primes : Finset ℕ} (ρ : Residues primes) :
    (residueMeasure primes).real {ρ} = residueLaw primes ρ := by
  classical
  have h : ({ρ} : Set (Residues primes)) = Set.pi Set.univ (fun q => {ρ q}) := by
    ext x
    simp [funext_iff]
  rw [h, Measure.real, residueMeasure, Measure.pi_pi, ENNReal.toReal_prod]
  simp [uniformOn_univ, residueLaw, div_eq_mul_inv]

/-- A net on the first L progression coordinates applies to every grid
inside a window of at most L integers. -/
theorem net_on_grid {S : Set IntegerSequence} {L K N p : ℕ} {ζ : ℝ}
    {center : Fin K → IntegerSequence}
    (hnet : NetSpec.IsInternalNet S (-1) L ζ center)
    (hN : N ≤ L) (r : Fin p) {a : IntegerSequence} (ha : a ∈ S) :
    ∃ j : Fin K, ∀ i ∈ grid N p r,
      ‖a (progressionIndex p i) - center j (progressionIndex p i)‖ ≤ ζ := by
  obtain ⟨j, hj⟩ := hnet.2 a ha
  refine ⟨j, fun i hi => ?_⟩
  have hiN : i ≤ N := (Finset.mem_Icc.mp ((Finset.mem_filter.mp hi).1)).2
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp ((Finset.mem_filter.mp hi).1)).1
  have hib : (i - 1) / p < L := (Nat.div_le_self _ _).trans_lt (by omega)
  simpa [progressionIndex] using hj ⟨(i - 1) / p, hib⟩

/-- Assigning a single center to each sampled row gives that same row
in the empirical distribution, even when a label is repeated. -/
theorem netRows_eq_of_sampled {primes : Finset ℕ} {m K : ℕ}
    (s : Sample primes m) (center : Fin K → IntegerSequence) (j : Fin m → Fin K)
    (p : Label primes) (hp : ¬ absent s p) (a : IntegerSequence)
    (ha : ∀ x, s x = p → center (j x) = a) :
    netRows s center j p = a := by
  classical
  ext i
  let J := Finset.univ.filter fun x => s x = p
  have hJ : J.Nonempty := by
    obtain ⟨x, hx⟩ := Classical.not_not.mp hp
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  change ((J.card : ℝ)⁻¹ : ℝ) • ∑ x ∈ J, center (j x) i = a i
  have hs : (∑ x ∈ J, center (j x) i) = ∑ _x ∈ J, a i :=
    Finset.sum_congr rfl fun x hx => congrFun (ha x (Finset.mem_filter.mp hx).2) i
  have hJ0 : (J.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hJ).ne'
  rw [hs, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hJ0, one_smul]

private theorem fixed_list {primes : Finset ℕ} {P : ℝ} {ν : ℕ → ℝ}
    (hband : QuantSpec.PrimeBandLaw P primes ν) {m N : ℕ} (s : Sample primes m)
    (W : ℕ → ℝ) (a : Rows primes) (D₀ D₁ ξ : ℝ) (h₀ : 1 ≤ D₀) (h₁ : 1 ≤ D₁)
    (hξ : 0 < ξ) (hξ₁ : ξ ≤ 1) (tests : (q : Label primes) → Fin q.val → Set IntegerSequence) :
    (residueMeasure primes).real {ρ | ξ < |discrepancy N ν s ρ W a D₀ D₁ tests|} ≤
      tail primes.card D₀ D₁ ξ := by
  classical
  let μ := fun q : Label primes => uniformOn (Set.univ : Set (Fin q.val))
  have (q : Label primes) : Nonempty (Fin q.val) :=
    ⟨⟨0, (hband.2 q.val q.prop).1.pos⟩⟩
  have (q : Label primes) : IsProbabilityMeasure (μ q) := by dsimp [μ]; infer_instance
  let νin := Measure.pi fun q : Inside s => μ q.val
  have : IsProbabilityMeasure νin := by dsimp [νin]; infer_instance
  have : IsProbabilityMeasure (outsideMeasure s) := by
    dsimp [outsideMeasure]
    infer_instance
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun q : Label primes => Fin q.val) (absent s)
  have he : MeasurePreserving e.symm ((outsideMeasure s).prod νin) (residueMeasure primes) :=
    (measurePreserving_piEquivPiSubtypeProd μ (absent s)).symm e
  let A : Set (Residues primes) := {ρ | ξ < |discrepancy N ν s ρ W a D₀ D₁ tests|}
  have hA : MeasurableSet A := Set.toFinite A |>.measurableSet
  have ht : 0 ≤ tail (primes.card : ℝ) D₀ D₁ ξ := by unfold tail; positivity
  change (residueMeasure primes).real A ≤ _
  rw [Measure.real, ← he.map_eq, Measure.map_apply e.symm.measurable hA]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ?_).trans_eq (ENNReal.toReal_ofReal ht)
  rw [Measure.prod_apply_symm (e.symm.measurable hA)]
  calc
    _ ≤ ∫⁻ _x, ENNReal.ofReal (tail primes.card D₀ D₁ ξ) ∂νin := by
      apply lintegral_mono
      intro x
      let S : Set (OutsideResidues s) := {y | ξ < |discrepancy N ν s (joinResidues x y) W a D₀ D₁ tests|}
      change outsideMeasure s S ≤ _
      have h := ENNReal.ofReal_le_ofReal
        (conditional primes P ν hband m N s W a D₀ D₁ ξ h₀ h₁ hξ hξ₁ tests x)
      rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ S)] at h
    _ = _ := by simp

theorem union : unionStatement := by
  classical
  intro primes P ν hband m L K center W tests D₀ D₁ ξ h₀ h₁ hξ hξ₁
  have (q : Label primes) : Nonempty (Fin q.val) :=
    ⟨⟨0, (hband.2 q.val q.prop).1.pos⟩⟩
  have : IsProbabilityMeasure (residueMeasure primes) := by
    dsimp [residueMeasure]
    infer_instance
  let F := fun (z : Fin L × Sample primes m × (Fin m → Fin K)) =>
    {ρ : Residues primes | ξ < |discrepancy (z.1.val + 1) ν z.2.1 ρ (W z.1)
        (netRows z.2.1 center z.2.2) D₀ D₁ (tests z.1)|}
  have hF : exceptional m L ν W tests center D₀ D₁ ξ = ⋃ z, F z := by
    ext ρ
    simp only [exceptional, Set.mem_ofPred_eq, Set.mem_iUnion, F]
    constructor
    · rintro ⟨n, s, j, hj⟩
      exact ⟨⟨n, s, j⟩, hj⟩
    · rintro ⟨⟨n, s, j⟩, hj⟩
      exact ⟨n, s, j, hj⟩
  rw [hF]
  refine (measureReal_iUnion_fintype_le F).trans ?_
  calc
    _ ≤ ∑ _z : Fin L × Sample primes m × (Fin m → Fin K), tail primes.card D₀ D₁ ξ :=
      Finset.sum_le_sum fun z _ => fixed_list hband z.2.1 (W z.1) (netRows z.2.1 center z.2.2)
        D₀ D₁ ξ h₀ h₁ hξ hξ₁ (tests z.1)
    _ = _ := by simp [Sample, Label, Fintype.card_prod, mul_assoc]


private theorem family_bound (hproduct : NetSpec.productStatement)
    {k factors : ℕ} {t C : ℝ} {S : Set IntegerSequence}
    (hC : 0 < C) (ht : 1 ≤ t) (htf : (max 1 factors : ℕ) ≤ t)
    (hS : ControlledFamilyAt k factors t C S) :
    ∀ a ∈ S, ControlledSpec.IsTestAt.{0,0} k t (C + 1) a := by
  intro a ha
  rcases hS a ha with h | ⟨f, hf, hfun⟩
  · exact Controlled.test_exponent_increase k t C (C + 1) a ht (by linarith) h
  let b : ℝ := ((max 1 factors : ℕ) : ℝ)
  have hb : 1 ≤ b := by dsimp [b]; exact_mod_cast le_max_left 1 factors
  have hbt : b ≤ t := htf
  have hft : (factors : ℝ) ≤ t := (show (factors : ℝ) ≤ b by
    dsimp [b]; exact_mod_cast le_max_right 1 factors).trans hbt
  have htpos : 0 < t := by linarith
  have hp : 1 ≤ t ^ C := Real.one_le_rpow ht hC.le
  have he : 1 ≤ Real.exp (t ^ C) := Real.one_le_exp (by positivity)
  obtain ⟨G, j, hj, X, d, V, F, hd, hM, hL, hF⟩ :=
    hproduct k factors (t ^ C) (Real.exp (t ^ C)) (Real.exp (t ^ C)) f
      (by positivity) he he hf
  have ht' : t ^ (C + 1) = t ^ C * t := by rw [Real.rpow_add htpos, Real.rpow_one]
  have hm' : Real.exp (t ^ C) ≤ Real.exp (t ^ (C + 1)) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht (by linarith))
  have hl' : b * Real.exp (t ^ C) ≤ Real.exp (t ^ (C + 1)) := by
    have hx : (b - 1) ≤ t ^ C * (t - 1) := by
      calc
        b - 1 ≤ t - 1 := by linarith
        _ ≤ t ^ C * (t - 1) := le_mul_of_one_le_left (by linarith) hp
    calc
      _ ≤ Real.exp (t ^ C * (t - 1)) * Real.exp (t ^ C) :=
        mul_le_mul_of_nonneg_right ((by linarith [Real.add_one_le_exp (t ^ C * (t - 1))])) (by positivity)
      _ = _ := by rw [← Real.exp_add, ht']; congr 1; ring
  have hfun' : a = fun n => ∏ j, f j n := funext hfun
  rw [hfun']
  refine ⟨G, j, hj, X, d, V, F, hd.trans ?_, ?_, hL.trans hl', hF⟩
  · rw [ht']
    simpa only [mul_comm (factors : ℝ) (t ^ C)] using
      mul_le_mul_of_nonneg_left hft (Real.rpow_nonneg htpos.le C)
  · intro x y z
    obtain ⟨q, hq, hh⟩ := hM x y z
    exact ⟨q, hq, hh.trans hm'⟩

private theorem exp_le_short_power {ι : Type*} {l : Filter ι} {t h P : ι → ℝ}
    (hs : QuantSpec.GrowthRegime l t h P) (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, Real.exp (t i ^ C) ≤ h i ^ ε := by
  have hsmall := (Quant.exponential_subpower l t h P hs C).2.eventually_le_const hε
  filter_upwards [hsmall, hs.2.1] with i hi hh
  change Real.log (Real.exp (t i ^ C)) / Real.log (h i) ≤ ε at hi
  rw [Real.log_exp, div_le_iff₀ (Real.log_pos hh.1)] at hi
  simpa [Real.rpow_def_of_pos (zero_lt_one.trans hh.1), mul_comm] using Real.exp_le_exp.mpr hi

private theorem constant_exp_pow_le {t F K : ℝ} (ht : 1 ≤ t) (hF : 0 ≤ F) (hK : 0 ≤ K) (n : ℕ)
    (h : K + n ≤ t) : K * Real.exp (t ^ F) ^ n ≤ Real.exp (t ^ (F + 1)) := by
  calc
    _ ≤ Real.exp K * Real.exp (t ^ F) ^ n := by
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp K]) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.rpow_add (by positivity), Real.rpow_one]
      apply Real.exp_le_exp.mpr
      have htF := Real.one_le_rpow ht hF
      have hKt := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ t ^ F)
      nlinarith [mul_nonneg hK (sub_nonneg.mpr htF)]

private theorem count_tail {L M K m B : ℕ} {P R T e : ℝ}
    (hR : 4 ≤ R) (hBr : 2 * ((B : ℝ) + 2) ≤ R) (hP : R ^ 8 ≤ P)
    (hm : (m : ℝ) ≤ P / R ^ 4) (hT : P / R ≤ T) (he : e ≤ R)
    (hL : Real.log (L : ℝ) ≤ B * R) (hM : Real.log (M : ℝ) ≤ 2 * R)
    (hK : Real.log (K : ℝ) ≤ R) :
    (L : ℝ) * (M : ℝ) ^ m * (K : ℝ) ^ m * (2 * Real.exp (-T)) ≤ Real.exp (-e) := by
  have hR0 : 0 < R := by linarith
  have hP0 : 0 ≤ P := (pow_nonneg hR0.le _).trans hP
  have hR3 : R ^ 3 ≤ P := (pow_le_pow_right₀ (by linarith : 1 ≤ R) (by norm_num : 3 ≤ 8)).trans hP
  have hL' : ((B : ℝ) + 2) * R ≤ P / (2 * R) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (2 * ((B : ℝ) + 2)) * R ^ 2 := by ring
      _ ≤ R * R ^ 2 := mul_le_mul_of_nonneg_right hBr (by positivity)
      _ ≤ P := by simpa [pow_succ, mul_comm] using hR3
  have hm' : (m : ℝ) * (Real.log (M : ℝ) + Real.log (K : ℝ)) ≤ P / (2 * R) := by
    have hmr : (m : ℝ) * (3 * R) ≤ (P / R ^ 4) * (3 * R) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    refine (mul_le_mul_of_nonneg_left (by linarith [hM, hK]) (Nat.cast_nonneg _)).trans
      (hmr.trans ?_)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hr2 : 6 ≤ R ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hr2 (show 0 ≤ P * R ^ 2 by positivity)
    nlinarith only [hmul]
  have hlog2 : Real.log 2 ≤ R := by
    linarith [Real.log_le_sub_one_of_pos (x := 2) (by norm_num)]
  have hsum : Real.log 2 + Real.log (L : ℝ) +
      (m : ℝ) * (Real.log (M : ℝ) + Real.log (K : ℝ)) + e ≤ T := by
    have hdiv : P / (2 * R) + P / (2 * R) = P / R := by ring
    linarith
  calc
    _ = 2 * (L : ℝ) * (M : ℝ) ^ m * (K : ℝ) ^ m * Real.exp (-T) := by ring
    _ ≤ Real.exp (Real.log 2) * Real.exp (Real.log (L : ℝ)) *
          Real.exp (Real.log (M : ℝ)) ^ m * Real.exp (Real.log (K : ℝ)) ^ m * Real.exp (-T) := by
      gcongr <;> exact Real.le_exp_log _
    _ = Real.exp (Real.log 2 + Real.log (L : ℝ) +
          (m : ℝ) * (Real.log (M : ℝ) + Real.log (K : ℝ)) - T) := by
      simp only [← Real.exp_nat_mul, ← Real.exp_add, sub_eq_add_neg]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

private theorem uniform_of_net.{u} (hnet : NetSpec.controlledNetStatement.{u})
    (hproduct : NetSpec.productStatement) : uniformStatement.{u} := by
  intro ι l t h P X primes ν hscale A factor C hA hfactor hC D₀ D₁ hcut
    k factors B L S hL hS
  obtain ⟨hs, C₀, hC₀, hband⟩ := hscale
  let F := max A (max C C₀)
  let U : ℝ := 1000 * factor
  let J : ℝ := 2048 * U ^ 2 + 200 * U
  let ξ := fun i => Real.exp (-(t i ^ A)) / U
  let ζ := fun i => mesh (D₀ i) (D₁ i) (ξ i)
  let den := fun i => 2048 * (D₀ i * D₁ i) ^ 2 * ((ξ i)⁻¹) ^ 2 * Real.exp (t i ^ C₀)
  have hU : 1 ≤ U := by dsimp [U]; linarith
  have hF : 0 < F := hA.trans_le (le_max_left _ _)
  have hsize : ∀ᶠ i in l, (0 < ξ i ∧ ξ i ≤ 1) ∧ (0 < ζ i ∧ ζ i ≤ 1) ∧
      (ζ i)⁻¹ ≤ Real.exp (t i ^ (F + 1)) ∧ den i ≤ Real.exp (t i ^ (F + 1)) := by
    filter_upwards [hcut, hs.1.eventually_ge_atTop (max 1 (J + 7))] with i hcut hi
    obtain ⟨h₀, hD₀, h₁, hD₁⟩ := hcut
    have ht : 1 ≤ t i := (le_max_left _ _).trans hi
    have htJ : J + 7 ≤ t i := (le_max_right _ _).trans hi
    let Q := Real.exp (t i ^ F)
    have hQC : Real.exp (t i ^ C) ≤ Q :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht
        ((le_max_left C C₀).trans (le_max_right _ _)))
    have hQC₀ : Real.exp (t i ^ C₀) ≤ Q :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht
        ((le_max_right C C₀).trans (le_max_right _ _)))
    have hQA : Real.exp (t i ^ A) ≤ Q :=
      Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht (le_max_left _ _))
    have hξ0 : 0 < ξ i := by dsimp [ξ]; positivity
    have hξ1 : ξ i ≤ 1 := by
      apply (div_le_iff₀ (zero_lt_one.trans_le hU)).mpr
      rw [one_mul]
      exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (by linarith) _))).trans hU
    have hζ0 : 0 < ζ i := by dsimp [ζ, mesh, massConstant]; positivity
    have hζ1 : ζ i ≤ 1 := by
      dsimp [ζ, mesh, massConstant]
      apply (div_le_iff₀ (by positivity)).mpr
      have hk := one_le_mul_of_one_le_of_one_le h₀ h₁
      nlinarith
    have hinv : (ξ i)⁻¹ ≤ U * Q := by
      dsimp [ξ]
      rw [inv_div, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
      exact mul_le_mul_of_nonneg_left hQA (by positivity)
    refine ⟨⟨hξ0, hξ1⟩, ⟨hζ0, hζ1⟩, ?_, ?_⟩
    · calc
        _ = 200 * D₀ i * D₁ i * (ξ i)⁻¹ := by
          dsimp [ζ, mesh, massConstant]; rw [inv_div, div_eq_mul_inv]; ring
        _ ≤ 200 * Q * Q * (U * Q) := by
          gcongr <;> first | exact hD₀.trans hQC | exact hD₁.trans hQC
        _ = (200 * U) * Q ^ 3 := by ring
        _ ≤ _ := constant_exp_pow_le ht hF.le (by positivity) 3 (by dsimp [J] at htJ; norm_num; nlinarith [sq_nonneg U])
    · calc
        _ ≤ 2048 * (Q * Q) ^ 2 * (U * Q) ^ 2 * Q := by
          dsimp only [den]
          gcongr <;> first | exact hD₀.trans hQC | exact hD₁.trans hQC
        _ = (2048 * U ^ 2) * Q ^ 7 := by ring
        _ ≤ _ := constant_exp_pow_le ht hF.le (by positivity) 7 (by dsimp [J] at htJ; norm_num; linarith)
  have htest : ∃ C' : ℝ, 0 < C' ∧ ∀ᶠ i in l,
      ∀ a ∈ S i, ControlledSpec.IsTestAt.{0,0} k (t i) C' a := by
    refine ⟨C + 1, by linarith, ?_⟩
    filter_upwards [hS, hs.1.eventually_ge_atTop (max 1 ((max 1 factors : ℕ) : ℝ))] with i hi ht
    exact family_bound hproduct hC ((le_max_left _ _).trans ht) ((le_max_right _ _).trans ht) hi
  obtain ⟨Cn, hCn, hcenter⟩ := hnet l t h P ζ L (-1) k S hs ⟨B, hL⟩
    (hsize.mono fun _ hi => hi.2.1)
    ⟨F + 1, by linarith, hsize.mono fun _ hi => by rw [abs_of_pos (inv_pos.mpr hi.2.1.1)]; exact hi.2.2.1⟩
    htest
  let IsNet (i : ι) {K : ℕ} (center : Fin K → IntegerSequence) :=
    NetSpec.IsInternalNet (S i) (-1) (L i) (ζ i) center ∧
      Real.log (K : ℝ) ≤ Real.exp (t i ^ Cn)
  have hselect (i : ι) : ∃ (K : ℕ) (center : Fin K → IntegerSequence),
      (∃ (K' : ℕ) (c : Fin K' → IntegerSequence), IsNet i c) → IsNet i center := by
    classical
    by_cases hex : ∃ (K' : ℕ) (c : Fin K' → IntegerSequence), IsNet i c
    · obtain ⟨q, c, hc⟩ := hex
      exact ⟨q, c, fun _ => hc⟩
    · exact ⟨0, Fin.elim0, fun h => (hex h).elim⟩
  choose K center hK using hselect
  have hfixed : ∀ᶠ i in l, IsNet i (center i) :=
    hcenter.mono fun i hi => hK i hi
  refine ⟨K, center, Cn, hCn, hfixed, ?_⟩
  intro E hE
  obtain ⟨Clog, _, hlogP⟩ := Quant.log_powers_qBound l t h P hs 1
  let R := fun i => h i ^ (1 / 8 : ℝ)
  have hRstep := exp_le_short_power hs 1 (1 / 8) (by norm_num)
  have hPh := (Quant.comparison_length l t h P hs).eventually_le_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hfixed, hsize, hcut, hband, hL, hs.2.1, hPh, hRstep,
    hs.1.eventually_ge_atTop (max 4 (2 * ((B : ℝ) + 2))), hlogP,
    exp_le_short_power hs Clog (1 / 8) (by norm_num),
    exp_le_short_power hs Cn (1 / 8) (by norm_num),
    exp_le_short_power hs E (1 / 8) (by norm_num),
    exp_le_short_power hs (F + 1) (1 / 8) (by norm_num)] with i hfixed hsize hcut hband hL
      hpos hPh hRstep ht hlogP hRlog hRn hRE hRden
  intro Wc tests
  let M := (primes i).card
  let m := sampleSize (P i) (h i)
  let T := (M : ℝ) * ξ i ^ 2 / (2048 * (D₀ i * D₁ i) ^ 2)
  have hR4 : 4 ≤ R i := by
    have h := Real.add_one_le_exp (t i)
    rw [Real.rpow_one] at hRstep
    exact le_trans ((le_max_left _ _).trans ht) ((by linarith : t i ≤ Real.exp (t i)).trans hRstep)
  have hR0 : 0 < R i := by linarith
  have hBR : 2 * ((B : ℝ) + 2) ≤ R i := by
    rw [Real.rpow_one] at hRstep
    have h := Real.add_one_le_exp (t i)
    exact le_trans ((le_max_right _ _).trans ht) ((by linarith : t i ≤ Real.exp (t i)).trans hRstep)
  have hR8 : R i ^ 8 = h i := by
    dsimp [R]
    rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ h i)]
    norm_num
  have hR8P : R i ^ 8 ≤ P i := by
    rw [hR8]
    change h i / P i ≤ 1 at hPh
    simpa using (div_le_iff₀ (zero_lt_one.trans hpos.2)).mp hPh
  have hmR : (m : ℝ) ≤ P i / R i ^ 4 := by
    have hEq : h i ^ (-(1 / 2 : ℝ)) = (R i ^ 4)⁻¹ := by
      dsimp [R]
      rw [Real.rpow_neg (by linarith : 0 ≤ h i),
        ← Real.rpow_mul_natCast (by linarith : 0 ≤ h i)]
      norm_num
    exact (Nat.floor_le (mul_nonneg (by linarith [hpos.2] : 0 ≤ P i)
      (Real.rpow_nonneg (by linarith [hpos.1]) _))).trans_eq
      (by rw [hEq, div_eq_mul_inv])
  have hTR : P i / R i ≤ T := by
    have hPmass : P i ≤ (M : ℝ) * Real.exp (t i ^ C₀) := by
      have hexp : Real.exp (t i ^ C₀) = (Real.exp (-(t i ^ C₀)))⁻¹ := by
        rw [← Real.exp_neg, neg_neg]
      rw [hexp, ← div_eq_mul_inv]
      exact (le_div_iff₀ (Real.exp_pos _)).mpr hband.2.2.2
    have hTd : T * den i = (M : ℝ) * Real.exp (t i ^ C₀) := by
      have hxi : ξ i ≠ 0 := hsize.1.1.ne'
      have h0 : 0 < D₀ i := by linarith [hcut.1]
      have h1 : 0 < D₁ i := by linarith [hcut.2.2.1]
      dsimp only [T, den]
      field_simp
    -- The denominator is at most R, and the mass lower bound pays for P.
    apply (div_le_iff₀ hR0).mpr
    have hden := hsize.2.2.2.trans hRden
    have hT0 : 0 ≤ T := by dsimp [T]; positivity
    rw [← hTd] at hPmass
    exact hPmass.trans (mul_le_mul_of_nonneg_left hden hT0)
  have hlP : Real.log (P i) ≤ R i := by
    rw [Real.rpow_one] at hlogP
    exact ((le_abs_self _).trans hlogP).trans hRlog
  have hlL : Real.log (L i : ℝ) ≤ B * R i := by
    by_cases hz : L i = 0
    · simp [hz, mul_nonneg (Nat.cast_nonneg B) hR0.le]
    have hL0 : (0 : ℝ) < L i := by exact_mod_cast Nat.pos_of_ne_zero hz
    simpa [Real.log_pow] using (Real.log_le_log hL0 hL).trans
      (show Real.log (P i ^ B) ≤ B * R i by rw [Real.log_pow]; gcongr)
  have hlM : Real.log (M : ℝ) ≤ 2 * R i := by
    let cap := ⌊2 * P i⌋₊ + 1
    have hc (p : Label (primes i)) : p.val < cap := by
      apply Nat.lt_succ_of_le
      exact Nat.le_floor (hband.2.2.1.2 p.val p.prop).2.2.1
    have hMc : M ≤ cap := by
      simpa [M] using Fintype.card_le_of_injective
        (fun p : Label (primes i) => (⟨p.val, hc p⟩ : Fin cap))
        (fun a b hab => Subtype.ext (congrArg Fin.val hab))
    have hcap : (cap : ℝ) ≤ 3 * P i := by
      simp only [cap, Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le (by linarith [hpos.2] : 0 ≤ 2 * P i), hpos.2]
    have hM0 : 0 < (M : ℝ) := (mul_pos (zero_lt_one.trans hpos.2) (Real.exp_pos _)).trans_le hband.2.2.2
    refine (Real.log_le_log hM0 ((by exact_mod_cast hMc : (M : ℝ) ≤ cap).trans hcap)).trans ?_
    rw [Real.log_mul (by norm_num) (by linarith [hpos.2])]
    linarith [Real.log_le_sub_one_of_pos (x := 3) (by norm_num)]
  refine (union (primes i) (P i) (ν i) hband.2.2.1 m (L i) (K i) (center i) Wc tests
    (D₀ i) (D₁ i) (ξ i) hcut.1 hcut.2.2.1 hsize.1.1 hsize.1.2).trans ?_
  exact count_tail hR4 hBR hR8P hmR hTR
    ((by linarith [Real.add_one_le_exp (t i ^ E)] : t i ^ E ≤ Real.exp (t i ^ E)).trans hRE)
    hlL hlM (hfixed.2.trans hRn)

theorem uniform.{u} : uniformStatement.{u} :=
  uniform_of_net Net.controlled_net Net.test_product

end
end LocalUniformity.SampleUniform
