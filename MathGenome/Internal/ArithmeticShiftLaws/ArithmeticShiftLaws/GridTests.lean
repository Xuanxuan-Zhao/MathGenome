import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.GridTests
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Fourier
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeParts
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.AtTopBotIxx

open MeasureTheory Filter

namespace ArithmeticShiftLaws.GridTests

open GridTestsSpec
open scoped Classical
noncomputable section

private theorem fourier_turns (d : ℕ) (P : ℝ) (k : Fin d → ℤ) (x : Point d) :
    UnitAddTorus.mFourier k (turns P x) =
      (Circle.exp (pairing (frequency P k) x) : ℂ) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, turns, fourier_coe_apply,
    Complex.ofReal_one, div_one, Circle.coe_exp, pairing, Complex.ofReal_sum,
    Finset.sum_mul, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  push_cast [frequency]
  ring

private theorem pairing_add {d : ℕ} (v x y : Point d) :
    pairing v (x + y) = pairing v x + pairing v y := by
  simp [pairing, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem characterFormula : CharacterFormula := by
  intro d P k b A hA
  let v : Phase := fun n => Circle.exp (pairing (frequency P k) (A n))
  refine ⟨v, ⟨?_, ?_⟩, fun _ => rfl, ?_⟩
  · have h1 : A 1 = 0 := additive_one A hA
    simp [v, h1, pairing]
  · intro m n hm hn hmn
    simp only [v, hA m n hm hn hmn, pairing_add, Circle.exp_add]
  · intro n
    simp only [fourier_turns, pairing_add, Circle.exp_add, Circle.coe_mul, v]

theorem phaseSums : PhaseSums := by
  intro d k P w δ a c h b A hA
  choose v hv hx hc using fun j : Fin k => characterFormula d P (a j) b A hA
  let q := fun j => c j * (Circle.exp (pairing (frequency P (a j)) b) : ℂ)
  refine ⟨q, v, fun j => ⟨by simp [q], hv j, hx j⟩, fun n => ?_⟩
  simpa only [hc, q, mul_assoc] using h (turns P (b + A n))

theorem wallFraction : WallFraction := by
  intro J hJ θ hθ y
  have hj : (0 : ℝ) < J := by exact_mod_cast hJ
  let S := Finset.univ.filter (fun s : Fin J => wall θ s y)
  have hex (s : S) : ∃ k : ℤ, |y - shift s.val - k| < θ :=
    (Finset.mem_filter.mp s.property).2
  choose k hk using hex
  let m (s : S) : ℤ := (s.val.val : ℤ) + (J : ℤ) * k s
  let L := ((y - θ) * J : ℝ)
  let U := ((y + θ) * J : ℝ)
  have hm (s : S) : L < (m s : ℝ) ∧ (m s : ℝ) < U := by
    have hs := abs_lt.mp (hk s)
    simp only [shift] at hs
    have hl : y - θ < (s.val.val : ℝ) / J + k s := by linarith
    have hu : (s.val.val : ℝ) / J + k s < y + θ := by linarith
    constructor
    · convert mul_lt_mul_of_pos_right hl hj using 1
      push_cast [m]
      field_simp
    · convert mul_lt_mul_of_pos_right hu hj using 1
      push_cast [m]
      field_simp
  have hcard : S.card ≤ (Finset.Icc ⌊L⌋ ⌊U⌋).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    apply Fintype.card_le_of_injective (f := fun s : S =>
      (⟨m s, Finset.mem_Icc.mpr
        ⟨Int.floor_le_floor (hm s).1.le |>.trans (Int.floor_intCast _).le,
          Int.le_floor.mpr (hm s).2.le⟩⟩ : (Finset.Icc ⌊L⌋ ⌊U⌋ : Finset ℤ)))
    intro s t eq
    have he : m s = m t := congrArg Subtype.val eq
    have hrem (s : S) : m s % (J : ℤ) = s.val.val := by
      dsimp [m]
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast s.val.isLt)]
    have hz := congrArg (fun z : ℤ => z % (J : ℤ)) he
    rw [hrem, hrem] at hz
    exact Subtype.ext (Fin.ext (by exact_mod_cast hz))
  have hLU : L ≤ U := by dsimp [L, U]; gcongr; linarith
  have hcard' : (((Finset.Icc ⌊L⌋ ⌊U⌋).card : ℕ) : ℝ) =
      (⌊U⌋ : ℝ) + 1 - (⌊L⌋ : ℝ) := by
    exact_mod_cast Int.card_Icc_of_le ⌊L⌋ ⌊U⌋ (show ⌊L⌋ ≤ ⌊U⌋ + 1 by
      have := Int.floor_le_floor hLU
      omega)
  change (S.card : ℝ) / J ≤ _
  apply (div_le_iff₀ hj).2
  have h₁ : (S.card : ℝ) ≤ ((Finset.Icc ⌊L⌋ ⌊U⌋).card : ℝ) := by exact_mod_cast hcard
  rw [hcard'] at h₁
  have h₂ := Int.floor_le U
  have h₃ := Int.lt_floor_add_one L
  have h₄ : (2 * θ + 2 / (J : ℝ)) * J = U - L + 2 := by
    dsimp [L, U]
    field_simp
    ring
  rw [h₄]
  linarith

private theorem integrablePrefix (N : ℕ) (hN : 0 < N) (f : ℕ → ℝ) :
    Integrable f (uniformPrefix N hN : Measure ℕ) := by
  change Integrable f (ProbabilityTheory.uniformOn (Set.Icc 1 N))
  unfold ProbabilityTheory.uniformOn ProbabilityTheory.cond
  apply Integrable.smul_measure
  · change IntegrableOn f (Set.Icc 1 N) Measure.count
    rw [← Finset.coe_Icc, ← ((Finset.Icc 1 N : Finset ℕ) : Set ℕ).biUnion_of_singleton,
      integrableOn_finite_biUnion (Finset.Icc 1 N).finite_toSet]
    exact fun _ _ => integrableOn_singleton (by finiteness) (by simp)
  · simpa using (Set.nonempty_Icc.mpr hN).ne_empty

theorem momentBox : MomentBox := by
  intro d M ε hM hε
  obtain ⟨R, hR⟩ := exists_gt (max 1 (M / ε))
  have hR1 : 1 < R := (le_max_left ..).trans_lt hR
  have hR0 : 0 < R := by linarith
  refine ⟨R, hR0, fun N hN W hW => ?_⟩
  let μ : Measure ℕ := uniformPrefix N hN
  let f (n : ℕ) := squaredLength (W n)
  let E : Set ℕ := {n | ∃ i, R < |W n i|}
  have hsub : E ⊆ {n | R^2 ≤ f n} := by
    rintro n ⟨i, hi⟩
    have hs : (W n i)^2 ≤ f n :=
      Finset.single_le_sum (f := fun j => (W n j)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hs' : R^2 < (W n i)^2 := by
      rw [← sq_abs (W n i)]
      gcongr
    exact hs'.le.trans hs
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := f) (Filter.Eventually.of_forall fun n => Finset.sum_nonneg fun i _ => sq_nonneg _)
    (integrablePrefix N hN f) (R^2)
  let : IsProbabilityMeasure μ := (uniformPrefix N hN).property
  have hmul : R^2 * μ.real E ≤ M := calc
    _ ≤ R^2 * μ.real {n | R^2 ≤ f n} := by
      exact mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsub) (sq_nonneg R)
    _ ≤ ∫ n, f n ∂μ := hMarkov
    _ ≤ M := by
      change (∫ n, f n ∂(uniformPrefix N hN : Measure ℕ)) ≤ M
      rw [← prefixAverage_eq_integral N hN f]
      exact hW
  have hlarge : M < R^2 * ε := by
    have h := (div_lt_iff₀ hε).mp ((le_max_right 1 (M / ε)).trans_lt hR)
    have hh : R < R^2 := by nlinarith
    exact h.trans (mul_lt_mul_of_pos_right hh hε)
  have hr : μ.real E < ε := lt_of_mul_lt_mul_left (hmul.trans_lt hlarge) (sq_nonneg R)
  change μ E < ENNReal.ofReal ε
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ E)]
  exact ENNReal.ofReal_lt_ofReal_iff hε |>.mpr hr

theorem stripFraction : StripFraction := by
  intro d J hJ θ h hθ x
  cases d with
  | zero => simp [strip]
  | succ d =>
    let S (i : Fin (d + 1)) := Finset.univ.filter (fun s : Fin J => wall θ s (x i / h))
    let T (i : Fin (d + 1)) := Finset.univ.filter
      (fun s : Fin (d + 1) → Fin J => wall θ (s i) (x i / h))
    have hT (i : Fin (d + 1)) : (T i).card = (S i).card * J^d := by
      let F (j : Fin (d + 1)) : Finset (Fin J) := if j = i then S i else Finset.univ
      have he : T i = Fintype.piFinset F := by
        ext s
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
        constructor
        · intro hs j
          by_cases hj : j = i
          · subst j
            simp [F, S, hs]
          · simp [F, hj]
        · intro hs
          simpa [F, S] using hs i
      rw [he, Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have hp : ∏ j ∈ Finset.univ.erase i, (F j).card = J^d := by
        calc
          _ = ∏ _j ∈ Finset.univ.erase i, J := by
            apply Finset.prod_congr rfl
            intro j hj
            simp [F, (Finset.mem_erase.mp hj).1]
          _ = _ := by simp
      rw [hp]
      simp [F]
    have he : (Finset.univ.filter (fun s : Fin (d + 1) → Fin J => strip θ h s x)) =
        Finset.univ.biUnion T := by
      ext s
      rw [Finset.mem_filter, Finset.mem_biUnion]
      simp [strip, T, Finset.mem_filter]
    have hcard := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin (d+1)))) (t := T)
    have hcardR : ((Finset.univ.biUnion T).card : ℝ) ≤ ∑ i, ((T i).card : ℝ) := by
      exact_mod_cast hcard
    have hj : (0 : ℝ) < J := by exact_mod_cast hJ
    rw [he]
    calc
      _ ≤ (∑ i, ((T i).card : ℝ)) / (J : ℝ)^(d+1) :=
        div_le_div_of_nonneg_right hcardR (by positivity)
      _ = ∑ i, ((S i).card : ℝ) / J := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        rw [hT, Nat.cast_mul, Nat.cast_pow, pow_succ]
        field_simp
      _ ≤ ∑ _i : Fin (d+1), (2 * θ + 2 / (J : ℝ)) :=
        Finset.sum_le_sum fun i _ => wallFraction J hJ θ hθ (x i / h)
      _ = _ := by simp; ring

theorem restrictedCharacters : RestrictedCharacters := by
  intro d P k
  let a := frequency P k
  let D := (d : ℝ) * ∑ i, (a i)^2
  refine ⟨(∑ i, |a i|) + D, by dsimp [D]; positivity, ?_⟩
  intro N hN Q hQ c e hc he
  let t := pairing a c
  let f (p : ℕ) := if p ∈ Q then ∑ i, a i * e i p else 0
  let b : Point d := fun i => -(c i * Real.log N + ∑ p ∈ Q, e i p / ((p : ℝ) - 1))
  have habs : |t| ≤ ∑ i, |a i| := calc
    _ ≤ ∑ i, |a i * c i| := Finset.abs_sum_le_sum_abs ..
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_left (hc i) (abs_nonneg (a i))
  -- Sum the coordinate Cauchy--Schwarz estimates before taking the prime bound.
  have hsharp (p : ℕ) (hp : p ∈ Q) :
      (f p)^2 ≤ (∑ i, (a i)^2) * ∑ i, (e i p)^2 := by
    simpa [f, hp] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) a (fun i => e i p)
  have hsharpSum : ∑ p ∈ Q, (f p)^2 / (p : ℝ) ≤ D := calc
    _ ≤ ∑ p ∈ Q, (∑ i, (a i)^2) * (∑ i, (e i p)^2 / (p : ℝ)) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← Finset.sum_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hsharp p hp) (by positivity)
    _ = (∑ i, (a i)^2) * (∑ i, ∑ p ∈ Q, (e i p)^2 / (p : ℝ)) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ D := by
      rw [show D = (∑ i, (a i)^2) * d by dsimp [D]; ring]
      gcongr
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) (fun i _ => he i)
  refine ⟨Circle.exp (pairing a b), t, f, add_le_add habs hsharpSum,
    fun p hp => ite_eq_right hp, ?_⟩
  intro n hn
  rw [fourier_turns, ← Circle.coe_mul, ← Circle.exp_add]
  congr 2
  change pairing a (normalizedPoint N Q c e n) =
    pairing a b + (pairing a c * Real.log n + ∑ p ∈ Q, f p * (primeExponent p n : ℝ))
  have hl := Real.log_div (show (n : ℝ) ≠ 0 by positivity) (show (N : ℝ) ≠ 0 by positivity)
  simp only [pairing, normalizedPoint, hl, b]
  simp only [div_eq_mul_inv, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
  have hs' :
      (∑ i, ∑ p ∈ Q, a i * e i p * (primeExponent p n : ℝ)) =
        ∑ p ∈ Q, f p * (primeExponent p n : ℝ) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rw [show f p = ∑ i, a i * e i p from ite_eq_left hp, Finset.sum_mul]
  rw [hs']
  simp only [mul_one]
  ring

private theorem cellIndex_period (K : ℕ) (j : ℤ) :
    cellIndex K (j + (2 * (K : ℤ) + 1)) = cellIndex K j := by
  apply Fin.ext
  simp [cellIndex, add_right_comm j (2 * (K : ℤ) + 1) K]

private def ramp (θ : ℝ) (j : ℤ) (y : ℝ) : ℝ :=
  max 0 ((y - ((j : ℝ) + 1 - θ)) / (2 * θ))

private def segmentWeight (K : ℕ) (θ : ℝ) (a : Fin (2*K+1)) (j : ℤ) (y : ℝ) : ℝ :=
  (1 - ramp θ j y) * (if cellIndex K j = a then 1 else 0) +
    ramp θ j y * (if cellIndex K (j+1) = a then 1 else 0)

private def lineWeight (K : ℕ) (θ : ℝ) (a : Fin (2*K+1)) (y : ℝ) : ℝ :=
  segmentWeight K θ a ⌊y-θ⌋ y

private theorem ramp_start (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1/2) (j : ℤ) :
    ramp θ j ((j : ℝ) + θ) = 0 := by
  apply max_eq_left
  apply div_nonpos_of_nonpos_of_nonneg
  · linarith
  · positivity

private theorem ramp_end (θ : ℝ) (hθ : 0 < θ) (j : ℤ) :
    ramp θ j ((j : ℝ) + 1 + θ) = 1 := by
  unfold ramp
  rw [show (j : ℝ) + 1 + θ - ((j : ℝ) + 1 - θ) = 2 * θ by ring,
    div_self (by positivity), max_eq_right zero_le_one]

private theorem lineWeight_segment (K : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1/2)
    (a : Fin (2*K+1)) (j : ℤ) {y : ℝ}
    (hy : y ∈ Set.Icc ((j : ℝ) + θ) ((j : ℝ) + 1 + θ)) :
    lineWeight K θ a y = segmentWeight K θ a j y := by
  rcases hy.2.lt_or_eq with hy' | rfl
  · have hf : ⌊y-θ⌋ = j := Int.floor_eq_iff.mpr ⟨by linarith [hy.1], by linarith⟩
    rw [lineWeight, hf]
  · have hf : ⌊(j : ℝ) + 1 + θ - θ⌋ = j + 1 := by
      rw [show (j : ℝ) + 1 + θ - θ = ((j + 1 : ℤ) : ℝ) by push_cast; ring, Int.floor_intCast]
    rw [lineWeight, hf]
    unfold segmentWeight
    have hstart := ramp_start θ hθ hθ' (j+1)
    push_cast at hstart
    simp [hstart, ramp_end θ hθ j]

private theorem continuous_lineWeight (K : ℕ) (θ : ℝ) (hθ : 0 < θ) (hθ' : θ < 1/2)
    (a : Fin (2*K+1)) : Continuous (lineWeight K θ a) := by
  have hloc : LocallyFinite (fun j : ℤ =>
      Set.Icc ((j : ℝ) + θ) ((j : ℝ) + 1 + θ)) := by
    apply locallyFinite_Icc_of_tendsto
    · exact tendsto_atTop_add_const_right _ _ tendsto_intCast_atTop_atTop
    · exact tendsto_atBot_add_const_right _ _ (tendsto_atBot_add_const_right _ _
        (tendsto_intCast_atBot_iff.mpr tendsto_id))
  apply hloc.continuous _ (fun _ => isClosed_Icc)
  · intro j
    apply ContinuousOn.congr _ (fun y hy => lineWeight_segment K θ hθ hθ' a j hy)
    have hr : Continuous (ramp θ j) := by
      unfold ramp
      fun_prop
    unfold segmentWeight
    fun_prop
  · ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨⌊y-θ⌋, ?_, ?_⟩
    · linarith [Int.floor_le (y-θ)]
    · linarith [Int.lt_floor_add_one (y-θ)]

private theorem lineWeight_bounds (θ : ℝ) (hθ : 0 < θ) (y : ℝ) :
    0 ≤ ramp θ ⌊y-θ⌋ y ∧ ramp θ ⌊y-θ⌋ y ≤ 1 := by
  constructor
  · exact le_max_left ..
  · apply max_le zero_le_one
    apply (div_le_iff₀ (by positivity : 0 < 2*θ)).2
    linarith [Int.lt_floor_add_one (y-θ)]

private theorem lineWeight_nonneg (K : ℕ) (θ : ℝ) (hθ : 0 < θ)
    (a : Fin (2*K+1)) (y : ℝ) : 0 ≤ lineWeight K θ a y := by
  obtain ⟨h₀,h₁⟩ := lineWeight_bounds θ hθ y
  unfold lineWeight segmentWeight
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (by split <;> positivity))
    (mul_nonneg h₀ (by split <;> positivity))

private theorem lineWeight_sum (K : ℕ) (θ y : ℝ) :
    ∑ a, lineWeight K θ a y = 1 := by
  unfold lineWeight segmentWeight
  rw [Finset.sum_add_distrib]
  simp

private theorem lineWeight_off_wall (K J : ℕ) (θ : ℝ) (s : Fin J) (x : ℝ)
    (hθ : 0 < θ) (hs : ¬wall θ s x) (a : Fin (2*K+1)) :
    lineWeight K θ a (x - shift s) =
      if cellIndex K ⌊x - shift s⌋ = a then 1 else 0 := by
  let y := x - shift s
  let j := ⌊y⌋
  have h₀ : θ ≤ y - j := by
    have hn : θ ≤ |y - j| := le_of_not_gt (fun h => hs ⟨j, h⟩)
    rwa [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le y))] at hn
  have h₁ : θ ≤ (j : ℝ) + 1 - y := by
    have hn : θ ≤ |y - ((j + 1 : ℤ) : ℝ)| := le_of_not_gt (fun h => hs ⟨j+1, h⟩)
    push_cast at hn
    rw [abs_of_nonpos (by linarith [Int.lt_floor_add_one y])] at hn
    linarith
  have hfloor : ⌊y-θ⌋ = j := Int.floor_eq_iff.mpr ⟨by linarith, by
    have := Int.lt_floor_add_one y
    linarith⟩
  change lineWeight K θ a y = _
  rw [lineWeight, hfloor]
  have hz : ramp θ j y = 0 := by
    unfold ramp
    apply max_eq_left
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  simp [segmentWeight, hz, y, j]

private theorem continuousCircleWeight (K : ℕ) (θ shiftValue : ℝ)
    (hθ : 0 < θ) (hθ' : θ < 1/2) (a : Fin (2*K+1)) :
    ∃ w : C(UnitAddCircle, ℝ), ∀ y : ℝ,
      w (y : UnitAddCircle) = lineWeight K θ a ((2*(K : ℝ)+1)*y-shiftValue) := by
  let p : ℤ := 2*(K : ℤ)+1
  let f (y : ℝ) := lineWeight K θ a ((p : ℝ)*y-shiftValue)
  have hperiod : Function.Periodic f 1 := by
    intro y
    let z := (p : ℝ)*y-shiftValue
    change lineWeight K θ a ((p : ℝ)*(y+1)-shiftValue) = lineWeight K θ a z
    rw [show (p : ℝ)*(y+1)-shiftValue = z + p by dsimp [z]; ring]
    have hf : ⌊z + (p : ℝ) - θ⌋ = ⌊z - θ⌋ + p := by
      rw [show z + (p : ℝ) - θ = (z - θ) + p by ring, Int.floor_add_intCast]
    unfold lineWeight segmentWeight
    rw [hf, cellIndex_period K ⌊z-θ⌋,
      show ⌊z-θ⌋ + p + 1 = (⌊z-θ⌋ + 1) + p by ring, cellIndex_period K (⌊z-θ⌋+1)]
    have hr : ramp θ (⌊z-θ⌋ + p) (z+p) = ramp θ ⌊z-θ⌋ z := by
      unfold ramp
      push_cast
      congr 2
      ring
    rw [hr]
  have hf : Continuous f := (continuous_lineWeight K θ hθ hθ' a).comp (by fun_prop)
  refine ⟨⟨hperiod.lift, ?_⟩, fun y => ?_⟩
  · exact (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr hf
  · simp [f, p]

private theorem gridWeights (d J K : ℕ) (h θ : ℝ) (hh : 0 < h)
    (hθ : 0 < θ) (hθ' : θ < 1/2) :
    ∃ w : (Fin d → Fin J) → (Fin d → Fin (2*K+1)) → C(Torus d, ℝ),
      (∀ s a z, 0 ≤ w s a z) ∧ (∀ s z, ∑ a, w s a z = 1) ∧
      (∀ s a x, ¬strip θ h s x →
        w s a (turns ((2*(K : ℝ)+1)*h) x) = if cell K h s x = a then 1 else 0) := by
  choose g hg using fun (s : Fin J) (a : Fin (2*K+1)) =>
    continuousCircleWeight K θ (shift s) hθ hθ' a
  let w (s : Fin d → Fin J) (a : Fin d → Fin (2*K+1)) : C(Torus d, ℝ) :=
    ⟨fun z => ∏ i, g (s i) (a i) (z i),
      continuous_finsetProd _ (fun i _ => (g (s i) (a i)).continuous.comp (continuous_apply i))⟩
  have hnonneg (s : Fin J) (a : Fin (2*K+1)) (z : UnitAddCircle) :
      0 ≤ g s a z := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
    rw [hg]
    exact lineWeight_nonneg K θ hθ a _
  have hsum (s : Fin J) (z : UnitAddCircle) : ∑ a, g s a z = 1 := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective z
    simp only [hg]
    exact lineWeight_sum K θ _
  refine ⟨w, ?_, ?_, ?_⟩
  · intro s a z
    change 0 ≤ ∏ i, g (s i) (a i) (z i)
    exact Finset.prod_nonneg fun i _ => hnonneg (s i) (a i) (z i)
  · intro s z
    change (∑ a : Fin d → Fin (2*K+1), ∏ i, g (s i) (a i) (z i)) = 1
    rw [← Fintype.prod_sum (fun i b => g (s i) b (z i))]
    simp [hsum]
  · intro s a x hx
    have hind (i : Fin d) : g (s i) (a i) (turns ((2*(K : ℝ)+1)*h) x i) =
        if cell K h s x i = a i then 1 else 0 := by
      rw [turns, hg]
      have hp : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
      have hon : (2 * (K : ℝ) + 1) * (x i / ((2 * (K : ℝ) + 1) * h)) = x i / h := by
        field_simp
      rw [hon]
      exact lineWeight_off_wall K J θ (s i) (x i / h) hθ (fun hi => hx ⟨i, hi⟩) (a i)
    change (∏ i, g (s i) (a i) (turns ((2*(K : ℝ)+1)*h) x i)) = _
    simp_rw [hind]
    by_cases ha : cell K h s x = a
    · simp [ha]
    · rw [ite_eq_right ha]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private theorem gridRepresentatives (d J K : ℕ) (h R κ : ℝ) (hJ : 0 < J)
    (hh : 0 < h) (hsize : (d : ℝ)*h^2 < κ^2) (hmargin : R + 2*h ≤ K*h) :
    ∀ (s : Fin d → Fin J) (x : Point d), (∀ i, |x i| ≤ R) →
      squaredLength (x - representative h s (cell K h s x)) < κ^2 := by
  intro s x hx
  have he (i : Fin d) : |x i - representative h s (cell K h s x) i| ≤ h := by
    let u := x i / h - shift (s i)
    let j := ⌊u⌋
    have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
    have hsh₀ : 0 ≤ shift (s i) := by unfold shift; positivity
    have hsh₁ : shift (s i) < 1 := by
      apply (div_lt_iff₀ hJ').mpr
      simp
    have hx₀ := (abs_le.mp (hx i)).1
    have hx₁ := (abs_le.mp (hx i)).2
    have hdiv₀ : -(K : ℝ) + 2 ≤ x i / h := by
      apply (le_div_iff₀ hh).mpr
      nlinarith
    have hdiv₁ : x i / h ≤ (K : ℝ) - 2 := by
      apply (div_le_iff₀ hh).mpr
      nlinarith
    have hj₀ : -(K : ℤ) ≤ j := Int.le_floor.mpr (by push_cast; dsimp [u]; linarith)
    have hj₁ : j ≤ (K : ℤ) := by
      have hju := Int.floor_le u
      have : (j : ℝ) ≤ (K : ℝ) := by dsimp [u] at hju; linarith
      exact_mod_cast this
    have hcast : ((cell K h s x i).val : ℝ) = (j : ℝ) + K := by
      have h₀ : 0 ≤ j + (K : ℤ) := by omega
      have h₁ : j + (K : ℤ) < 2*(K : ℤ)+1 := by omega
      change ((((j + (K : ℤ)) % (2*(K : ℤ)+1)).toNat : ℕ) : ℝ) = _
      rw [Int.emod_eq_of_lt h₀ h₁, ← Int.cast_natCast, Int.toNat_of_nonneg h₀]
      push_cast
      rfl
    change |x i - h * (((cell K h s x i).val : ℝ) - K + shift (s i) + 1 / 2)| ≤ h
    rw [hcast]
    have h₀ := Int.floor_le u
    have h₁ := Int.lt_floor_add_one u
    have hx' : x i = h * (u + shift (s i)) := by
      dsimp [u]
      field_simp
      ring
    rw [hx']
    have heq : h * (u + shift (s i)) -
        h * ((j : ℝ) + K - K + shift (s i) + 1 / 2) = h * (u - j - 1/2) := by ring
    rw [heq, abs_mul, abs_of_pos hh]
    calc
      _ ≤ h * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hh.le
      _ = h := mul_one _
  apply lt_of_le_of_lt _ hsize
  unfold squaredLength
  calc
    _ ≤ ∑ _i : Fin d, h^2 := Finset.sum_le_sum fun i _ => by
      change (x i - representative h s (cell K h s x) i)^2 ≤ h^2
      rw [← sq_abs (x i - representative h s (cell K h s x) i)]
      gcongr
      exact he i
    _ = _ := by simp

private theorem boundedFourierFamily {I : Type*} [Finite I] (d : ℕ) (w : I → C(Torus d, ℝ))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ (B : ℕ) (freq : I → Fin B → Fin d → ℤ) (coeff : I → Fin B → ℂ),
      (∀ i j l, (freq i j l).natAbs ≤ B) ∧ (∀ i j, ‖coeff i j‖ ≤ B) ∧
      ∀ i z, ‖(w i z : ℂ) - ∑ j, coeff i j * UnitAddTorus.mFourier (freq i j) z‖ < δ := by
  let wf (i : I) : C(Torus d, ℂ) :=
    ⟨fun z => (w i z : ℂ), Complex.continuous_ofReal.comp (w i).continuous⟩
  choose q a c hc using fun i => Fourier.finiteAddTorusApproximation (wf i) δ hδ
  obtain ⟨Bq, hBq⟩ := Finite.bddAbove_range q
  obtain ⟨Ba, hBa⟩ := Finite.bddAbove_range
    (fun j : (Σ i : I, Fin (q i)) × Fin d => (a j.1.1 j.1.2 j.2).natAbs)
  obtain ⟨Bc, hBc⟩ := Finite.bddAbove_range (fun j : Σ i : I, Fin (q i) => ⌈‖c j.1 j.2‖⌉₊)
  let B := Bq + Ba + Bc
  let freq (i : I) (j : Fin B) : Fin d → ℤ := if hj : j.val < q i then a i ⟨j,hj⟩ else 0
  let coeff (i : I) (j : Fin B) : ℂ := if hj : j.val < q i then c i ⟨j,hj⟩ else 0
  refine ⟨B, freq, coeff, ?_, ?_, ?_⟩
  · intro i j l
    dsimp [freq]
    split
    · rename_i hj
      have h : (a i ⟨j,hj⟩ l).natAbs ≤ Ba := hBa ⟨((⟨i,⟨j,hj⟩⟩ : Σ i : I, Fin (q i)),l), rfl⟩
      dsimp [B]
      omega
    · simp
  · intro i j
    dsimp [coeff]
    split
    · rename_i hj
      have h : ⌈‖c i ⟨j,hj⟩‖⌉₊ ≤ Bc := hBc ⟨(⟨i,⟨j,hj⟩⟩ : Σ i : I, Fin (q i)), rfl⟩
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (show ⌈‖c i ⟨j,hj⟩‖⌉₊ ≤ B by dsimp [B]; omega)
    · simp
  · intro i z
    let F (j : ℕ) : ℂ := if hj : j < q i then c i ⟨j,hj⟩ * UnitAddTorus.mFourier (a i ⟨j,hj⟩) z else 0
    have hsmall : (∑ j : Fin (q i), c i j * UnitAddTorus.mFourier (a i j) z)
        = ∑ j ∈ Finset.range (q i), F j := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      simp [F, j.isLt]
    have hlarge : (∑ j : Fin B, coeff i j * UnitAddTorus.mFourier (freq i j) z)
        = ∑ j ∈ Finset.range B, F j := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : j.val < q i <;> simp [F, coeff, freq, hj]
    have hq : q i ≤ B := by
      have : q i ≤ Bq := hBq (Set.mem_range_self i)
      dsimp [B]
      omega
    rw [hlarge, ← Finset.sum_subset (Finset.range_mono hq)
      (fun j _ hj => by simp [F, Finset.mem_range.not.mp hj]), ← hsmall]
    exact hc i z

theorem periodicGrid : PeriodicGrid := by
  intro d J hJ R κ θ hR hκ hθ hθ'
  let h := κ / ((d : ℝ) + 1)
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hh : 0 < h := div_pos hκ hd
  have hκ' : ((d : ℝ) + 1) * h = κ := by dsimp [h]; field_simp
  have hsize : (d : ℝ)*h^2 < κ^2 := by
    have h₁ : (d : ℝ)*h < κ := by linarith
    have h₂ : h ≤ κ := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
    nlinarith [mul_lt_mul_of_pos_right h₁ hh, mul_le_mul_of_nonneg_left h₂ hκ.le]
  obtain ⟨K, hK⟩ := exists_nat_ge ((R + 2*h) / h)
  have hmargin := (div_le_iff₀ hh).mp hK
  obtain ⟨w, hn, hs, hi⟩ := gridWeights d J K h θ hh hθ hθ'
  refine ⟨K, h, hh, hsize, hmargin, gridRepresentatives d J K h R κ hJ hh hsize hmargin,
    w, hn, hs, hi, ?_⟩
  intro δ hδ
  obtain ⟨B, a, c, ha, hc, he⟩ := boundedFourierFamily d
    (fun p : (Fin d → Fin J) × (Fin d → Fin (2*K+1)) => w p.1 p.2) δ hδ
  exact ⟨B, fun s b => a (s,b), fun s b => c (s,b),
    fun s b => ha (s,b), fun s b => hc (s,b), fun s b => he (s,b)⟩

theorem valuationPhase : ValuationPhase := by
  intro Q t f
  let A (n : ℕ) := t * Real.log n + ∑ p ∈ Q, f p * (primeExponent p n : ℝ)
  let v : Phase := fun n => Circle.exp (A n)
  refine ⟨v, ⟨by simp [v, A, primeExponent, CoreSpec.primeExponent], ?_⟩, fun _ => rfl, ?_⟩
  · intro m n hm hn
    have hA : A (m*n) = A m + A n := by
      simp only [A, primeExponent, CoreSpec.primeExponent, Nat.cast_mul, Real.log_mul
        (show (m : ℝ) ≠ 0 by positivity) (show (n : ℝ) ≠ 0 by positivity),
        Nat.factorization_mul hm.ne' hn.ne', Finsupp.add_apply, Nat.cast_add,
        mul_add, Finset.sum_add_distrib]
      ring
    exact (congrArg Circle.exp hA).trans (Circle.exp_add _ _)
  · intro T hT
    have expBound (x y : ℝ) :
        ‖(Circle.exp (x+y) : ℂ) - (Circle.exp x : ℂ)‖ ≤ |y| := by
      rw [Circle.exp_add, Circle.coe_mul, ← mul_sub_one, Complex.norm_mul, Circle.norm_coe, one_mul,
        Circle.coe_exp, mul_comm _ Complex.I]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le
    have hlocal (p : ℕ) (hp : p ∈ T) :
        ‖(v p : ℂ) - (Circle.exp (t * Real.log p) : ℂ)‖^2 / (p : ℝ)
          ≤ if p ∈ Q then (f p)^2 / (p : ℝ) else 0 := by
      have he : (∑ q ∈ Q, f q * (primeExponent q p : ℝ)) = if p ∈ Q then f p else 0 := by
        simp [primeExponent, CoreSpec.primeExponent, (hT p hp).factorization, Finsupp.single_apply, mul_ite]
      by_cases h : p ∈ Q
      · rw [ite_eq_left h]
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [← sq_abs (f p)]
        apply (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).2
        simpa only [v, A, he, ite_eq_left h] using expBound (t * Real.log p) (f p)
      · simp [v, A, he, h]
    calc
      _ ≤ ∑ p ∈ T, if p ∈ Q then (f p)^2 / (p : ℝ) else 0 := Finset.sum_le_sum hlocal
      _ = ∑ p ∈ T.filter (· ∈ Q), (f p)^2 / (p : ℝ) := (Finset.sum_filter ..).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => (Finset.mem_filter.mp hp).2) (fun _ _ _ => by positivity)

end

end ArithmeticShiftLaws.GridTests
