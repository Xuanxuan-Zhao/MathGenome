import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeEnergy
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.TailCharacterBound
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open MeasureTheory
open scoped BigOperators ENNReal Topology

namespace ArithmeticShiftLaws

open OrbitCoordinatesSpec TailCharacterBoundSpec PrimeEnergySpec

noncomputable section

private theorem prime_cast_pos (p : Nat.Primes) : (0 : ℝ) < p.val := by
  exact_mod_cast p.property.pos

private theorem observe_norm {a b : ℕ} (η : Character a b) (x : GStar a b) :
    ‖observe η x‖ = 1 := by
  exact Circle.norm_coe _

/-- Isolating the first two atoms in the mean gives the same defect bound as
keeping the two ordered pairs of distinct atoms in the second moment. -/
theorem primeMeanDefect : primeMeanDefectStatement := by
  intro Ω mΩ μ _ a b v d hv hg hd η p
  let S (k : ℕ) : Set Ω := {ω | k ≤ v p ω}
  have hS (k : ℕ) : MeasurableSet (S k) := (hv p) (Set.to_countable _).measurableSet
  have hmass (k : ℕ) : μ.real (S k) = ((p.val : ℝ) ^ k)⁻¹ := by
    rw [measureReal_def, hg p k, ENNReal.toReal_inv, ENNReal.toReal_pow]
    simp
  let r : ℝ := (p.val : ℝ)⁻¹
  have hr : 0 ≤ r := inv_nonneg.mpr (prime_cast_pos p).le
  have hr₁ : r ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast p.property.one_lt.le)
  have hmass₁ : μ.real (S 1) = r := by simpa using hmass 1
  have hmass₂ : μ.real (S 2) = r ^ 2 := by simpa [r, inv_pow] using hmass 2
  have hsub : S 2 ⊆ S 1 := fun ω hω => le_trans (by decide : 1 ≤ 2) hω
  have hm0 : μ.real (S 1)ᶜ = 1 - r := by
    rw [probReal_compl_eq_one_sub (hS 1), hmass₁]
  have hm1 : μ.real (S 1 \ S 2) = r * (1 - r) := by
    rw [measureReal_sdiff' (hS 2), Set.union_eq_self_of_subset_right hsub, hmass₁, hmass₂]
    ring
  let f : Ω → ℂ := fun ω => observe η (d p (v p ω))
  let z : ℂ := observe η (d p 1)
  have hf : Integrable f μ :=
    Integrable.of_bound ((measurable_of_countable (fun k => observe η (d p k))).comp
      (hv p)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω => (observe_norm η (d p (v p ω))).le)
  have hf0 : (∫ ω in (S 1)ᶜ, f ω ∂μ) = ((1 - r : ℝ) : ℂ) := by
    rw [setIntegral_congr_fun (hS 1).compl (g := fun _ => (1 : ℂ)) ?_,
      setIntegral_const, hm0, Complex.real_smul, mul_one]
    intro ω hω
    have hk : v p ω = 0 := by
      change ¬ 1 ≤ v p ω at hω
      omega
    simp [f, hk, hd p, observe]
  have hf1 : (∫ ω in S 1 \ S 2, f ω ∂μ) = (↑(r * (1 - r)) : ℂ) * z := by
    rw [setIntegral_congr_fun ((hS 1).diff (hS 2)) (g := fun _ => z) ?_,
      setIntegral_const, hm1, Complex.real_smul]
    intro ω hω
    have hk : v p ω = 1 := by
      change (1 ≤ v p ω) ∧ ¬ (2 ≤ v p ω) at hω
      omega
    simp [f, z, hk]
  let w : ℂ := ((1 - r : ℝ) : ℂ) + (↑(r * (1 - r)) : ℂ) * z
  let R : ℂ := ∫ ω in S 2, f ω ∂μ
  have hm : primeMean μ v d η p = w + R := by
    change (∫ ω, f ω ∂μ) = _
    rw [← integral_add_compl (hS 1) hf]
    nth_rewrite 1 [← Set.sdiff_union_of_subset hsub]
    rw [setIntegral_union Set.disjoint_sdiff_left (hS 2) hf.integrableOn hf.integrableOn,
      hf1, hf0]
    dsimp [w, R]
    abel
  have hR : ‖R‖ ≤ r ^ 2 := by
    simpa only [R, hmass₂, one_mul] using
      (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ (S 2))
        (f := f) (C := 1) (fun ω _ => (observe_norm η (d p (v p ω))).le))
  have hz : ‖z‖ = 1 := observe_norm _ _
  have hw : ‖w‖ ≤ 1 - r ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, hz, mul_one]
    rw [abs_of_nonneg (sub_nonneg.mpr hr₁), abs_of_nonneg hr]
    ring_nf
    exact le_rfl
  have hsq : ‖w‖ ^ 2 = (1 - r ^ 2) ^ 2 - 2 * r * (1 - r) ^ 2 * (1 - z.re) := by
    have hzsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, ← pow_two] using
        (Complex.normSq_eq_norm_sq z).trans (by rw [hz, one_pow])
    rw [← Complex.normSq_eq_norm_sq]
    simp only [w, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_add]
    linear_combination (r * (1 - r)) ^ 2 * hzsq
  have hle : ‖primeMean μ v d η p‖ ^ 2 ≤ (‖w‖ + r ^ 2) ^ 2 :=
    by
      rw [hm]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le w R).trans (add_le_add_right hR _)) 2
  have hgap := mul_nonneg (sq_nonneg r) (sub_nonneg.mpr hw)
  have hresult : 2 * r * (1 - r) ^ 2 * (1 - z.re) ≤ 1 - ‖primeMean μ v d η p‖ ^ 2 := by
    nlinarith only [hle, hgap, hsq]
  convert hresult using 1
  simp only [r, div_eq_mul_inv, z]
  ring

private theorem smallCosDefect {x : ℝ} (hx : |x| ≤ Real.pi) :
    x ^ 2 / 8 ≤ 1 - Real.cos x := by
  have hπ : 0 < Real.pi ^ 2 := by positivity [Real.pi_pos]
  have hπ' : Real.pi ^ 2 ≤ 16 := by
    nlinarith [Real.pi_pos, Real.pi_le_four,
      mul_nonneg Real.pi_pos.le (sub_nonneg.mpr Real.pi_le_four)]
  have h := Real.cos_le_one_sub_mul_cos_sq hx
  have hc : (1 : ℝ) / 8 ≤ 2 / Real.pi ^ 2 := by
    apply (le_div_iff₀ hπ).2
    linarith
  have hm := mul_le_mul_of_nonneg_right hc (sq_nonneg x)
  linarith

private theorem integratedCosDefect (x : ℝ) :
    min 1 (x ^ 2) / 12 ≤ ∫ t in (-1 : ℝ)..1, 1 - Real.cos (t * x) := by
  have hcos : Continuous (fun t : ℝ => Real.cos (t * x)) :=
    Real.continuous_cos.comp (continuous_id.mul continuous_const)
  have hfun : Continuous (fun t : ℝ => 1 - Real.cos (t * x)) :=
    continuous_const.sub hcos
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  by_cases hx : |x| ≤ 2
  · have hpoly : Continuous (fun t : ℝ => (x ^ 2 / 8) * t ^ 2) :=
      continuous_const.mul (continuous_id.pow 2)
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hab (hpoly.intervalIntegrable ..)
      (hfun.intervalIntegrable ..) (fun t ht => by
        have ht' : |t| ≤ 1 := abs_le.mpr ht
        have hb : |t * x| ≤ Real.pi := by
          rw [abs_mul]
          calc
            |t| * |x| ≤ 1 * 2 := mul_le_mul ht' hx (abs_nonneg _) (by norm_num)
            _ ≤ Real.pi := by simpa using Real.two_le_pi
        convert smallCosDefect hb using 1
        ring)
    rw [intervalIntegral.integral_const_mul, integral_pow] at hmono
    norm_num at hmono
    exact (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)).trans (by linarith)
  · have hx' : 2 < |x| := lt_of_not_ge hx
    have hx₀ : x ≠ 0 := by
      intro h
      norm_num [h] at hx'
    have hcosInt : (∫ t in (-1 : ℝ)..1, Real.cos (t * x)) =
        x⁻¹ * (Real.sin x - Real.sin (-x)) := by
      rw [intervalIntegral.integral_comp_mul_right _ hx₀, integral_cos]
      simp
    have hb : (∫ t in (-1 : ℝ)..1, Real.cos (t * x)) ≤ 1 := by
      rw [hcosInt]
      calc
        _ ≤ |x⁻¹ * (Real.sin x - Real.sin (-x))| := le_abs_self _
        _ ≤ 1 := by
          rw [abs_mul, abs_inv]
          have hsin : |Real.sin x - Real.sin (-x)| ≤ 2 := by
            rw [Real.sin_neg, sub_neg_eq_add, ← two_mul, abs_mul]
            norm_num [Real.abs_sin_le_one]
          simpa using (inv_mul_le_one₀ (lt_trans (by norm_num) hx')).2 (hsin.trans hx'.le)
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable ..)
      (hcos.intervalIntegrable ..), intervalIntegral.integral_const]
    simp only [smul_eq_mul, mul_one]
    linarith [min_le_left (1 : ℝ) (x ^ 2)]

private def angleCharacter {a b : ℕ} (i : Fin b) : Character a b where
  toFun x := AddCircle.homeomorphCircle' (x.toAdd.2 i)
  map_one' := by
    change AddCircle.homeomorphCircle' (0 : AddCircle (2 * Real.pi)) = 1
    exact Real.Angle.toCircle_zero
  map_mul' x y := by
    change AddCircle.homeomorphCircle' (x.toAdd.2 i + y.toAdd.2 i) =
      AddCircle.homeomorphCircle' (x.toAdd.2 i) * AddCircle.homeomorphCircle' (y.toAdd.2 i)
    exact Real.Angle.toCircle_add _ _

private theorem continuous_angleCharacter {a b : ℕ} (i : Fin b) :
    Continuous (angleCharacter (a := a) i) := by
  change Continuous (fun x : GStar a b => AddCircle.homeomorphCircle' (x.2 i))
  exact AddCircle.homeomorphCircle'.continuous.comp ((continuous_apply i).comp continuous_snd)

private theorem re_angleCharacter {a b : ℕ} (i : Fin b) (x : GStar a b) :
    (observe (angleCharacter i) x).re = Real.cos ((principalLift x).2 i) := by
  let z := AddCircle.homeomorphCircle' (x.2 i)
  change (z : ℂ).re = Real.cos (Complex.arg (z : ℂ))
  rw [Complex.cos_arg (Circle.coe_ne_zero z), Circle.norm_coe, div_one]

private theorem re_realCharacter {a b : ℕ} (i : Fin a) (t : ℝ) (x : GStar a b) :
    (observe (realCharacter i t) x).re = Real.cos (t * x.1 i) := by
  change ((Circle.exp (t * x.1 i) : Circle) : ℂ).re = _
  simp [Circle.coe_exp, Complex.exp_re, Complex.mul_re, Complex.mul_im]

private theorem weightedObserveDefect {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a b : ℕ}
    {v : Nat.Primes → Ω → ℕ} {d : Nat.Primes → ℕ → GStar a b}
    (hv : ∀ p, Measurable (v p)) (hg : HasGeometricValuations μ v) (hd : ∀ p, d p 0 = 0)
    (η : Character a b) (p : Nat.Primes) :
    (1 - (observe η (d p 1)).re) / (p.val : ℝ) ≤ 2 * (1 - ‖primeMean μ v d η p‖ ^ 2) := by
  have hp : (2 : ℝ) ≤ p.val := by exact_mod_cast p.property.two_le
  have hhalf : 1 / (p.val : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
  have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (show (1 : ℝ) / 2 ≤ 1 - 1 / (p.val : ℝ) by linarith) 2
  have hnonneg : 0 ≤ (1 - (observe η (d p 1)).re) / (p.val : ℝ) := by
    refine div_nonneg (sub_nonneg.mpr ?_) (prime_cast_pos p).le
    exact (Complex.re_le_norm _).trans (observe_norm _ _).le
  have h := mul_le_mul_of_nonneg_right hsq hnonneg
  have hdef := primeMeanDefect hv hg hd η p
  have hdef' : 2 * (1 - 1 / (p.val : ℝ)) ^ 2 *
      ((1 - (observe η (d p 1)).re) / (p.val : ℝ)) ≤
      1 - ‖primeMean μ v d η p‖ ^ 2 := by
    convert hdef using 1
    ring
  linarith

private theorem min_one_add_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min 1 (x + y) ≤ min 1 x + min 1 y := by
  by_cases h₁ : x ≤ 1
  · rw [min_eq_right h₁]
    by_cases h₂ : y ≤ 1
    · rw [min_eq_right h₂]
      exact min_le_right _ _
    · rw [min_eq_left (le_of_not_ge h₂)]
      linarith [min_le_left (1 : ℝ) (x + y)]
  · rw [min_eq_left (le_of_not_ge h₁)]
    have := le_min (by norm_num : (0 : ℝ) ≤ 1) hy
    linarith [min_le_left (1 : ℝ) (x + y)]

private theorem min_one_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) :
    min 1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, min 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (min_one_add_le _ _ (hf i) (Finset.sum_nonneg fun j _ => hf j)).trans
      (add_le_add_right ih _)

theorem summablePrimeEnergy : summablePrimeEnergyStatement := by
  classical
  intro Ω mΩ μ _ a b v d B T h hg hd
  let realTerm (i : Fin a) (p : Nat.Primes) :=
    min 1 ((d p 1).1 i ^ 2) / (p.val : ℝ)
  let angleTerm (i : Fin b) (p : Nat.Primes) :=
    ((principalLift (d p 1)).2 i ^ 2) / (p.val : ℝ)
  have hreal (i : Fin a) : Summable (realTerm i) := by
    obtain ⟨_, C, hC⟩ := TailCharacterBound.realCharacterBound h i (-1) 1
    refine summable_of_sum_le (fun p => by dsimp [realTerm]; positivity) (c := 48 * C) ?_
    intro s
    let g (p : Nat.Primes) (t : ℝ) := (1 - Real.cos (t * (d p 1).1 i)) / (p.val : ℝ)
    have hgcont (p : Nat.Primes) : Continuous (g p) :=
      (continuous_const.sub (Real.continuous_cos.comp (continuous_id.mul continuous_const))).div_const _
    have hsumcont : Continuous (fun t => ∑ p ∈ s, g p t) :=
      continuous_finsetSum _ fun p _ => hgcont p
    have hab : (-1 : ℝ) ≤ 1 := by norm_num
    have hIntegral : (∫ t in (-1 : ℝ)..1, ∑ p ∈ s, g p t) ≤ 4 * C := by
      calc
        _ ≤ ∫ _ : ℝ in (-1 : ℝ)..1, 2 * C := by
          refine intervalIntegral.integral_mono_on hab (hsumcont.intervalIntegrable ..)
            (continuous_const.intervalIntegrable ..) ?_
          intro t ht
          let F (p : Nat.Primes) := 1 - ‖primeMean μ v d (realCharacter i t) p‖ ^ 2
          obtain ⟨hs, hts⟩ := hC t ht
          have hnonneg (p : Nat.Primes) : 0 ≤ F p := by
            have hn : ‖primeMean μ v d (realCharacter i t) p‖ ≤ 1 := by
              simpa only [primeMean, observe_norm, integral_const, probReal_univ, one_smul] using
                (norm_integral_le_integral_norm (μ := μ)
                  (fun ω => observe (realCharacter i t) (d p (v p ω))))
            exact sub_nonneg.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg _) hn 2)
          calc
            ∑ p ∈ s, g p t ≤ ∑ p ∈ s, 2 * F p :=
              Finset.sum_le_sum fun p _ => by
                simpa only [g, F, re_realCharacter] using
                  weightedObserveDefect h.measurableVal hg hd (realCharacter i t) p
            _ ≤ 2 * C := by
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left ((hs.sum_le_tsum s (fun p _ => hnonneg p)).trans hts)
                (by norm_num)
        _ = 4 * C := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hterm (p : Nat.Primes) : realTerm i p / 12 ≤ ∫ t in (-1 : ℝ)..1, g p t := by
      rw [show (fun t => g p t) = (fun t => (1 - Real.cos (t * (d p 1).1 i)) / (p.val : ℝ)) from rfl,
        intervalIntegral.integral_div]
      dsimp [realTerm]
      rw [div_right_comm]
      exact div_le_div_of_nonneg_right (integratedCosDefect _) (prime_cast_pos p).le
    rw [intervalIntegral.integral_finsetSum (fun p _ => (hgcont p).intervalIntegrable ..)] at hIntegral
    have hsum := (Finset.sum_le_sum fun p (_ : p ∈ s) => hterm p).trans hIntegral
    rw [← Finset.sum_div] at hsum
    linarith
  have hangle (i : Fin b) : Summable (angleTerm i) := by
    obtain ⟨_, hs⟩ := TailCharacterBound.fixedCharacterBound h (angleCharacter i)
      (continuous_angleCharacter i)
    refine (hs.mul_left 16).of_nonneg_of_le (fun p => by dsimp [angleTerm]; positivity) ?_
    intro p
    let x := (principalLift (d p 1)).2 i
    have hx : |x| ≤ Real.pi :=
      abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
    have h₁ := div_le_div_of_nonneg_right (smallCosDefect hx) (prime_cast_pos p).le
    have h₂ := weightedObserveDefect h.measurableVal hg hd (angleCharacter i) p
    rw [re_angleCharacter] at h₂
    dsimp [angleTerm, x] at *
    rw [div_right_comm] at h₁
    linarith
  have hcoords : Summable (fun p => (∑ i, realTerm i p) + ∑ i, angleTerm i p) :=
    (summable_sum fun i _ => hreal i).add (summable_sum fun i _ => hangle i)
  refine hcoords.of_nonneg_of_le (fun p => by positivity) ?_
  intro p
  rw [size, Real.sq_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
  unfold realTerm angleTerm
  rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (prime_cast_pos p).le
  exact (min_one_add_le _ _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans <|
    add_le_add (min_one_sum_le _ _ fun _ => sq_nonneg _) (min_le_right _ _)

theorem primeEnergyFinite : primeEnergyFiniteStatement := by
  intro Ω mΩ μ _ D _ _ K a b e A γ ψ v B T h hg
  refine Summable.tsum_ofReal_lt_top (summablePrimeEnergy h hg ?_)
  intro p
  simp [PrimeIncrementsSpec.primeIncrement, A.property p, unitClass]

end

end ArithmeticShiftLaws
