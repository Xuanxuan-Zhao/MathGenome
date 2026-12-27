import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.IndependentMax
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Real Set
noncomputable section
namespace JointAnalysis.AN08

private abbrev γ := gaussianReal 0 1
private def K : ℝ := (√(2 * π))⁻¹ * exp (-1)

private lemma Kpos : 0 < K := by unfold K; positivity

private lemma unitMass (t : ℝ) :
    K * exp (-(t^2)) ≤ γ.real (Icc t (t+1)) := by
  rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  have h := setIntegral_mono_on (μ := volume) (s := Icc t (t+1))
    (f := fun _ => K * exp (-(t^2))) (integrableOn_const (by simp))
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc
  rw [setIntegral_const, Real.volume_real_Icc, add_sub_cancel_left, max_eq_left zero_le_one,
    smul_eq_mul, one_mul] at h
  apply h
  intro x hx
  simp only [K, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  obtain ⟨hl, hu⟩ := hx
  nlinarith [sq_nonneg (t-1), mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),
    sq_nonneg (x-t), sq_nonneg (t-(x-t))]

private lemma failBound (m : ℕ) (hm : 2 ≤ m) :
    (γ.real (Icc (√(log ((m:ℝ)+1))) (√(log ((m:ℝ)+1))+1))ᶜ) ^ (m-1) ≤
      exp (-K/3) := by
  let t := √(log ((m:ℝ)+1))
  let p := γ.real (Icc t (t+1))
  have hp : K ≤ p * ((m:ℝ)+1) := by
    have h := unitMass t
    rw [show t^2 = log ((m:ℝ)+1) from Real.sq_sqrt (log_nonneg (by simp)),
      exp_neg, exp_log (by positivity), ← div_eq_mul_inv] at h
    exact (div_le_iff₀ (by positivity)).mp h
  have h0 : 0 ≤ p := measureReal_nonneg
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  calc
    _ ≤ exp (-p) ^ (m-1) := by
      apply pow_le_pow_left₀ measureReal_nonneg
      rw [probReal_compl_eq_one_sub measurableSet_Icc]
      exact (show 1 - p ≤ exp (-p) by linarith [add_one_le_exp (-p)])
    _ ≤ _ := by
      rw [← exp_nat_mul, exp_le_exp, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      nlinarith

private lemma intMax {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (G : ι → Ω → ℝ) (h : ∀ i, Integrable (G i) P)
    (s : Finset ι) (hs : s.Nonempty) :
    Integrable (fun ω => s.sup' hs (fun i => G i ω)) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    by_cases hn : s.Nonempty
    · simp_rw [Finset.sup'_insert hn]
      exact (h a).sup (ih hn)
    · simp [Finset.not_nonempty_iff_eq_empty.mp hn, h]

private lemma rectangle {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G : Fin m → Ω → ℝ} (hi : iIndepFun G P) (hl : ∀ i, HasLaw (G i) γ P)
    (a : Fin m) (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    P.real (⋂ i ∈ Finset.univ, G i ⁻¹' (if i = a then A else B)) =
      γ.real A * γ.real B ^ (m-1) := by
  let S := fun i : Fin m => if i = a then A else B
  have hs : ∀ i, MeasurableSet (S i) := by
    intro i
    unfold S
    split <;> assumption
  rw [Measure.real, hi.measure_inter_preimage_eq_mul Finset.univ
    (sets := S) (fun i _ => hs i), ENNReal.toReal_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have he (i : Fin m) : (P (G i ⁻¹' S i)).toReal = γ.real (S i) :=
    (hl i).measureReal_eq (p := fun x => x ∈ S i) (hs i)
  simp_rw [he]
  rw [show S a = A by simp [S]]
  congr 1
  calc
    _ = ∏ _i ∈ Finset.univ.erase a, γ.real B := by
      apply Finset.prod_congr rfl
      intro i h
      simp [S, (Finset.mem_erase.mp h).1]
    _ = _ := by simp [Finset.card_erase_of_mem]

theorem independent_gaussian_max :
  ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (hm : 2 ≤ m)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Fin m → Ω → ℝ), iIndepFun G P →
    (∀ i, HasLaw (G i) (gaussianReal 0 1) P) →
    c * Real.sqrt (Real.log ((m : ℝ) + 1)) ≤
      ∫ ω, Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i => G i ω) ∂P := by
  let A := Icc (-1 : ℝ) (-1 + 1)
  have ha : 0 < γ.real A := lt_of_lt_of_le (mul_pos Kpos (exp_pos _)) (unitMass (-1))
  have hb : exp (-K/3) < 1 := exp_lt_one_iff.mpr (by linarith [Kpos])
  refine ⟨γ.real A * (1 - exp (-K/3)), mul_pos ha (sub_pos.mpr hb), ?_⟩
  intro m hm Ω _ P _ G hi hl
  let a : Fin m := ⟨0, by omega⟩
  have hn : (Finset.univ : Finset (Fin m)).Nonempty := ⟨a, Finset.mem_univ _⟩
  let M := fun ω => Finset.univ.sup' hn (fun i => G i ω)
  let t := √(log ((m:ℝ)+1))
  let B := (Icc t (t+1))ᶜ
  let R := ⋂ i ∈ Finset.univ, G i ⁻¹' (if i = a then A else B)
  let D := {ω | t ≤ (M - G a) ω}
  have leM (i : Fin m) (ω : Ω) : G i ω ≤ M ω :=
    Finset.le_sup' (fun j => G j ω) (Finset.mem_univ i)
  have hsub : G a ⁻¹' A ⊆ R ∪ D := by
    intro ω hω
    by_cases hd : ω ∈ D
    · exact Or.inr hd
    left
    refine mem_iInter₂.mpr fun i _ => ?_
    rw [mem_preimage]
    split
    · subst i
      exact hω
    · intro hx
      apply hd
      change t ≤ M ω - G a ω
      have hu : G a ω ≤ -1 + 1 := hω.2
      linarith [hx.1, leM i ω]
  have hP := (measureReal_mono (μ := P) hsub).trans (measureReal_union_le R D)
  have hGa : P.real (G a ⁻¹' A) = γ.real A :=
    (hl a).measureReal_eq (p := fun x => x ∈ A) measurableSet_Icc
  have hR : P.real R = γ.real A * γ.real B ^ (m-1) :=
    rectangle hi hl a A B measurableSet_Icc measurableSet_Icc.compl
  rw [hGa, hR] at hP
  have hf : γ.real B ^ (m-1) ≤ exp (-K/3) := failBound m hm
  have hd : γ.real A * (1 - exp (-K/3)) ≤ P.real D := by
    nlinarith [mul_le_mul_of_nonneg_left hf ha.le]
  have hG : ∀ i, Integrable (G i) P := fun i => (hl i).integrable IsGaussian.integrable_id
  have hM : Integrable M P := intMax G hG _ hn
  have hMarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P fun ω => sub_nonneg.mpr (leM a ω)) (hM.sub (hG a)) t
  rw [integral_sub hM (hG a), (hl a).integral_eq, integral_id_gaussianReal, sub_zero] at hMarkov
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _)).trans hMarkov

end JointAnalysis.AN08
