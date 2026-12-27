import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.RadLaw
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.Rademacher
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.SignLaw
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open MeasureTheory Set
namespace JointAnalysis.AN08

private def digits (N : ℕ) (x : ℝ) (i : Fin N) : Bool :=
  decide (rademacher (i.val+1) x = 1)

private def fiber {N : ℕ} (ω : Fin N → Bool) :=
  {x : ℝ | x ∈ Ico (0 : ℝ) 1 ∧ digits N x = ω}

private def cell (N k : ℕ) := Ico ((k : ℝ) / 2^N) (((k : ℝ)+1) / 2^N)

private lemma halves (N k : ℕ) :
    cell N k = cell (N+1) (2*k) ∪ cell (N+1) (2*k+1) := by
  unfold cell
  push_cast
  rw [pow_succ]
  have h : (0 : ℝ) < 2^N := by positivity
  ext x
  simp only [mem_union, mem_Ico, div_le_iff₀ h, lt_div_iff₀ h,
    div_le_iff₀ (mul_pos h zero_lt_two), lt_div_iff₀ (mul_pos h zero_lt_two)]
  constructor
  · intro ⟨a,b⟩
    by_cases c : x * 2^N * 2 < 2 * k + 1
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨a,b⟩|⟨a,b⟩) <;> constructor <;> linarith

private lemma fiber_cell {N : ℕ} (ω : Fin N → Bool) :
    ∃ k, fiber ω = cell N k := by
  induction N with
  | zero =>
    refine ⟨0, ?_⟩
    ext x
    simp [fiber, cell, Subsingleton.elim (digits 0 x) ω]
  | succ n ih =>
    obtain ⟨k,h⟩ := ih (fun i => ω i.castSucc)
    have hs : fiber ω = {x | x ∈ cell n k ∧
        decide (rademacher (n+1) x = 1) = ω (Fin.last n)} := by
      rw [← h]
      ext x
      change (_ ∧ digits _ x = ω) ↔ (_ ∧ digits n x = _) ∧
        digits (n+1) x (Fin.last n) = _
      constructor
      · rintro ⟨hx,rfl⟩
        exact ⟨⟨hx,rfl⟩,rfl⟩
      · rintro ⟨⟨hx,he⟩,hl⟩
        refine ⟨hx, funext ?_⟩
        intro i
        cases i using Fin.lastCases with
        | last => exact hl
        | cast j => exact congrFun he j
    rw [hs, halves]
    have even : ∀ x ∈ cell (n+1) (2*k), rademacher (n+1) x = 1 := by
      intro x hx
      rw [rademacher_on_cell _ (2*k) hx, ite_eq_left (by omega)]
    have odd : ∀ x ∈ cell (n+1) (2*k+1), rademacher (n+1) x = -1 := by
      intro x hx
      rw [rademacher_on_cell _ (2*k+1) hx, ite_eq_right (by omega)]
    cases ω (Fin.last n)
    · refine ⟨2*k+1, ?_⟩
      ext x
      simp only [mem_ofPred_eq, mem_union, decide_eq_false_iff_not]
      exact ⟨fun ⟨a,b⟩ => a.resolve_left (fun u => b (even x u)),
        fun u => ⟨Or.inr u, by rw [odd x u]; norm_num⟩⟩
    · refine ⟨2*k, ?_⟩
      ext x
      simp only [mem_ofPred_eq, mem_union, decide_eq_true_eq]
      exact ⟨fun ⟨a,b⟩ => a.resolve_right (fun u => by rw [odd x u] at b; norm_num at b),
        fun u => ⟨Or.inl u, even x u⟩⟩

private lemma digit_sign (N : ℕ) (x : ℝ) (i : Fin N) :
    SignLaw.sign i (digits N x) = rademacher (i.val+1) x := by
  simp only [SignLaw.sign, digits, decide_eq_true_eq]
  unfold rademacher Specs.rademacher
  split <;> norm_num

theorem radLaw (N : ℕ) (r : ℕ → ℝ → ℝ)
    (hr : ∀ j : ℕ, r (j+1) =ᵐ[radMeasure] rademacher (j+1))
    (F : (Fin N → ℝ) → ℝ) :
    (∫ x, F (fun i => r (i.val+1) x) ∂radMeasure) =
      SignLaw.expectation (fun ω => F (fun i => SignLaw.sign i ω)) := by
  classical
  let G := fun ω : Fin N → Bool => F (fun i => SignLaw.sign i ω)
  have he : (fun x => F (fun i => r (i.val+1) x)) =ᵐ[radMeasure]
      fun x => G (digits N x) := by
    have hall : ∀ᵐ x ∂radMeasure, ∀ j : ℕ, r (j+1) x = rademacher (j+1) x :=
      ae_all_iff.mpr hr
    filter_upwards [hall] with x hx
    exact congrArg F (funext fun i => (hx i.val).trans (digit_sign N x i).symm)
  rw [integral_congr_ae he, SignLaw.expectation_eq]
  change (∫ x in Ico (0 : ℝ) 1, G (digits N x)) = (∑ ω, G ω) / 2^N
  let H := fun ω : Fin N → Bool => (fiber ω).indicator (fun _ => G ω)
  have hi : ∀ ω, Integrable (H ω) volume := by
    intro ω
    obtain ⟨k,hk⟩ := fiber_cell ω
    unfold H
    rw [hk, cell, integrable_indicator_iff measurableSet_Ico]
    exact integrableOn_const (by simp [Real.volume_Ico])
  have hd : (Ico (0 : ℝ) 1).indicator (fun x => G (digits N x)) =
      fun x => ∑ ω, H ω x := by
    funext x
    by_cases hx : x ∈ Ico (0 : ℝ) 1
    · simp [H, fiber, indicator, hx, -Set.mem_Ico]
    · simp [H, fiber, indicator, hx, -Set.mem_Ico]
  rw [← integral_indicator measurableSet_Ico, hd,
    integral_finsetSum _ (fun ω _ => hi ω), Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ => ?_
  obtain ⟨k,hk⟩ := fiber_cell ω
  unfold H
  rw [hk, cell, integral_indicator_const _ measurableSet_Ico,
    Real.volume_real_Ico_of_le (by gcongr; linarith), smul_eq_mul]
  ring

private lemma sign_pair {N : ℕ} (i j : Fin N) :
    (SignLaw.expectation fun ω => SignLaw.sign i ω * SignLaw.sign j ω) =
      if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [SignLaw.expectation_sign i (fun t => t * t)]
    norm_num
  · have e := SignLaw.independent (fun k t =>
      (if k = i then t else 1) * (if k = j then t else 1))
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true] at e
    rw [e, ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    norm_num [h]

theorem radOrthogonal (i j : ℕ) (f g : ℝ → ℝ)
    (hf : f =ᵐ[radMeasure] rademacher (i+1))
    (hg : g =ᵐ[radMeasure] rademacher (j+1)) :
    (∫ x, f x * g x ∂radMeasure) = if i = j then 1 else 0 := by
  let a : Fin (i+j+1) := ⟨i, by omega⟩
  let b : Fin (i+j+1) := ⟨j, by omega⟩
  have e := radLaw (i+j+1) rademacher (fun _ => Filter.EventuallyEq.rfl)
    (fun v => v a * v b)
  refine (integral_congr_ae (hf.mul hg)).trans ?_
  simpa only [a, b, Fin.mk.injEq, Pi.mul_apply] using e.trans (sign_pair a b)

end JointAnalysis.AN08
