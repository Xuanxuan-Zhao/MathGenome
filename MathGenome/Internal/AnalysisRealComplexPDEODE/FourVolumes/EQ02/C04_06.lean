import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C04_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.OrderedTerms
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
open D13Unified Ch07.LinearSystemExistence Set
open scoped Matrix Matrix.Norms.Operator
namespace FourVolumes.EQ02.C04_06
open OrderedExpTypes

theorem expansion : OrderedExpTypes.expansion := ⟨OrderedTerms.series, OrderedTerms.uniform_sum⟩

theorem growth : OrderedExpTypes.growth := by
  intro 𝕂 _ n E _ _ e I A hA s hs t ht
  let := e.toLinearEquiv.finiteDimensional
  let := FiniteDimensional.complete ℝ E
  exact Ch07.EvolutionMatrix.norm_bound_in 𝕂 n e I A s hs hA t ht

private lemma dpow {𝕂 : Type} [RCLike 𝕂] {n : ℕ}
    {B : ℝ → Matrix (Fin n) (Fin n) 𝕂} {J : Set ℝ} {r : ℝ}
    {a : Matrix (Fin n) (Fin n) 𝕂} (h : HasDerivWithinAt B a J r)
    (hc : Commute a (B r)) (m : ℕ) :
    HasDerivWithinAt (fun x => ((↑(m+1).factorial : ℝ)⁻¹) • B x ^ (m+1))
      (a * ((↑m.factorial : ℝ)⁻¹ • B r ^ m)) J r := by
  convert (h.fun_pow' (m+1)).const_smul ((↑(m+1).factorial : ℝ)⁻¹) using 1 <;> try rfl
  have he : (∑ i ∈ Finset.range (m+1), B r ^ ((m+1).pred - i) * a * B r ^ i) =
      ∑ _i ∈ Finset.range (m+1), a * B r ^ m := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← (hc.pow_right _).eq, mul_assoc, ← pow_add, Nat.pred_succ,
      Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  rw [he, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_smul_comm, Nat.factorial_succ, Nat.cast_mul]
  congr 1
  field_simp

theorem commuting : OrderedExpTypes.commuting := by
  intro 𝕂 _ n I A hA s hs B hc
  have hd (r) (hr : r ∈ I.carrier) : HasDerivWithinAt B (A r) I.carrier r :=
    hasDerivWithinAt_integral_on_interval I.ordConnected hA hs hr
  have terms (m : ℕ) (t) (ht : t ∈ I.carrier) :
      orderedTerm A m t s = (↑m.factorial : ℝ)⁻¹ • B t ^ m := by
    induction m generalizing t with
    | zero => simp [orderedTerm]
    | succ m ih =>
      let F := fun x => (↑(m+1).factorial : ℝ)⁻¹ • B x ^ (m+1)
      have dF (r) (hr : r ∈ I.carrier) :
          HasDerivWithinAt F (A r * orderedTerm A m r s) I.carrier r := by
        rw [ih r hr]
        exact dpow (hd r hr) (hc r hr) m
      have e := integral_eq_sub_on_interval I.ordConnected
        (x := F) (g := fun r => A r * orderedTerm A m r s)
        (fun r hr => (dF r hr).continuousWithinAt)
        (hA.mul (OrderedTerms.continuous_term hA hs m)) dF hs ht
      rw [show F s = 0 by simp [F, B], sub_zero] at e
      exact e
  have eq (t) (ht : t ∈ I.carrier) : evolution I A t s = NormedSpace.exp (B t) := by
    rw [← (OrderedTerms.series I A hA s hs t ht).1.tsum_eq, NormedSpace.exp_eq_tsum ℝ]
    exact tsum_congr fun m => terms m t ht
  intro t ht
  refine ⟨?_, eq t ht⟩
  rw [← eq t ht]
  exact (Ch07.EvolutionMatrix.hasDerivWithinAt_U I A s hs hA t ht).congr
    (fun r hr => (eq r hr).symm) (eq t ht).symm

theorem pairwiseCommute : OrderedExpTypes.pairwiseCommute := by
  intro 𝕂 _ n I A hA hc s hs t ht
  let B := fun x => ∫ r in s..x, A r
  have hd (r) (hr : r ∈ I.carrier) : HasDerivWithinAt B (A r) I.carrier r :=
    hasDerivWithinAt_integral_on_interval I.ordConnected hA hs hr
  have hb : ContinuousOn B I.carrier := fun r hr => (hd r hr).continuousWithinAt
  have e := integral_eq_sub_on_interval I.ordConnected
    (x := fun r => A t * B r - B r * A t) (g := fun _ => 0)
    ((continuousOn_const.mul hb).sub (hb.mul continuousOn_const)) continuousOn_const
    (fun r hr => by
      simpa only [(hc t ht r hr).eq, sub_self] using!
        ((hd r hr).const_mul (A t)).sub ((hd r hr).mul_const (A t))) hs ht
  simp only [show B s = 0 by simp [B], mul_zero, zero_mul, sub_zero,
    intervalIntegral.integral_zero] at e
  exact sub_eq_zero.mp e.symm

private abbrev M := Matrix (Fin 2) (Fin 2) ℝ
private def T (x y : ℝ) : M := !![0,x;0,y]
private def Y (x y : ℝ) : M := !![1,x;0,y]

private lemma diffMat {x y : ℝ → ℝ} {a b t : ℝ}
    (hx : HasDerivAt x a t) (hy : HasDerivAt y b t) (c : ℝ) :
    HasDerivAt (fun r => (!![c,x r;0,y r] : M)) (T a b) t := by
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact hasDerivAt_const t c
  · exact hx
  · exact hasDerivAt_const t 0
  · exact hy

private lemma prim (t : ℝ) : (∫ r in (0:ℝ)..t, triangular r) = T t (t^2/2) := by
  have hc : Continuous triangular := by
    unfold triangular
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => T r (r^2/2)) (f' := triangular) (a := 0) (b := t)
    (fun r _ => diffMat (hasDerivAt_id' r) (by
      convert ((hasDerivAt_id' r).pow 2).div_const 2 using 1
      norm_num) 0) (hc.intervalIntegrable _ _)
  rw [show T 0 (0^2/2) = 0 by ext i j; fin_cases i <;> fin_cases j <;> norm_num [T],
    sub_zero] at h
  exact h

private lemma topEntry (b f : ℝ → ℝ) (hb : Continuous b) (h0 : f 0 = 0)
    (hd : ∀ r, HasDerivAt f (b r) r) (t : ℝ) :
    evolution line (fun r => T 1 (b r)) t 0 0 1 = ∫ r in (0:ℝ)..t, Real.exp (f r) := by
  let g := fun r => Real.exp (f r)
  let x := fun u => ∫ r in (0:ℝ)..u, g r
  let V := fun u => Y (x u) (g u)
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun r => (hd r).exp.continuousAt
  have hA : Continuous (fun r => T 1 (b r)) := by unfold T; fun_prop
  have dV (r : ℝ) : HasDerivAt V (T 1 (b r) * V r) r := by
    have dx : HasDerivAt x (g r) r := intervalIntegral.integral_hasDerivAt_right
      (hg.intervalIntegrable _ _) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    convert diffMat dx (hd r).exp 1 using 1 <;> try rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, V, Y, g, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have init : V 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Y, x, g, h0]
  have hv := (Ch07.EvolutionMatrix.evolution ℝ 2 line (fun r => T 1 (b r))
    0 (mem_univ _) hA.continuousOn).2.2.2.2.2 V
    (fun r _ => (dV r).continuousAt.continuousWithinAt) init
    (fun r _ => (dV r).hasDerivWithinAt) (show t ∈ line.carrier from mem_univ _)
  exact congrArg (fun Z : M => Z 0 1) hv.symm

private lemma actual (t : ℝ) : evolution line triangular t 0 0 1 =
    ∫ r in (0:ℝ)..t, Real.exp (r^2/2) := by
  exact topEntry (fun r => r) (fun r => r^2/2) continuous_id (by simp)
    (fun r => by
      convert ((hasDerivAt_id' r).pow 2).div_const 2 using 1
      norm_num) t

private lemma ordinary (t : ℝ) :
    NormedSpace.exp (∫ r in (0:ℝ)..t, triangular r) 0 1 =
      ∫ r in (0:ℝ)..t, Real.exp (r*t/2) := by
  let C := T 1 (t/2)
  have hc := pairwiseCommute line (fun _ => C) continuousOn_const
    (fun _ _ _ _ => Commute.refl C) 0 (mem_univ _)
  have e := (commuting line (fun _ => C) continuousOn_const 0 (mem_univ _) hc t (mem_univ _)).2
  have eq : (∫ _r in (0:ℝ)..t, C) = T t (t^2/2) := by
    rw [intervalIntegral.integral_const, sub_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C, T]
    ring
  rw [prim, ← eq, ← e]
  exact topEntry (fun _ => t/2) (fun r => r*t/2) continuous_const (by simp)
    (fun r => by simpa using ((hasDerivAt_id' r).mul_const t).div_const 2) t

private lemma errorBound (t : ℝ) (ht : |t| ≤ 1) (f F : ℝ → ℝ)
    (hf : Continuous f) (h0 : F 0 = 0)
    (hd : ∀ r, HasDerivAt F (1 + f r) r)
    (hb : ∀ r : ℝ, |r| ≤ |t| → |f r| ≤ |t|^2) :
    |(∫ r in (0:ℝ)..t, Real.exp (f r)) - F t| ≤ |t|^5 := by
  have hi := (continuous_const.add hf : Continuous (fun r => 1 + f r)).intervalIntegrable
    (μ := MeasureTheory.volume) 0 t
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hi
  rw [h0, sub_zero] at e
  erw [← e, ← intervalIntegral.integral_sub (hf.rexp.intervalIntegrable _ _) hi,
    ← Real.norm_eq_abs, pow_succ |t| 4]
  refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := |t|^4) ?_) (by simp)
  intro r hr
  have hr' : |r| ≤ |t| := by
    apply abs_le.mpr
    exact ⟨le_trans (le_min (neg_nonpos.mpr (abs_nonneg _)) (neg_abs_le t)) hr.1.le,
      hr.2.trans (max_le (abs_nonneg _) (le_abs_self t))⟩
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs, ← sub_sub]
  have h := hb r hr'
  refine (Real.abs_exp_sub_one_sub_id_le (h.trans (by nlinarith [abs_nonneg t]))).trans ?_
  rw [← sq_abs (f r), show (4:ℕ) = 2*2 by rfl, pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

private lemma estimates (t : ℝ) (ht : |t| ≤ 1) :
    |evolution line triangular t 0 0 1 - (t + t^3/6)| ≤ |t|^5 ∧
    |NormedSpace.exp (∫ r in (0:ℝ)..t, triangular r) 0 1 - (t + t^3/4)| ≤ |t|^5 := by
  rw [actual, ordinary]
  constructor
  · refine errorBound t ht (fun r => r^2/2) (fun r => r + r^3/6) (by fun_prop)
      (by norm_num) ?_ ?_
    · intro r
      convert (hasDerivAt_id' r).add (((hasDerivAt_id' r).pow 3).div_const 6) using 1
      norm_num
      ring
    · intro r hr
      rw [abs_of_nonneg (by positivity : 0 ≤ r^2/2)]
      nlinarith [sq_abs r, pow_le_pow_left₀ (abs_nonneg _) hr 2]
  · have e := errorBound t ht (fun r => r*t/2) (fun r => r + r^2*t/4)
      (by fun_prop) (by norm_num) (fun r => by
        convert (hasDerivAt_id' r).add ((((hasDerivAt_id' r).pow 2).mul_const t).div_const 4) using 1
        norm_num
        ring) (fun r hr => by
        rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        nlinarith [mul_le_mul_of_nonneg_right hr (abs_nonneg t)])
    rwa [← pow_succ] at e

theorem exampleCubic : OrderedExpTypes.exampleCubic := by
  refine ⟨actual, estimates, 1/8, by norm_num, ?_, ?_⟩
  · dsimp only
    rw [prim]
    intro h
    have hh := congrArg (fun Z : M => Z 0 1) h.eq
    norm_num [triangular, T, Matrix.mul_apply, Fin.sum_univ_two] at hh
  · intro h
    obtain ⟨hu,hv⟩ := estimates (1/8) (by norm_num)
    dsimp only at h
    rw [h] at hu
    norm_num at hu hv
    linarith [(abs_le.mp hu).2, (abs_le.mp hv).1]

end FourVolumes.EQ02.C04_06
