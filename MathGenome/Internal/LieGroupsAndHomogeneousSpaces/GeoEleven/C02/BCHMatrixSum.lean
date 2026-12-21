import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.BCHMatrixSum
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.BCHMajorant
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.Positivity

noncomputable section

namespace GeoEleven.C02.BCHMatrixSum

open Finset Filter NormedSpace
open PowerSeries (coeff)
open scoped Matrix.Norms.Operator Nat ENat

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

abbrev sum {ι : Type u} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) : Matrix ι ι ℝ := Specs.GeoEleven.C02.BCHMatrixSum.sum A B

section Evaluation

variable {R : Type*} [NormedRing R]

private theorem summable_norm_coeff_mul {p q : PowerSeries R}
    (hp : Summable fun n => ‖coeff n p‖) (hq : Summable fun n => ‖coeff n q‖) :
    Summable fun n => ‖coeff n (p * q)‖ := by
  simpa only [PowerSeries.coeff_mul] using
    summable_norm_sum_mul_antidiagonal_of_summable_norm hp hq

variable [CompleteSpace R]

private theorem tsum_coeff_mul {p q : PowerSeries R}
    (hp : Summable fun n => ‖coeff n p‖) (hq : Summable fun n => ‖coeff n q‖) :
    (∑' n, coeff n (p * q)) = (∑' n, coeff n p) * ∑' n, coeff n q := by
  simpa only [PowerSeries.coeff_mul] using
    (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hp hq).symm

omit [CompleteSpace R] in
private theorem tsum_norm_coeff_mul_le {p q : PowerSeries R}
    (hp : Summable fun n => ‖coeff n p‖) (hq : Summable fun n => ‖coeff n q‖) :
    (∑' n, ‖coeff n (p * q)‖) ≤ (∑' n, ‖coeff n p‖) * ∑' n, ‖coeff n q‖ := by
  let f (n : ℕ) := ‖coeff n p‖
  let g (n : ℕ) := ‖coeff n q‖
  have hf : Summable f := hp
  have hg : Summable g := hq
  have hprod : Summable (fun ij : ℕ × ℕ => f ij.1 * g ij.2) :=
    hf.mul_of_nonneg hg (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hconv (n : ℕ) : ‖coeff n (p * q)‖ ≤ ∑ ij ∈ antidiagonal n, f ij.1 * g ij.2 := by
    rw [PowerSeries.coeff_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_mul_le _ _)
  exact ((summable_norm_coeff_mul hp hq).tsum_le_tsum hconv
    (summable_sum_mul_antidiagonal_of_summable_mul hprod)).trans_eq
    (hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hprod).symm

private theorem evaluate_coeff_pow [NormOneClass R] (p : PowerSeries R)
    (hp : Summable fun n => ‖coeff n p‖) (k : ℕ) :
    (Summable fun n => ‖coeff n (p ^ k)‖) ∧
      (∑' n, coeff n (p ^ k)) = (∑' n, coeff n p) ^ k ∧
      (∑' n, ‖coeff n (p ^ k)‖) ≤ (∑' n, ‖coeff n p‖) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero, PowerSeries.coeff_one, apply_ite, norm_one, norm_zero]
    exact ⟨(hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable,
      (hasSum_ite_eq (0 : ℕ) (1 : R)).tsum_eq,
      (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).tsum_eq.le⟩
  | succ k ih =>
    rw [pow_succ, pow_succ (∑' n, coeff n p), pow_succ (∑' n, ‖coeff n p‖)]
    exact ⟨summable_norm_coeff_mul ih.1 hp,
      (tsum_coeff_mul ih.1 hp).trans (congrArg (· * (∑' n, coeff n p)) ih.2.1),
      (tsum_norm_coeff_mul_le ih.1 hp).trans
        (mul_le_mul_of_nonneg_right ih.2.2 (tsum_nonneg fun _ => norm_nonneg _))⟩

variable [NormOneClass R] [NormedAlgebra ℝ R]

set_option maxHeartbeats 600000 in
/-- The exponential expansion can be summed first in either index. The
row sums of the norms are bounded by the scalar exponential series. -/
private theorem tsum_coeff_exponential (p : PowerSeries R)
    (hp : Summable fun n => ‖coeff n p‖) (hzero : p.constantCoeff = 0) :
    (∑' n, ∑ k ∈ range (n + 1), (k.factorial : ℝ)⁻¹ • coeff n (p ^ k)) =
      exp (∑' n, coeff n p) := by
  let a (k : ℕ) : ℝ := (k.factorial : ℝ)⁻¹
  let f (k n : ℕ) : R := a k • coeff n (p ^ k)
  let S : ℝ := ∑' n, ‖coeff n p‖
  have hS : 0 ≤ S := tsum_nonneg fun _ => norm_nonneg _
  have ha (k : ℕ) : 0 ≤ a k := by dsimp [a]; positivity
  have hrow (k : ℕ) : Summable (fun n => ‖f k n‖) := by
    simp only [f, norm_smul, Real.norm_of_nonneg (ha k)]
    exact (evaluate_coeff_pow p hp k).1.mul_left _
  have hbound (k : ℕ) : (∑' n, ‖f k n‖) ≤ a k * S ^ k := by
    simp only [f, norm_smul, Real.norm_of_nonneg (ha k)]
    rw [(evaluate_coeff_pow p hp k).1.tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (evaluate_coeff_pow p hp k).2.2 (ha k)
  have hexp : Summable (fun k => a k * S ^ k) := by
    simpa only [a, smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (ha _) (pow_nonneg hS _))]
      using norm_expSeries_summable' (𝕂 := ℝ) S
  have hdouble : Summable (fun x : ℕ × ℕ => ‖f x.1 x.2‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2
      ⟨hrow, hexp.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) hbound⟩
  have hcol (n : ℕ) : (∑' k, f k n) = ∑ k ∈ range (n + 1), f k n := by
    apply tsum_eq_sum
    intro k hk
    have hnk : n < k := by simpa using hk
    have ho : (n : ℕ∞) < (p ^ k).order :=
      (WithTop.coe_lt_coe.mpr hnk).trans_le
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hzero)
    simp [f, PowerSeries.coeff_of_lt_order n ho]
  have heval (k : ℕ) : (∑' n, f k n) = a k • (∑' n, coeff n p) ^ k := by
    rw [show (∑' n, f k n) = a k • ∑' n, coeff n (p ^ k) from
      (evaluate_coeff_pow p hp k).1.of_norm.tsum_const_smul _,
      (evaluate_coeff_pow p hp k).2.1]
  calc
    _ = ∑' n, ∑' k, f k n := by simp only [hcol, f, a]
    _ = ∑' k, ∑' n, f k n := by
      exact hdouble.of_norm.tsum_comm
    _ = _ := by
      simp_rw [heval]
      exact (exp_series_hasSum_exp' (𝕂 := ℝ) (∑' n, coeff n p)).tsum_eq

end Evaluation

variable {ι : Type u} [Fintype ι] [DecidableEq ι] [Nonempty ι]

open Specs.GeoEleven.C02.BCHMatrixCoefficients (expLinear)

omit [Nonempty ι] in
private theorem summable_norm_expLinear (A : Matrix ι ι ℝ) :
    Summable fun n => ‖coeff n (expLinear A)‖ := by
  simpa only [expLinear,
    PowerSeries.coeff_mk] using norm_expSeries_summable' (𝕂 := ℝ) A

omit [Nonempty ι] in
private theorem tsum_expLinear (A : Matrix ι ι ℝ) :
    (∑' n, coeff n (expLinear A)) = exp A := by
  rw [show (fun n => coeff n (expLinear A)) =
      (fun n : ℕ => (n.factorial : ℝ)⁻¹ • A ^ n) from funext fun n => PowerSeries.coeff_mk n _]
  exact (exp_series_hasSum_exp' (𝕂 := ℝ) A).tsum_eq

theorem exp_sum (A B : Matrix ι ι ℝ) (h : ‖A‖ + ‖B‖ < Real.log 2) :
    exp (sum A B) = exp A * exp B := by
  obtain ⟨r, hrad, hr⟩ := exists_between h
  have hr₀ := (add_nonneg (norm_nonneg A) (norm_nonneg B)).trans_lt hrad
  let p := PowerSeries.mk fun n => BCHPolynomials.B n A B
  have hp : Summable fun n => ‖coeff n p‖ := by
    simpa only [p, PowerSeries.coeff_mk, coe_normSeminorm] using
      BCHMajorant.summable_norm_B (normSeminorm ℝ (Matrix ι ι ℝ))
        (by simpa only [coe_normSeminorm] using (norm_one : ‖(1 : Matrix ι ι ℝ)‖ = 1))
        (by simpa only [coe_normSeminorm] using
          (norm_mul_le : ∀ X Y : Matrix ι ι ℝ, ‖X * Y‖ ≤ ‖X‖ * ‖Y‖))
        r hr₀ hr A B hrad.le
  have hzero : p.constantCoeff = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk, BCHPolynomials.B_zero]
  have hc (n : ℕ) : (∑ k ∈ range (n + 1), (k.factorial : ℝ)⁻¹ • coeff n (p ^ k)) =
      coeff n (expLinear A * expLinear B) := by
    have he := BCHMatrixCoefficients.expBCH A B
    change BCHMatrixCoefficients.formalExp p = _ at he
    rw [show (∑ k ∈ range (n + 1), (k.factorial : ℝ)⁻¹ • coeff n (p ^ k)) =
      coeff n (BCHMatrixCoefficients.formalExp p) by
        unfold BCHMatrixCoefficients.formalExp Specs.GeoEleven.C02.BCHMatrixCoefficients.formalExp
        rw [PowerSeries.coeff_mk], he]
    unfold BCHMatrixCoefficients.U Specs.GeoEleven.C02.BCHMatrixCoefficients.U
    rw [add_comm, sub_add_cancel]
  have hs := (tsum_coeff_exponential p hp hzero).symm
  simp_rw [hc] at hs
  have hmul := tsum_coeff_mul (summable_norm_expLinear A) (summable_norm_expLinear B)
  have hfinal := hs.trans (hmul.trans (congrArg₂ (· * ·) (tsum_expLinear A) (tsum_expLinear B)))
  have hsum : (∑' n, coeff n p) = sum A B := tsum_congr fun n => PowerSeries.coeff_mk n _
  exact (congrArg exp hsum).symm.trans hfinal

open _root_.LieAlgebrasAndRepresentations.NilpotentBCH

omit [Nonempty ι] in
private theorem continuous_word {V : Type*} (f : Matrix ι ι ℝ × Matrix ι ι ℝ → V → Matrix ι ι ℝ)
    (hf : ∀ i, Continuous (fun x => f x i)) (w : Word V) :
    Continuous (fun x => w.eval (k := ℝ) (f x)) := by
  induction w with
  | letter i => exact hf i
  | bracket a b ha hb =>
    change Continuous (fun x => a.eval (k := ℝ) (f x) * b.eval (k := ℝ) (f x) -
      b.eval (k := ℝ) (f x) * a.eval (k := ℝ) (f x))
    exact (ha.mul hb).sub (hb.mul ha)

omit [Nonempty ι] in
private theorem continuous_B (n : ℕ) :
    Continuous (fun x : Matrix ι ι ℝ × Matrix ι ι ℝ => BCHPolynomials.B n x.1 x.2) := by
  change Continuous (fun x : Matrix ι ι ℝ × Matrix ι ι ℝ =>
    (BCHPolynomials.polynomial n).eval (inputMap x.1 x.2))
  let f (x : Matrix ι ι ℝ × Matrix ι ι ℝ) (i : _root_.LieAlgebrasAndRepresentations.FormalBCH.Two ℝ) :
      Matrix ι ι ℝ := inputMap x.1 x.2 i
  have hf (i : _root_.LieAlgebrasAndRepresentations.FormalBCH.Two ℝ) :
      Continuous (fun x : Matrix ι ι ℝ × Matrix ι ι ℝ => f x i) := by
    change Continuous (fun x : Matrix ι ι ℝ × Matrix ι ι ℝ => i 0 • x.1 + i 1 • x.2)
    exact (continuous_fst.const_smul (i 0)).add (continuous_snd.const_smul (i 1))
  change Continuous (fun x => (List.map (fun a => a.1 • a.2.eval (k := ℝ) (f x))
    (BCHPolynomials.polynomial n)).sum)
  generalize BCHPolynomials.polynomial n = terms
  induction terms with
  | nil => exact continuous_const
  | cons term terms ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ((continuous_word _ hf term.2).const_smul term.1).add ih

private theorem norm_B_le (A B : Matrix ι ι ℝ) (n : ℕ) :
    ‖BCHPolynomials.B n A B‖ ≤ BCHMajorant.majorant n * (‖A‖ + ‖B‖) ^ n := by
  simpa only [coe_normSeminorm] using
    BCHMajorant.norm_B_le (normSeminorm ℝ (Matrix ι ι ℝ))
      (by simpa only [coe_normSeminorm] using (norm_one : ‖(1 : Matrix ι ι ℝ)‖ = 1))
      (by simpa only [coe_normSeminorm] using
        (norm_mul_le : ∀ X Y : Matrix ι ι ℝ, ‖X * Y‖ ≤ ‖X‖ * ‖Y‖)) A B n

set_option maxHeartbeats 800000 in
theorem continuousOn_sum :
    ContinuousOn (fun x : Matrix ι ι ℝ × Matrix ι ι ℝ => sum x.1 x.2)
      {x | ‖x.1‖ + ‖x.2‖ < Real.log 2} := by
  intro x hx
  change ‖x.1‖ + ‖x.2‖ < Real.log 2 at hx
  obtain ⟨r, hxr, hr⟩ := exists_between hx
  have hr₀ : 0 < r := (add_nonneg (norm_nonneg x.1) (norm_nonneg x.2)).trans_lt hxr
  have hopen : IsOpen {y : Matrix ι ι ℝ × Matrix ι ι ℝ | ‖y.1‖ + ‖y.2‖ < r} :=
    isOpen_lt (continuous_fst.norm.add continuous_snd.norm) continuous_const
  let D : Set (Matrix ι ι ℝ × Matrix ι ι ℝ) := {y | ‖y.1‖ + ‖y.2‖ < r}
  let terms (n : ℕ) (y : Matrix ι ι ℝ × Matrix ι ι ℝ) := BCHPolynomials.B n y.1 y.2
  have hterms (n : ℕ) : ContinuousOn (terms n) D := (continuous_B n).continuousOn
  have hbound (n : ℕ) (y : Matrix ι ι ℝ × Matrix ι ι ℝ) (hy : y ∈ D) :
      ‖terms n y‖ ≤ BCHMajorant.majorant n * r ^ n := by
    change ‖y.1‖ + ‖y.2‖ < r at hy
    exact (norm_B_le y.1 y.2 n).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (add_nonneg (norm_nonneg _) (norm_nonneg _)) hy.le _)
        (BCHMajorant.majorant_nonneg _))
  have hc := continuousOn_tsum hterms (BCHMajorant.summable_majorant r hr₀ hr) hbound
  exact ((hc x hxr).continuousAt (hopen.mem_nhds hxr)).continuousWithinAt

theorem tendsto_sum_zero :
    Tendsto (fun x : Matrix ι ι ℝ × Matrix ι ι ℝ => sum x.1 x.2)
      (nhds (0, 0)) (nhds 0) := by
  have hopen : IsOpen {y : Matrix ι ι ℝ × Matrix ι ι ℝ | ‖y.1‖ + ‖y.2‖ < Real.log 2} :=
    isOpen_lt (continuous_fst.norm.add continuous_snd.norm) continuous_const
  have hmem : (0, 0) ∈ {y : Matrix ι ι ℝ × Matrix ι ι ℝ | ‖y.1‖ + ‖y.2‖ < Real.log 2} := by
    simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hz (n : ℕ) : BCHPolynomials.B n (0 : Matrix ι ι ℝ) 0 = 0 := by
    cases n with
    | zero => exact BCHPolynomials.B_zero _ _
    | succ n =>
      have h := norm_B_le (0 : Matrix ι ι ℝ) 0 (n + 1)
      simpa using h
  have hsum : sum (0 : Matrix ι ι ℝ) 0 = 0 := by
    change (∑' n, BCHPolynomials.B n (0 : Matrix ι ι ℝ) 0) = 0
    simp [hz]
  simpa only [hsum] using
    ((continuousOn_sum (ι := ι) (0, 0) hmem).continuousAt (hopen.mem_nhds hmem)).tendsto

end GeoEleven.C02.BCHMatrixSum
