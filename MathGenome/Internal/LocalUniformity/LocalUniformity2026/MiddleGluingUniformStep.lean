import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MiddleGluingUniformStep
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.MiddleGluingCoordinates
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.MiddleGluingScalar
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.MiddleGluingLocalStep
open Filter
open scoped BigOperators Matrix

namespace LocalUniformity.MiddleGluingUniformStep

open MiddleGluingSpec MiddleGluingScalarSpec MiddleGluingCoordinatesSpec
open MiddleGluingLocalStepSpec MiddleGluingUniformStepSpec BchSpec

universe u v


def stageRelation_conditional : stageRelationType.{u,v} := stageRelationValue.{u,v}

section StageGrid

variable {N : NilpotentLieGroup.{u,v}} {k d Q j : ℕ}
    {M : FilteredNilmanifold N k} {L : LieFiltration N k}
    {B : GradedSubgroup M.toFilteredLieGroup}
    (Y : AdaptedIntegralBasis M d) (F : Stages B L) (T : StageMatrices Y.basis B L j Q)

private def coefficientGridData
    (X : Fin (k + 1) → Fin d → ℝ) (S : Finset ℕ) (r : ℕ → ℕ) :
    ProjectedGridData where
  dim := d
  labels := S
  residue := r
  coefficient v := if hv : v < k + 1 then X ⟨v, hv⟩ else 0
  transition v := if hv : v < k + 1 then T.project ⟨v, hv⟩ else 0
  height := Q

/-- A relation in the current stage yields the triangular approximation
hypothesis for its projected logarithmic coefficients. -/
private theorem stageGridData_valid
    (φ : F.group j →* Multiplicative (Fin (k + 1) → Fin d → ℝ))
    (hφval : ∀ g, φ g = Multiplicative.ofAdd (projectedCoordinates F Y.basis T g))
    (hφker : ∀ g, φ g = 1 ↔ g.val ∈ F.group (j + 1))
    (hgrid : ∀ g p r (i : Fin (k + 1)) a,
      let c (v : ℕ) : Fin d → ℝ :=
        if hv : v < k + 1 then projectedCoordinates F Y.basis T g ⟨v, hv⟩ else 0
      projectedCoordinates F Y.basis T (F.restrict j p r g) i a =
        (p : ℝ) ^ i.val * c i.val a +
          ∑ v ∈ Finset.Ioc i.val k,
            (v.choose i.val : ℝ) * (p : ℝ) ^ i.val * (r : ℝ) ^ (v - i.val) *
              realMatrix (T.project i) (c v) a)
    (hsmooth : ∀ g H A, Y.smoothOn g.val (gridInterval H) A →
      ∀ i a, |projectedCoordinates F Y.basis T g i a| ≤ ((d : ℝ) * Q * A) / H ^ i.val)
    (hrational : ∀ g R, Y.denominatorAtMost g.val R →
      ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ (Q : ℝ) ^ ((k + 1) * (d * d)) * R ∧
        ∀ i a, ∃ z : ℤ, (q : ℝ) * projectedCoordinates F Y.basis T g i a = (z : ℝ))
    (hQ : 1 ≤ Q) (g : F.group j) (S : Finset ℕ) (r : ℕ → ℕ)
    (e ρ : ℕ → F.group j) (b : ℕ → ℝ → N.G)
    {t P V A C : ℝ} (hP : 0 < P) (hPV : P ≤ V) (hd : (d : ℝ) ≤ t ^ C)
    (hQt : (Q : ℝ) ≤ Real.exp (t ^ C))
    (hden : (Q : ℝ) ^ ((k + 1) * (d * d)) * A ≤ Real.exp (t ^ C))
    (hsm : (d : ℝ) * Q * A ≤ Real.exp (t ^ C))
    (hS : P / Real.exp (t ^ C) ≤ (S.card : ℝ))
    (hrel : ∀ p ∈ S, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P ∧ r p ≤ p ∧
      Y.smoothOn (e p).val (gridInterval (V / P)) A ∧ B.Contains (b p) ∧
      Y.denominatorAtMost (ρ p).val A ∧
        restrictGrid p (r p) g.val = (e p).val * b p * (ρ p).val) :
    (coefficientGridData Y T (projectedCoordinates F Y.basis T g) S r).Valid k P V t C := by
  classical
  let data := coefficientGridData Y T (projectedCoordinates F Y.basis T g) S r
  have hP0 : 0 < V / P := div_pos (hP.trans_le hPV) hP
  have hheight (i : ℕ) : RationalOpsSpec.MatrixBounded Q (data.transition i) := by
    by_cases hi : i < k + 1
    · rw [show data.transition i = T.project ⟨i, hi⟩ from dite_eq_left hi]
      exact T.project_bound ⟨i, hi⟩
    · have he : data.transition i = 0 := dite_eq_right hi
      intro a b
      rw [he]
      simpa [RationalOpsSpec.height] using hQ
  refine ⟨hPV, hd, hQ, hQt, hheight, hS, ?_⟩
  intro p hp
  obtain ⟨hp1, hp2, hr, he, hb, hρ, heq⟩ := hrel p hp
  refine ⟨hp1, hp2, hr, ?_⟩
  let bp : F.group j := ⟨b p, F.middle j _ hb⟩
  have hb₀ : φ bp = 1 := (hφker bp).2 (F.middle (j + 1) _ hb)
  have hgρ : F.restrict j p (r p) g = e p * bp * ρ p :=
    Subtype.ext ((F.restrict_value j p (r p) g).trans heq)
  have hφ : φ (F.restrict j p (r p) g) = φ (e p) * φ (ρ p) := by
    simp only [hgρ, map_mul, hb₀, mul_one]
  have hcoord (i : Fin (k + 1)) (a : Fin d) :
      projectedCoordinates F Y.basis T (F.restrict j p (r p) g) i a =
      projectedCoordinates F Y.basis T (e p) i a +
        projectedCoordinates F Y.basis T (ρ p) i a := by
    rw [hφval, hφval, hφval] at hφ
    exact congrArg (fun f => f.toAdd i a) hφ
  obtain ⟨q, hq, hqA, hz⟩ := hrational (ρ p) A hρ
  intro i _ hik a
  change Fin d at a
  let ii : Fin (k + 1) := ⟨i, Nat.lt_succ_of_le hik⟩
  have hexp := hgrid g p (r p) ii a
  have hsump :
      projectedCoordinates F Y.basis T (F.restrict j p (r p) g) ii a =
        (p : ℝ) ^ i * data.coefficient i a +
          ∑ v ∈ Finset.Ioc i k, (v.choose i : ℝ) * (p : ℝ) ^ i * (r p : ℝ) ^ (v - i) *
            data.higher i v a := by
    rw [hexp]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    simp only [ProjectedGridData.higher, data, coefficientGridData, ii, dite_eq_left (Nat.lt_succ_of_le hik)]
    rfl
  change Approximable i (Real.exp (t ^ C)) (V / P)
    ((p : ℝ) ^ i * data.coefficient i a +
          ∑ v ∈ Finset.Ioc i k, (v.choose i : ℝ) * (p : ℝ) ^ i * (r p : ℝ) ^ (v - i) *
            data.higher i v a)
  rw [← hsump, hcoord]
  obtain ⟨z, hza⟩ := hz ii a
  refine ⟨z, q, hq, hqA.trans hden, ?_⟩
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hza' : projectedCoordinates F Y.basis T (ρ p) ii a = (z : ℝ) / q :=
    (eq_div_iff hqr.ne').2 (by rw [mul_comm, hza])
  rw [← hza', add_sub_cancel_right]
  exact (hsmooth (e p) _ _ he ii a).trans
    (div_le_div_of_nonneg_right hsm (pow_nonneg hP0.le _))

end StageGrid

private theorem exponentialPower {t A B Q : ℝ} {n : ℕ} (ht : 0 < t)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ Real.exp (t ^ A)) (hn : (n : ℝ) ≤ t ^ B) :
    Q ^ n ≤ Real.exp (t ^ (A + B)) := by
  calc
    _ ≤ Real.exp (t ^ A) ^ n := pow_le_pow_left₀ hQ0 hQ _
    _ = Real.exp ((n : ℝ) * t ^ A) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by
      rw [Real.exp_le_exp, Real.rpow_add ht, mul_comm (t ^ A)]
      exact mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg ht.le _)

/-- An upper bound with a fixed temperature exponent. -/
private def TemperatureBound (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in atTop, 0 ≤ f t ∧ f t ≤ Real.exp (t ^ C)

private theorem TemperatureBound.const (K : ℝ) (hK : 0 ≤ K) :
    TemperatureBound (fun _ => K) := by
  refine ⟨1, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop K] with t ht
  refine ⟨hK, ?_⟩
  rw [Real.rpow_one]
  exact ht.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

private theorem TemperatureBound.exp (A : ℝ) (hA : 0 < A) :
    TemperatureBound (fun t => Real.exp (t ^ A)) :=
  ⟨A, hA, Eventually.of_forall fun _ => ⟨Real.exp_nonneg _, le_rfl⟩⟩

private theorem TemperatureBound.mono {f g : ℝ → ℝ}
    (hf : TemperatureBound f) (hg : ∀ᶠ t in atTop, 0 ≤ g t ∧ g t ≤ f t) :
    TemperatureBound g := by
  obtain ⟨C, hC, hf⟩ := hf
  exact ⟨C, hC, (hg.and hf).mono fun _ h => ⟨h.1.1, h.1.2.trans h.2.2⟩⟩

private theorem TemperatureBound.mul {f g : ℝ → ℝ}
    (hf : TemperatureBound f) (hg : TemperatureBound g) :
    TemperatureBound (fun t => f t * g t) := by
  obtain ⟨A, hA, hf⟩ := hf
  obtain ⟨B, hB, hg⟩ := hg
  let C := max A B
  refine ⟨C + 1, by dsimp [C]; linarith [le_max_left A B], ?_⟩
  filter_upwards [hf, hg, eventually_ge_atTop (2 : ℝ)] with t ha hb ht
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hle (D : ℝ) (hD : D ≤ C) : Real.exp (t ^ D) ≤ Real.exp (t ^ C) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht1 hD)
  refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
  calc
    _ ≤ Real.exp (t ^ C) * Real.exp (t ^ C) :=
      mul_le_mul (ha.2.trans (hle A (le_max_left _ _))) (hb.2.trans (hle B (le_max_right _ _)))
        hb.1 (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, Real.exp_le_exp, Real.rpow_add_one ht0.ne']
      nlinarith [mul_nonneg (show 0 ≤ t ^ C from Real.rpow_nonneg ht0.le _) (sub_nonneg.mpr ht)]

private theorem TemperatureBound.maximum {f g : ℝ → ℝ}
    (hf : TemperatureBound f) (hg : TemperatureBound g) :
    TemperatureBound (fun t => max (f t) (g t)) := by
  obtain ⟨A, hA, hf⟩ := hf
  obtain ⟨B, hB, hg⟩ := hg
  refine ⟨max A B, hA.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hf, hg, eventually_ge_atTop (1 : ℝ)] with t ha hb ht
  exact ⟨ha.1.trans (le_max_left _ _), max_le
    (ha.2.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht (le_max_left _ _))))
    (hb.2.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht (le_max_right _ _))))⟩

private theorem TemperatureBound.add {f g : ℝ → ℝ}
    (hf : TemperatureBound f) (hg : TemperatureBound g) :
    TemperatureBound (fun t => f t + g t) := by
  apply ((TemperatureBound.const 2 (by norm_num)).mul (hf.maximum hg)).mono
  obtain ⟨A, _, hf⟩ := hf
  obtain ⟨B, _, hg⟩ := hg
  filter_upwards [hf, hg] with t ha hb
  exact ⟨add_nonneg ha.1 hb.1, by linarith [le_max_left (f t) (g t), le_max_right (f t) (g t)]⟩

private theorem TemperatureBound.pow {f : ℝ → ℝ} (hf : TemperatureBound f) (n : ℕ) :
    TemperatureBound (fun t => f t ^ n) := by
  induction n with
  | zero => simpa using TemperatureBound.const 1 zero_le_one
  | succ n ih => simpa only [pow_succ] using ih.mul hf

private theorem TemperatureBound.ceil {f : ℝ → ℝ} (hf : TemperatureBound f) :
    TemperatureBound (fun t => (⌈f t⌉₊ : ℝ)) := by
  apply (hf.add (TemperatureBound.const 1 zero_le_one)).mono
  obtain ⟨A, hA, hh⟩ := hf
  filter_upwards [hh] with t ht
  exact ⟨Nat.cast_nonneg _, (Nat.ceil_lt_add_one ht.1).le⟩

private theorem TemperatureBound.powPolynomial {f : ℝ → ℝ} {n : ℝ → ℕ}
    (hf : TemperatureBound f) (hn : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, (n t : ℝ) ≤ t ^ B) :
    TemperatureBound (fun t => f t ^ n t) := by
  obtain ⟨A, hA, hf⟩ := hf
  obtain ⟨B, hB, hn⟩ := hn
  refine ⟨A + B, by linarith, ?_⟩
  filter_upwards [hf, hn, eventually_gt_atTop (0 : ℝ)] with t hf hn ht
  exact ⟨pow_nonneg hf.1 _, exponentialPower ht hf.1 hf.2 hn⟩

private theorem PolynomialBound.fixedMul {n : ℝ → ℕ}
    (hn : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, (n t : ℝ) ≤ t ^ B) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, ((k * n t : ℕ) : ℝ) ≤ t ^ B := by
  obtain ⟨B, hB, hn⟩ := hn
  refine ⟨B + 1, by linarith, ?_⟩
  filter_upwards [hn, eventually_ge_atTop (k : ℝ), eventually_gt_atTop (0 : ℝ)] with t hn ht ht0
  rw [Real.rpow_add_one ht0.ne', Nat.cast_mul, mul_comm (k : ℝ)]
  exact mul_le_mul hn ht (Nat.cast_nonneg _) (Real.rpow_nonneg ht0.le _)

private theorem PolynomialBound.mul {m n : ℝ → ℕ}
    (hm : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, (m t : ℝ) ≤ t ^ B)
    (hn : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, (n t : ℝ) ≤ t ^ B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, ((m t * n t : ℕ) : ℝ) ≤ t ^ B := by
  obtain ⟨A, hA, hm⟩ := hm
  obtain ⟨B, hB, hn⟩ := hn
  refine ⟨A + B, by positivity, ?_⟩
  filter_upwards [hm, hn, eventually_gt_atTop (0 : ℝ)] with t hm hn ht
  rw [Nat.cast_mul, Real.rpow_add ht]
  exact mul_le_mul hm hn (Nat.cast_nonneg _) (Real.rpow_nonneg ht.le _)

private theorem PolynomialBound.ceilRpow {A : ℝ} (hA : 0 ≤ A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, (⌈t ^ A⌉₊ : ℝ) ≤ t ^ B := by
  refine ⟨A + 1, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hpow := Real.one_le_rpow ht1 hA
  calc
    _ ≤ t ^ A + 1 := (Nat.ceil_lt_add_one (Real.rpow_nonneg ht0.le _)).le
    _ ≤ t ^ A * t := by nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr ht)]
    _ = _ := (Real.rpow_add_one ht0.ne' _).symm

private theorem TemperatureBound.ofPolynomial {n : ℝ → ℕ}
    (hn : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, (n t : ℝ) ≤ t ^ B) :
    TemperatureBound (fun t => (n t : ℝ)) := by
  obtain ⟨B, hB, hn⟩ := hn
  apply (TemperatureBound.exp (B + 1) (by linarith)).mono
  filter_upwards [hn, eventually_ge_atTop (1 : ℝ)] with t hn ht
  exact ⟨Nat.cast_nonneg _, hn.trans ((Real.rpow_le_rpow_of_exponent_le ht (by linarith)).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))⟩


private theorem TemperatureBound.natMul {f g : ℝ → ℕ}
    (hf : TemperatureBound (fun t => (f t : ℝ)))
    (hg : TemperatureBound (fun t => (g t : ℝ))) :
    TemperatureBound (fun t => ((f t * g t : ℕ) : ℝ)) := by
  simpa only [Nat.cast_mul] using hf.mul hg

private theorem TemperatureBound.natAdd {f g : ℝ → ℕ}
    (hf : TemperatureBound (fun t => (f t : ℝ)))
    (hg : TemperatureBound (fun t => (g t : ℝ))) :
    TemperatureBound (fun t => ((f t + g t : ℕ) : ℝ)) := by
  simpa only [Nat.cast_add] using hf.add hg

private theorem TemperatureBound.natPow {f n : ℝ → ℕ}
    (hf : TemperatureBound (fun t => (f t : ℝ)))
    (hn : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, (n t : ℝ) ≤ t ^ B) :
    TemperatureBound (fun t => ((f t ^ n t : ℕ) : ℝ)) := by
  simpa only [Nat.cast_pow] using hf.powPolynomial hn

private theorem PolynomialBound.add {m n : ℝ → ℕ}
    (hm : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, (m t : ℝ) ≤ t ^ B)
    (hn : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, (n t : ℝ) ≤ t ^ B) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, ((m t + n t : ℕ) : ℝ) ≤ t ^ B := by
  obtain ⟨A, hA, hm⟩ := hm
  obtain ⟨B, hB, hn⟩ := hn
  let E := max A B
  refine ⟨E + 1, by dsimp [E]; linarith [le_max_left A B], ?_⟩
  filter_upwards [hm, hn, eventually_ge_atTop (2 : ℝ)] with t hm hn ht
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have ha := Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left A B)
  have hb := Real.rpow_le_rpow_of_exponent_le ht1 (le_max_right A B)
  rw [Nat.cast_add, Real.rpow_add_one ht0.ne']
  nlinarith [hm.trans ha, hn.trans hb, mul_nonneg (Real.rpow_nonneg ht0.le E) (sub_nonneg.mpr ht)]

private theorem PolynomialBound.const (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, (n : ℝ) ≤ t ^ B :=
  ⟨1, zero_le_one, by simpa only [Real.rpow_one] using eventually_ge_atTop (n : ℝ)⟩

private theorem PolynomialBound.pow {n : ℝ → ℕ}
    (hn : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, (n t : ℝ) ≤ t ^ B) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, ((n t ^ k : ℕ) : ℝ) ≤ t ^ B := by
  induction k with
  | zero => simpa only [pow_zero] using PolynomialBound.const 1
  | succ k ih => simpa only [pow_succ] using PolynomialBound.mul ih hn

private theorem stageMatrixHeight_mono {d D Q : ℕ} (hd : d ≤ D) (hQ : 1 ≤ Q) :
    stageMatrixHeight d Q ≤ stageMatrixHeight D Q := by
  have hn : d + d ≤ D + D := Nat.add_le_add hd hd
  have hm := Nat.mul_le_mul hn hn
  have h0 : 0 < Q := by omega
  have hp := Nat.pow_le_pow_right h0 (Nat.add_le_add_right hm 1)
  have hd' : RationalOpsSpec.detBound (d + d) Q ≤ RationalOpsSpec.detBound (D + D) Q :=
    Nat.mul_le_mul (Nat.factorial_le hn)
      ((Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by positivity) hn))
  have hi : RationalOpsSpec.inverseBound (d + d) Q ≤ RationalOpsSpec.inverseBound (D + D) Q :=
    Nat.mul_le_mul (Nat.pow_le_pow_right h0 hm) hd'
  have hpos : 0 < Q * RationalOpsSpec.inverseBound (D + D) Q := by
    unfold RationalOpsSpec.inverseBound RationalOpsSpec.detBound
    positivity
  unfold stageMatrixHeight RationalOpsSpec.sumBound
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (max_le_max_left 1 hn)
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_left Q hi) _).trans (Nat.pow_le_pow_right hpos hn)))

private theorem stageMatrixHeight_pos (d Q : ℕ) (hQ : 1 ≤ Q) :
    1 ≤ stageMatrixHeight d Q := by
  have h0 : 0 < Q := by omega
  unfold stageMatrixHeight RationalOpsSpec.sumBound RationalOpsSpec.inverseBound RationalOpsSpec.detBound
  exact Nat.succ_le_of_lt (by positivity)

private theorem TemperatureBound.matrixHeight {n q : ℝ → ℕ}
    (hn : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, (n t : ℝ) ≤ t ^ B)
    (hq : TemperatureBound (fun t => (q t : ℝ))) :
    TemperatureBound (fun t => (stageMatrixHeight (n t) (q t) : ℝ)) := by
  let p (t : ℝ) := n t + n t
  have hp := PolynomialBound.add hn hn
  have hpp := PolynomialBound.mul hp hp
  have hf : TemperatureBound (fun t => ((p t).factorial : ℝ)) :=
    ((TemperatureBound.ofPolynomial hp).natPow hp).mono (Eventually.of_forall fun t =>
      ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.factorial_le_pow (p t)⟩)
  have hi : TemperatureBound (fun t => (RationalOpsSpec.inverseBound (p t) (q t) : ℝ)) :=
    (hq.natPow hpp).natMul
      (hf.natMul ((hq.natPow (PolynomialBound.add hpp (PolynomialBound.const 1))).natPow hp))
  have hm : TemperatureBound (fun t => (max 1 (p t) : ℕ)) := by
    simpa only [Nat.cast_max, Nat.cast_one] using
      (TemperatureBound.const 1 zero_le_one).maximum (TemperatureBound.ofPolynomial hp)
  exact (TemperatureBound.const 2 (by norm_num)).natMul (hm.natMul ((hq.natMul hi).natPow hp))

private theorem TemperatureBound.chart {n q : ℝ → ℕ} (J : ℕ)
    (hn : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, (n t : ℝ) ≤ t ^ B)
    (hq : TemperatureBound (fun t => (q t : ℝ))) :
    TemperatureBound (fun t => (RationalOpsSpec.iteratedBudget (n t) (q t) J : ℝ)) := by
  have hp := PolynomialBound.add hn (PolynomialBound.const 2)
  exact ((TemperatureBound.ofPolynomial hp).natMul hq).natPow (PolynomialBound.pow hp _)

private theorem iteratedBudget_mono_dim {a b Q : ℕ} (hab : a ≤ b) (hQ : 1 ≤ Q) (J : ℕ) :
    RationalOpsSpec.iteratedBudget a Q J ≤ RationalOpsSpec.iteratedBudget b Q J := by
  have h : a + 2 ≤ b + 2 := Nat.add_le_add_right hab 2
  have hp : 0 < (b + 2) * Q := by
    have : 0 < Q := by omega
    positivity
  unfold RationalOpsSpec.iteratedBudget
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right Q h) _).trans
    (Nat.pow_le_pow_right hp (Nat.pow_le_pow_left h _))

section Prepare

variable {k m Q : ℕ} {M : Model.{u,v} k} {L : LieFiltration M.group k}
    {S : Finset ℕ} {r : ℕ → ℕ} {g : ℝ → M.group.G}

private structure Prepared (M : Model.{u,v} k) (L : LieFiltration M.group k) (m Q : ℕ)
    (g : ℝ → M.group.G) where
  matrices : StageMatrices M.basis.basis M.middle L m Q
  coefficients : Fin (k + 1) → M.group.Algebra
  mem_stage : ∀ i : Fin (k + 1), coefficients i ∈ stageSpace M.middle L m i
  value_eq : g = polynomialMap M.group coefficients

private noncomputable def Prepared.data (W : Prepared M L m Q g) (S : Finset ℕ) (r : ℕ → ℕ) :
    ProjectedGridData :=
  coefficientGridData M.basis W.matrices
    (fun i => realMatrix (W.matrices.project i) (M.basis.basis.equivFun (W.coefficients i))) S r

private theorem prepareGrid {q : ℕ}
    (hL : ∀ i, (L.layer i : Set M.group.Algebra) = M.manifold.lieLayer i)
    (hq : 1 ≤ q) (hQ : 1 ≤ Q) (hMQ : stageMatrixHeight M.dim q ≤ Q)
    (hB : M.middle.HeightAtMost M.basis.basis q)
    {A C t P V : ℝ} {e b ρ : ℕ → ℝ → M.group.G}
    (hP : 0 < P) (hPV : P ≤ V) (hd : (M.dim : ℝ) ≤ t ^ C)
    (hQt : (Q : ℝ) ≤ Real.exp (t ^ C))
    (hden : (Q : ℝ) ^ ((k + 1) * (M.dim * M.dim)) * A ≤ Real.exp (t ^ C))
    (hsm : (M.dim : ℝ) * Q * A ≤ Real.exp (t ^ C))
    (hS : P / Real.exp (t ^ C) ≤ (S.card : ℝ))
    (hlabels : ∀ p ∈ S, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P ∧ r p ≤ p)
    (hrel : stageRelationValue M L m (V / P) A S r g e b ρ) :
    ∃ W : Prepared M L m Q g, (W.data S r).Valid k P V t C := by
  classical
  obtain ⟨T⟩ := MiddleGluing.stageMatricesExist M.basis M.middle L hL q hq hB m
  let T' : StageMatrices M.basis.basis M.middle L m Q :=
    { T with
      project_bound := fun i a b => (T.project_bound i a b).trans hMQ
      lift_bound := fun i a b => (T.lift_bound i a b).trans hMQ }
  obtain ⟨F, _, _, hF⟩ := MiddleGluing.stageSystem M.basis M.middle L hL
  obtain ⟨φ, hφ, hker, hgrid, hsm', hden'⟩ := hF m Q T'
  obtain ⟨⟨X, hX, hg⟩, hparts⟩ := hrel
  let G := F.ofArray m X hX
  let E (p : ℕ) : F.group m :=
    if hp : p ∈ S then ⟨e p, (F.mem_iff m _).2 (hparts p hp).1⟩ else 1
  let R (p : ℕ) : F.group m :=
    if hp : p ∈ S then ⟨ρ p, (F.mem_iff m _).2 (hparts p hp).2.1⟩ else 1
  have hrel' (p : ℕ) (hp : p ∈ S) :
      P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P ∧ r p ≤ p ∧
      M.basis.smoothOn (E p).val (gridInterval (V / P)) A ∧ M.middle.Contains (b p) ∧
      M.basis.denominatorAtMost (R p).val A ∧
        restrictGrid p (r p) G.val = (E p).val * b p * (R p).val := by
    obtain ⟨hp1, hp2, hr⟩ := hlabels p hp
    obtain ⟨_, _, hb, he, hρ, heq⟩ := hparts p hp
    simpa only [E, R, dite_eq_left hp, G, F.ofArray_value, ← hg] using
      (show P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P ∧ r p ≤ p ∧
        M.basis.smoothOn (e p) (gridInterval (V / P)) A ∧ M.middle.Contains (b p) ∧
        M.basis.denominatorAtMost (ρ p) A ∧
          restrictGrid p (r p) g = e p * b p * ρ p from ⟨hp1, hp2, hr, he, hb, hρ, heq⟩)
  refine ⟨⟨T', X, hX, hg⟩, ?_⟩
  have h := stageGridData_valid M.basis F T' φ hφ hker hgrid hsm' (hden' hQ)
    hQ G S r E R b hP hPV hd hQt hden hsm hS hrel'
  have hc : projectedCoordinates F M.basis.basis T' G =
      fun i => realMatrix (T'.project i) (M.basis.basis.equivFun (X i)) := by
    unfold projectedCoordinates
    rw [show F.coefficients m G = X from F.ofArray_coefficients m X hX]
  rw [hc] at h
  exact h

end Prepare

private theorem smooth_mono {k : ℕ} {M : Model.{u,v} k} {g : ℝ → M.group.G}
    {H A B : ℝ} (h : M.basis.smoothOn g (gridInterval H) A) (hAB : A ≤ B) :
    M.basis.smoothOn g (gridInterval H) B := by
  obtain ⟨ha, hH, X, hX, hx⟩ := h
  exact ⟨ha, hH, X, fun i => (hX i).trans hAB, hx⟩

private theorem denominator_mono {k : ℕ} {M : Model.{u,v} k} {g : ℝ → M.group.G}
    {A B : ℝ} (h : M.basis.denominatorAtMost g A) (hAB : A ≤ B) :
    M.basis.denominatorAtMost g B := by
  obtain ⟨ha, q, hq, hqA, X, hX, hx⟩ := h
  exact ⟨ha, q, hq, hqA.trans hAB, X, hX, hx⟩

private theorem height_mono {k : ℕ} {M : Model.{u,v} k} {a b : ℝ}
    (h : M.basis.structureConstantsHeightAtMost a) (hab : a ≤ b) :
    M.basis.structureConstantsHeightAtMost b := by
  intro i j l
  obtain ⟨q, he, hq⟩ := h i j l
  exact ⟨q, he, hq.trans hab⟩

section Corrections

variable {k m Q : ℕ} {M : Model.{u,v} k} {L : LieFiltration M.group k}

open private lowerCentral_trivial from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word in
private theorem applyCorrections
    (descend : descendOneStageStatement.{u,v})
    (restrictDen : denominatorRestrictStatement.{u,v})
    (invert : inverseBoundsStatement.{u,v})
    {K C₀ Cₛ : ℝ} {D J₀ q₁ q₂ : ℕ}
    (product : M.group.lowerCentral (k + 1) = ⊥ →
      ∀ (q : ℕ), 1 ≤ q → M.basis.structureConstantsHeightAtMost q →
      ∀ (g h : ℝ → M.group.G),
        (∀ H A : ℝ, 0 < H → 0 ≤ A → K * A ≤ q →
          M.basis.smoothOn g (gridInterval H) A → M.basis.smoothOn h (gridInterval H) A →
          M.basis.smoothOn (g * h) (gridInterval H) (C₀ * RationalOpsSpec.iteratedBudget M.dim q J₀)) ∧
        (∀ A B : ℝ, M.basis.denominatorAtMost g A → M.basis.denominatorAtMost h B →
          M.basis.denominatorAtMost (g * h)
            ((RationalOpsSpec.iteratedBudget M.dim q J₀ : ℝ) * (A * B) ^ D * k.factorial)))
    (restrictSmooth : ∀ (g : ℝ → M.group.G) {P V A : ℝ}, 0 < P → P ≤ V → 0 ≤ A →
      ∀ {p r : ℕ}, (p : ℝ) ≤ 2 * P → r ≤ p →
      M.basis.smoothOn g (gridInterval V) A →
      M.basis.smoothOn (restrictGrid p r g) (gridInterval (V / P)) (Cₛ * A))
    {g : ℝ → M.group.G} {e b ρ : ℕ → ℝ → M.group.G}
    {S : Finset ℕ} {r : ℕ → ℕ} {V P A B₀ A₁ A₂ W : ℝ} {J : ℕ}
    (F : Prepared M L m Q g)
    (hL : ∀ i, (L.layer i : Set M.group.Algebra) = M.manifold.lieLayer i)
    (hP : 0 < P) (hPV : P ≤ V) (hH : 1 ≤ V / P)
    (hQ : 1 ≤ Q) (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂)
    (hchart₁ : M.basis.structureConstantsHeightAtMost q₁)
    (hchart₂ : M.basis.structureConstantsHeightAtMost q₂)
    (hA : 0 ≤ A) (hB₀ : 1 ≤ B₀)
    (hW : 0 < W) (hgap : W * W < V / P)
    (hWₛ : (M.dim : ℝ) * Q * A₁ ≤ W)
    (hWᵣ : (Q : ℝ) ^ ((k + 1) * (M.dim * M.dim)) * A₁ ≤ W)
    (hJ : 1 ≤ J) (hWJ : W ≤ J)
    (hcard : 2 * (((2 * J ^ 2 + 1) * J ^ 2) ^ M.dim) ≤ S.card)
    (hlabels : ∀ p ∈ S, (p : ℝ) ≤ 2 * P ∧ r p ≤ p)
    (hrel : stageRelationValue M L m (V / P) A S r g e b ρ)
    (happ : ∀ (i : Fin (k + 1)) a, Approximable i.val B₀ V ((F.data S r).coefficient i.val a))
    (hs₁ : K * max (Cₛ * ((M.dim : ℝ) * Q * B₀)) A ≤ q₁)
    (hs₂ : K * max W A₁ ≤ q₂)
    (hs₁' : C₀ * RationalOpsSpec.iteratedBudget M.dim q₁ J₀ ≤ A₁)
    (hs₂' : C₀ * RationalOpsSpec.iteratedBudget M.dim q₂ J₀ ≤ A₂)
    (hr₁' : (RationalOpsSpec.iteratedBudget M.dim q₁ J₀ : ℝ) *
        (A * (((Q : ℝ) ^ ((k + 1) * (M.dim * M.dim)) * B₀ ^ ((k + 1) * M.dim)) *
          k.factorial)) ^ D * k.factorial ≤ A₁)
    (hr₂' : (RationalOpsSpec.iteratedBudget M.dim q₂ J₀ : ℝ) *
        (A₁ * W) ^ D * k.factorial ≤ A₂) :
    ∃ U : Finset ℕ, U ⊆ S ∧
      (S.card : ℝ) / (2 * (((2 * J ^ 2 + 1) * J ^ 2) ^ M.dim : ℕ)) ≤ (U.card : ℝ) ∧
      ∃ (g₂ : ℝ → M.group.G) (e₂ ρ₂ : ℕ → ℝ → M.group.G),
        stageRelationValue M L (m + 1) (V / P) A₂ U r g₂ e₂ b ρ₂ := by
  classical
  have hV := hP.trans_le hPV
  have hH₀ := zero_lt_one.trans_le hH
  have hs : M.group.lowerCentral (k + 1) = ⊥ := lowerCentral_trivial L
  have happrox (i : Fin (k + 1)) (a : Fin M.dim) :
      Approximable i.val B₀ V (realMatrix (F.matrices.project i)
        (M.basis.basis.equivFun (F.coefficients i)) a) := by
    simpa only [Prepared.data, coefficientGridData, dite_eq_left i.isLt] using happ i a
  have hrel' := hrel.2
  rw [F.value_eq] at hrel'
  obtain ⟨U, hU, hUcard, g₂, hg₂, hparts⟩ :=
    descend M.basis M.middle L hL m F.matrices hQ F.coefficients F.mem_stage S r e ρ b
      hV hB₀ hW hH hgap hWₛ hWᵣ J hJ hWJ hcard happrox hrel' (by
        intro p hp f g hf hg
        have hf' := restrictSmooth f hP hPV (by positivity) (hlabels p hp).1 (hlabels p hp).2 hf
        have hfinv := (invert M.basis k hs (restrictGrid p (r p) f)).1 _ _ hf'
        apply smooth_mono (M := M) _ hs₁'
        exact (product hs q₁ hq₁ hchart₁ _ _).1 _ _ hH₀
          (hA.trans (le_max_right _ _)) hs₁
          (smooth_mono (M := M) hfinv (le_max_left _ _))
          (smooth_mono (M := M) hg (le_max_right _ _))) (by
        intro p hp f g hf hg
        have hf' := restrictDen M.basis p (r p) hf
        have hfinv := (invert M.basis k hs (restrictGrid p (r p) f)).2 _ hf'
        exact denominator_mono (M := M) ((product hs q₁ hq₁ hchart₁ _ _).2 _ _ hg hfinv) hr₁') (by
        intro f g hf hg
        have hfinv := (invert M.basis k hs f).1 _ _ hf
        apply smooth_mono (M := M) _ hs₂'
        exact (product hs q₂ hq₂ hchart₂ _ _).1 _ _ hH₀
          (hW.le.trans (le_max_left _ _)) hs₂
          (smooth_mono (M := M) hfinv (le_max_left _ _))
          (smooth_mono (M := M) hg (le_max_right _ _))) (by
        intro f g hf hg
        exact denominator_mono (M := M) ((product hs q₂ hq₂ hchart₂ _ _).2 _ _ hg hf) hr₂')
  choose e₂ ρ₂ hparts using hparts
  let E (p : ℕ) := if hp : p ∈ U then e₂ p hp else 1
  let R (p : ℕ) := if hp : p ∈ U then ρ₂ p hp else 1
  exact ⟨U, hU, hUcard, g₂, E, R, hg₂,
    fun p hp => by simpa only [E, R, dite_eq_left hp] using hparts p hp⟩

end Corrections



open private log_h_ge_rpow log_h_le_exp log_log_P_bounds from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Quant in
private theorem exponential_lt_scales {ι : Type} {l : Filter ι} {t h P : ι → ℝ}
    (hg : QuantSpec.GrowthRegime l t h P) {C : ℝ} :
    ∀ᶠ x in l, Real.exp (t x ^ C) < h x ∧ Real.exp (t x ^ C) < P x := by
  filter_upwards [hg.1.eventually_gt_atTop 1, hg.2.1, log_h_ge_rpow hg (C + 1),
    log_h_le_exp hg, log_log_P_bounds hg] with x ht hpos hlo hhi hp
  have ht0 := zero_lt_one.trans ht
  have he : t x ^ C < t x ^ (C + 1) := by
    rw [Real.rpow_add_one ht0.ne']
    exact lt_mul_of_one_lt_right (Real.rpow_pos_of_pos ht0 _) ht
  have hp' : Real.log (h x) ≤ Real.log (P x) := calc
    _ ≤ Real.exp (t x / 4) := hhi
    _ ≤ Real.exp (t x / 2) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ _ := (Real.exp_le_exp.mpr hp.1).trans_eq (Real.exp_log (Real.log_pos hpos.2))
  exact ⟨(Real.exp_lt_exp.mpr (he.trans_le hlo)).trans_eq
      (Real.exp_log (zero_lt_one.trans hpos.1)),
    (Real.exp_lt_exp.mpr (he.trans_le (hlo.trans hp'))).trans_eq
      (Real.exp_log (zero_lt_one.trans hpos.2))⟩

private theorem height_round {k : ℕ} {M : Model.{u,v} k} {q : ℝ}
    (h : M.middle.HeightAtMost M.basis.basis q) :
    M.middle.HeightAtMost M.basis.basis (⌈q⌉₊ : ℝ) := by
  intro i
  obtain ⟨X, hX, hq⟩ := h i
  refine ⟨X, hX, fun a b => ?_⟩
  obtain ⟨z, hz, hzb⟩ := hq a b
  exact ⟨z, hz, hzb.trans (Nat.le_ceil q)⟩

private theorem projectionInputBound (k : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ E : ℝ, 0 < E ∧ A ≤ E ∧
      ∀ᶠ t in atTop,
        let n := ⌈t ^ A⌉₊
        let a := Real.exp (t ^ A)
        let Q := stageMatrixHeight n ⌈a⌉₊
        (Q : ℝ) ≤ Real.exp (t ^ E) ∧
        (Q : ℝ) ^ ((k + 1) * (n * n)) * a ≤ Real.exp (t ^ E) ∧
        (n : ℝ) * Q * a ≤ Real.exp (t ^ E) := by
  let n (t : ℝ) := ⌈t ^ A⌉₊
  let a (t : ℝ) := Real.exp (t ^ A)
  let Q (t : ℝ) := stageMatrixHeight (n t) ⌈a t⌉₊
  have pn : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, (n t : ℝ) ≤ t ^ B :=
    PolynomialBound.ceilRpow hA.le
  have pa : TemperatureBound a := TemperatureBound.exp A hA
  have pQ : TemperatureBound fun t => (Q t : ℝ) := TemperatureBound.matrixHeight pn pa.ceil
  have pr := (pQ.powPolynomial (PolynomialBound.fixedMul (PolynomialBound.mul pn pn) (k + 1))).mul pa
  have ps := ((TemperatureBound.ofPolynomial pn).mul pQ).mul pa
  obtain ⟨E, hE, he⟩ := (pQ.maximum pr).maximum ps
  refine ⟨max A E, hA.trans_le (le_max_left _ _), le_max_left _ _, ?_⟩
  filter_upwards [he, eventually_ge_atTop (1 : ℝ)] with t ht ht1
  have hh := ht.2.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht1 (le_max_right A E)))
  exact ⟨(le_max_left _ _).trans ((le_max_left _ _).trans hh),
    (le_max_right _ _).trans ((le_max_left _ _).trans hh), (le_max_right _ _).trans hh⟩

set_option maxHeartbeats 1200000 in
theorem uniformStep_conditional
    (descend : descendOneStageStatement.{u,v})
    (product : logProductBoundsStatement.{u,v})
    (restrictSmooth : smoothRestrictStatement.{u,v})
    (restrictDen : denominatorRestrictStatement.{u,v})
    (invert : inverseBoundsStatement.{u,v}) : uniformStepStatement.{u,v} := by
  classical
  intro k j m hj c d A hc hcd hA
  obtain ⟨E, hE, hAE, hprojection⟩ := projectionInputBound k hA
  obtain ⟨B₀, hB₀, hrecover⟩ := MiddleGluingScalar.recoverAllProjectedDegrees k j hj c d E hc hcd hE
  obtain ⟨K, C₀, D, J₀, hK, hC₀, hproduct⟩ := product k k
  obtain ⟨Cₛ, hCₛ, hrestrict⟩ := restrictSmooth k
  let n (t : ℝ) := ⌈t ^ A⌉₊
  let a (t : ℝ) := Real.exp (t ^ A)
  let b₀ (t : ℝ) := Real.exp (t ^ B₀)
  let Q (t : ℝ) := stageMatrixHeight (n t) ⌈a t⌉₊
  let Ld (t : ℝ) := (k + 1) * (n t * n t)
  let Lc (t : ℝ) := (k + 1) * n t
  let U (t : ℝ) := (Q t : ℝ) ^ Ld t
  let Z (t : ℝ) := (n t : ℝ) * Q t
  let T₁ (t : ℝ) := Cₛ * (Z t * b₀ t)
  let D₁ (t : ℝ) := U t * b₀ t ^ Lc t * k.factorial
  let q₁ (t : ℝ) := ⌈max (a t) (K * max (T₁ t) (a t))⌉₊
  let R₁ (t : ℝ) := RationalOpsSpec.iteratedBudget (n t) (q₁ t) J₀
  let a₁ (t : ℝ) := max (C₀ * R₁ t) (R₁ t * (a t * D₁ t) ^ D * k.factorial)
  let W (t : ℝ) := max 1 (max (Z t * a₁ t) (U t * a₁ t))
  let J (t : ℝ) := ⌈W t⌉₊
  let F (t : ℝ) := 2 * (((2 * J t ^ 2 + 1) * J t ^ 2) ^ n t)
  let q₂ (t : ℝ) := ⌈max (a t) (K * max (W t) (a₁ t))⌉₊
  let R₂ (t : ℝ) := RationalOpsSpec.iteratedBudget (n t) (q₂ t) J₀
  let a₂ (t : ℝ) := max (C₀ * R₂ t) (R₂ t * (a₁ t * W t) ^ D * k.factorial)
  have pn : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop, (n t : ℝ) ≤ t ^ B :=
    PolynomialBound.ceilRpow hA.le
  have pa : TemperatureBound a := TemperatureBound.exp A hA
  have pb : TemperatureBound b₀ := TemperatureBound.exp B₀ hB₀
  have pQ : TemperatureBound fun t => (Q t : ℝ) := TemperatureBound.matrixHeight pn pa.ceil
  have pU : TemperatureBound U :=
    pQ.powPolynomial (PolynomialBound.fixedMul (PolynomialBound.mul pn pn) (k + 1))
  have pZ : TemperatureBound Z := (TemperatureBound.ofPolynomial pn).mul pQ
  have pK := TemperatureBound.const K hK.le
  have pC := TemperatureBound.const C₀ hC₀.le
  have pf := TemperatureBound.const (k.factorial : ℝ) (by positivity)
  have pT₁ : TemperatureBound T₁ := (TemperatureBound.const Cₛ hCₛ.le).mul (pZ.mul pb)
  have pD₁ : TemperatureBound D₁ := (pU.mul (pb.powPolynomial (PolynomialBound.fixedMul pn _))).mul pf
  have pq₁ : TemperatureBound fun t => (q₁ t : ℝ) := (pa.maximum (pK.mul (pT₁.maximum pa))).ceil
  have pR₁ : TemperatureBound fun t => (R₁ t : ℝ) := TemperatureBound.chart J₀ pn pq₁
  have pa₁ : TemperatureBound a₁ := (pC.mul pR₁).maximum ((pR₁.mul ((pa.mul pD₁).pow D)).mul pf)
  have pW : TemperatureBound W := (TemperatureBound.const 1 zero_le_one).maximum
    ((pZ.mul pa₁).maximum (pU.mul pa₁))
  have pJ : TemperatureBound fun t => (J t : ℝ) := pW.ceil
  have pJ₂ : TemperatureBound fun t => ((J t ^ 2 : ℕ) : ℝ) := pJ.natPow (PolynomialBound.const 2)
  have p2 : TemperatureBound (fun _ => ((2 : ℕ) : ℝ)) := TemperatureBound.const _ (by positivity)
  have p1 : TemperatureBound (fun _ => ((1 : ℕ) : ℝ)) := TemperatureBound.const _ (by positivity)
  have pF : TemperatureBound fun t => (F t : ℝ) :=
    p2.natMul ((((p2.natMul pJ₂).natAdd p1).natMul pJ₂).natPow pn)
  have pq₂ : TemperatureBound fun t => (q₂ t : ℝ) :=
    (pa.maximum (pK.mul (pW.maximum pa₁))).ceil
  have pR₂ : TemperatureBound fun t => (R₂ t : ℝ) := TemperatureBound.chart J₀ pn pq₂
  have pa₂ : TemperatureBound a₂ := (pC.mul pR₂).maximum ((pR₂.mul ((pa₁.mul pW).pow D)).mul pf)
  have pGap : TemperatureBound fun t => c⁻¹ * (W t * W t) :=
    (TemperatureBound.const c⁻¹ (inv_nonneg.mpr hc.le)).mul (pW.mul pW)
  obtain ⟨C, hC, hbudget⟩ := (pa₂.maximum (pa.mul pF)).maximum pGap
  refine ⟨C, hC, ?_⟩
  intro ι l t h P V M L S r g e b ρ hg hV hin
  let good (x : ι) := ∃ G : Prepared (M x) (L x) m (Q (t x)) (g x),
    (G.data (S x) (r x)).Valid k (P x) (V x) (t x) E
  let G (x : ι) (hx : good x) : Prepared (M x) (L x) m (Q (t x)) (g x) :=
    Classical.choose hx
  let grids (x : ι) : ProjectedGridData :=
    if hx : good x then (G x hx).data (S x) (r x) else ⟨0, ∅, fun _ => 0, 0, 0, 1⟩
  have hlarge := exponential_lt_scales hg (C := C)
  have hlength : ∀ᶠ x in l, 0 < P x ∧ 1 ≤ V x / P x ∧
      W (t x) * W (t x) < V x / P x := by
    filter_upwards [hV, hg.2.1, hlarge, hg.1.eventually hbudget] with x hV hpos hgrow hb
    have hP := zero_lt_one.trans hpos.2
    have hh := hpos.1.le
    have hgap : W (t x) * W (t x) < c * h x := by
      have hb' := (le_max_right _ _).trans hb.2
      have hc' := mul_lt_mul_of_pos_left (hb'.trans_lt hgrow.1) hc
      rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at hc'
    have hlen : c * h x ≤ V x / P x := (le_div_iff₀ hP).2 (calc
      c * h x * P x = c * (h x * P x ^ (1 : ℕ)) := by rw [pow_one, mul_assoc]
      _ ≤ c * (h x * P x ^ j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hpos.2.le hj)
          (zero_le_one.trans hh)) hc.le
      _ ≤ V x := hV.1)
    have hw : 1 ≤ W (t x) := le_max_left _ _
    exact ⟨hP, (by nlinarith : 1 ≤ W (t x) * W (t x)).trans (hgap.le.trans hlen),
      hgap.trans_le hlen⟩
  have hgood : ∀ᶠ x in l, good x := by
    filter_upwards [hin, hlength, hg.1.eventually_ge_atTop 1, hg.1.eventually hprojection]
      with x hh hlen ht hp
    obtain ⟨hL, hdim, _, hheight, hS, hlab, hrel⟩ := hh
    obtain ⟨hp0, hH, _⟩ := hlen
    have hpv : P x ≤ V x := by simpa only [one_mul] using (le_div_iff₀ hp0).1 hH
    have hn : (M x).dim ≤ n (t x) := by
      exact_mod_cast hdim.trans (Nat.le_ceil (t x ^ A))
    have ha : 1 ≤ a (t x) := Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans ht) _)
    have hq : 1 ≤ ⌈a (t x)⌉₊ := by exact_mod_cast ha.trans (Nat.le_ceil (a (t x)))
    have hdE := Real.rpow_le_rpow_of_exponent_le ht hAE
    have hqE := Real.exp_le_exp.mpr hdE
    have hpow : ((Q (t x) : ℕ) : ℝ) ^ ((k + 1) * ((M x).dim * (M x).dim)) ≤ U (t x) :=
      pow_le_pow_right₀ (by exact_mod_cast stageMatrixHeight_pos (n (t x)) _ hq)
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hn))
    exact prepareGrid hL hq (stageMatrixHeight_pos _ _ hq) (stageMatrixHeight_mono hn hq)
      (height_round hheight) hp0 hpv (hdim.trans hdE) hp.1
      ((mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)).trans hp.2.1)
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast hn) (Nat.cast_nonneg _)) (Real.exp_nonneg _)).trans hp.2.2)
      ((div_le_div_of_nonneg_left hp0.le (Real.exp_pos _) hqE).trans hS)
      (fun p hp => ⟨(hlab p hp).2.1, (hlab p hp).2.2.1, (hlab p hp).2.2.2.2⟩) hrel
  have hv : ∀ᶠ x in l, (grids x).Valid k (P x) (V x) (t x) E :=
    hgood.mono fun x hx => by simpa only [grids, dite_eq_left hx, G] using Classical.choose_spec hx
  have hrec := hrecover l t h P V grids hg hV hv
  filter_upwards [hgood, hrec, hin, hlength, hg.1.eventually_ge_atTop 1,
    hg.1.eventually hbudget, hlarge] with x hx hrec hinput hlen ht hb hgrow
  obtain ⟨hL, hdim, hstructure, _, hS, hlab, hrel⟩ := hinput
  obtain ⟨hp, hH, hgap⟩ := hlen
  have hpv : P x ≤ V x := by simpa only [one_mul] using (le_div_iff₀ hp).1 hH
  let τ := t x
  have ha : 1 ≤ a τ := Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans ht) _)
  have hb₀ : 1 ≤ b₀ τ := Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans ht) _)
  have hn : (M x).dim ≤ n τ := by exact_mod_cast hdim.trans (Nat.le_ceil (t x ^ A))
  have hq : 1 ≤ ⌈a τ⌉₊ := by exact_mod_cast ha.trans (Nat.le_ceil (a τ))
  have hQ := stageMatrixHeight_pos (n τ) _ hq
  have hQ' : (1 : ℝ) ≤ Q τ := by exact_mod_cast hQ
  have hZ : ((M x).dim : ℝ) * Q τ ≤ Z τ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Nat.cast_nonneg _)
  have hU : (Q τ : ℝ) ^ ((k + 1) * ((M x).dim * (M x).dim)) ≤ U τ :=
    pow_le_pow_right₀ hQ' (Nat.mul_le_mul_left _ (Nat.mul_le_mul hn hn))
  have hT₁ : Cₛ * (((M x).dim : ℝ) * Q τ * b₀ τ) ≤ T₁ τ :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hZ (zero_le_one.trans hb₀)) hCₛ.le
  have hD₁ : (Q τ : ℝ) ^ ((k + 1) * ((M x).dim * (M x).dim)) *
      b₀ τ ^ ((k + 1) * (M x).dim) * k.factorial ≤ D₁ τ := by
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul hU (pow_le_pow_right₀ hb₀ (Nat.mul_le_mul_left _ hn))
      (by positivity) (by dsimp [U]; positivity)
  have hqa₁ : a τ ≤ q₁ τ := (le_max_left _ _).trans (Nat.le_ceil _)
  have hqa₂ : a τ ≤ q₂ τ := (le_max_left _ _).trans (Nat.le_ceil _)
  have hq₁ : 1 ≤ q₁ τ := by exact_mod_cast ha.trans hqa₁
  have hq₂ : 1 ≤ q₂ τ := by exact_mod_cast ha.trans hqa₂
  have hR₁ : (RationalOpsSpec.iteratedBudget (M x).dim (q₁ τ) J₀ : ℝ) ≤ R₁ τ := by
    exact_mod_cast iteratedBudget_mono_dim hn hq₁ J₀
  have hR₂ : (RationalOpsSpec.iteratedBudget (M x).dim (q₂ τ) J₀ : ℝ) ≤ R₂ τ := by
    exact_mod_cast iteratedBudget_mono_dim hn hq₂ J₀
  have ha₁ : 0 ≤ a₁ τ := (by dsimp [R₁]; positivity : 0 ≤ C₀ * R₁ τ).trans (le_max_left _ _)
  have hW : 1 ≤ W τ := le_max_left _ _
  have hWJ : W τ ≤ J τ := Nat.le_ceil _
  have hJ : 1 ≤ J τ := by exact_mod_cast hW.trans hWJ
  let F₀ := 2 * (((2 * J τ ^ 2 + 1) * J τ ^ 2) ^ (M x).dim)
  have hF₀ : F₀ ≤ F τ := by
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right _ hn
    have hjp : 0 < J τ := Nat.zero_lt_of_lt hJ
    positivity
  have hF₀pos : (0 : ℝ) < F₀ := by
    have hjp : 0 < J τ := Nat.zero_lt_of_lt hJ
    dsimp [F₀]
    positivity
  have hFbound : a τ * (F₀ : ℝ) ≤ Real.exp (τ ^ C) :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hF₀) (zero_le_one.trans ha)).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans hb.2))
  have hcard : F₀ ≤ (S x).card := by
    exact_mod_cast ((le_div_iff₀ (zero_lt_one.trans_le ha)).2
      ((mul_comm _ _).le.trans (hFbound.trans hgrow.2.le))).trans hS
  have happ (i : Fin (k + 1)) (z : Fin (M x).dim) :
      Approximable i.val (b₀ τ) (V x) (((G x hx).data (S x) (r x)).coefficient i.val z) := by
    have hgrid : grids x = (G x hx).data (S x) (r x) := dite_eq_left hx
    rw [hgrid] at hrec
    exact hrec i.val (Nat.le_of_lt_succ i.isLt) (by omega) z
  have hchart₁ := height_mono (M := M x) hstructure hqa₁
  have hchart₂ := height_mono (M := M x) hstructure hqa₂
  obtain ⟨U', hsub, hret, g₂, e₂, ρ₂, hresult⟩ :=
    applyCorrections descend restrictDen invert (q₁ := q₁ τ) (q₂ := q₂ τ)
      (A₁ := a₁ τ) (A₂ := a₂ τ) (W := W τ)
      (fun hs q hq hh => hproduct _ _ _ q _ hs hq hh)
      (fun f {P V A} hP hPV hA {p r} hp hr => hrestrict _ _ _ _ f hP hPV hA hp hr)
      (G x hx) hL hp hpv hH hQ hq₁ hq₂ hchart₁ hchart₂ (zero_le_one.trans ha) hb₀
      (zero_lt_one.trans_le hW) hgap
      ((mul_le_mul_of_nonneg_right hZ ha₁).trans ((le_max_left _ _).trans (le_max_right _ _)))
      ((mul_le_mul_of_nonneg_right hU ha₁).trans ((le_max_right _ _).trans (le_max_right _ _)))
      hJ hWJ hcard (fun p hp => ⟨(hlab p hp).2.2.1, (hlab p hp).2.2.2.2⟩) hrel happ
      ((mul_le_mul_of_nonneg_left (max_le_max_right _ hT₁) hK.le).trans
        ((le_max_right _ _).trans (Nat.le_ceil _)))
      ((le_max_right _ _).trans (Nat.le_ceil _))
      ((mul_le_mul_of_nonneg_left hR₁ hC₀.le).trans (le_max_left _ _))
      ((mul_le_mul_of_nonneg_left hR₂ hC₀.le).trans (le_max_left _ _))
      (by
        apply le_trans _ (le_max_right _ _)
        gcongr)
      (by
        apply le_trans _ (le_max_right _ _)
        gcongr)
  have hre : (S x).card / (F₀ : ℝ) ≤ (U'.card : ℝ) := by
    simpa only [F₀, Nat.cast_mul, Nat.cast_ofNat] using hret
  have hA₂ : a₂ τ ≤ Real.exp (τ ^ C) :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hb.2)
  refine ⟨U', g₂, e₂, ρ₂, hsub, ?_, hresult.1, ?_⟩
  · calc
      _ ≤ P x / (a τ * (F₀ : ℝ)) :=
        div_le_div_of_nonneg_left hp.le (mul_pos (zero_lt_one.trans_le ha) hF₀pos) hFbound
      _ = (P x / a τ) / (F₀ : ℝ) := (div_div _ _ _).symm
      _ ≤ _ := (div_le_div_of_nonneg_right hS hF₀pos.le).trans hre
  · intro p hp
    obtain ⟨he, hρ, hmid, he', hρ', heq⟩ := hresult.2 p hp
    exact ⟨he, hρ, hmid, smooth_mono (M := M x) he' hA₂,
      denominator_mono (M := M x) hρ' hA₂, heq⟩


end LocalUniformity.MiddleGluingUniformStep

universe v8_closure_6669a0bda8214605_u0 v8_closure_6669a0bda8214605_u1
def _root_.«LocalUniformity».«MiddleGluingUniformStep».«stageRelation» : _root_.«LocalUniformity».«MiddleGluingUniformStepSpec».«stageRelationType».{v8_closure_6669a0bda8214605_u0, v8_closure_6669a0bda8214605_u1} :=
  @_root_.«LocalUniformity».«MiddleGluingUniformStep».«stageRelation_conditional».{v8_closure_6669a0bda8214605_u0, v8_closure_6669a0bda8214605_u1}
theorem _root_.«LocalUniformity».«MiddleGluingUniformStep».«uniformStep» : _root_.«LocalUniformity».«MiddleGluingUniformStepSpec».«uniformStepStatement».{v8_closure_6669a0bda8214605_u0, v8_closure_6669a0bda8214605_u1} :=
  @_root_.«LocalUniformity».«MiddleGluingUniformStep».«uniformStep_conditional».{v8_closure_6669a0bda8214605_u0, v8_closure_6669a0bda8214605_u1} (@_root_.«LocalUniformity».«MiddleGluingLocalStep».«descendOneStage».{v8_closure_6669a0bda8214605_u0, v8_closure_6669a0bda8214605_u1}) (@_root_.«LocalUniformity».«MiddleGluingLocalStep».«logProductBounds».{v8_closure_6669a0bda8214605_u0, v8_closure_6669a0bda8214605_u1}) (@_root_.«LocalUniformity».«MiddleGluingLocalStep».«smoothRestrict».{v8_closure_6669a0bda8214605_u0, v8_closure_6669a0bda8214605_u1}) (@_root_.«LocalUniformity».«MiddleGluingLocalStep».«denominatorRestrict».{v8_closure_6669a0bda8214605_u0, v8_closure_6669a0bda8214605_u1}) (@_root_.«LocalUniformity».«MiddleGluingLocalStep».«inverseBounds».{v8_closure_6669a0bda8214605_u0, v8_closure_6669a0bda8214605_u1})
