import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.UnitriangularLog
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension

open scoped ContDiff Matrix.Norms.Operator
open Finset
open Specs.GeoEleven.UnitriangularLog

noncomputable section

namespace GeoEleven.UnitriangularLog

def strictUpper : strictUpperType := strictUpperValue
def unitriangular : unitriangularType := unitriangularValue
def log : logType := @logValue

/-- The affine description of the unitriangular locus is equivalent to its
entry equations. -/
theorem mem_unitriangular_iff {n : ℕ} {A : Mat n} :
    A ∈ unitriangular n ↔
      (∀ i j : Fin n, j < i → A i j = 0) ∧ (∀ i : Fin n, A i i = 1) := by
  change (∀ i j : Fin n, j ≤ i → (A - 1) i j = 0) ↔ _
  simp only [Matrix.sub_apply, sub_eq_zero]
  constructor
  · intro h
    exact ⟨fun i j hij => (h i j hij.le).trans (Matrix.one_apply_ne hij.ne'),
      fun i => (h i i le_rfl).trans (Matrix.one_apply_eq i)⟩
  · rintro ⟨hbelow, hdiag⟩ i j hij
    rcases lt_or_eq_of_le hij with hlt | heq
    · rw [hbelow i j hlt, Matrix.one_apply_ne hlt.ne']
    · subst j
      rw [hdiag i, Matrix.one_apply_eq]

private theorem pow_entry_zero {n : ℕ} {X : Mat n} (hX : X ∈ strictUpperValue n)
    (k : ℕ) (i j : Fin n) (hij : j.val < i.val + k) : (X ^ k) i j = 0 := by
  change ∀ i j : Fin n, j ≤ i → X i j = 0 at hX
  induction k generalizing i j with
  | zero =>
      rw [pow_zero, Matrix.one_apply_ne]
      intro h
      subst j
      omega
  | succ k ih =>
      rw [pow_succ', Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro a _
      by_cases ha : a ≤ i
      · rw [hX _ _ ha, zero_mul]
      · rw [ih a j (by change ¬a.val ≤ i.val at ha; omega), mul_zero]

theorem pow_eq_zero : pow_eq_zeroType := by
  intro n X hX
  ext i j
  exact pow_entry_zero hX n i j (by have := j.isLt; omega)

private theorem pow_mem {n k : ℕ} {X : Mat n} (hX : X ∈ strictUpperValue n)
    (hk : 0 < k) : X ^ k ∈ strictUpperValue n := by
  intro i j hij
  change j.val ≤ i.val at hij
  exact pow_entry_zero hX k i j (by omega)

theorem exp_eq_sum : exp_eq_sumType := by
  intro n X hX
  have he := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) X).tsum_eq
  refine he.symm.trans ?_
  apply tsum_eq_sum
  intro j hj
  rw [_root_.pow_eq_zero_of_le (by simpa using hj) (pow_eq_zero n X hX), smul_zero]

theorem exp_eq_nilpotent_exp : exp_eq_nilpotent_expType := by
  intro n X hX
  rw [exp_eq_sum n X hX, IsNilpotent.exp_eq_sum (pow_eq_zero n X hX)]
  apply sum_congr rfl
  intro j _
  rw [← smul_one_smul ℝ ((j.factorial : ℚ)⁻¹), Rat.smul_one_eq_cast]
  push_cast
  rfl

private theorem exp_sub_one_mem {n : ℕ} {X : Mat n} (hX : X ∈ strictUpperValue n) :
    NormedSpace.exp X - 1 ∈ strictUpperValue n := by
  cases n with
  | zero => rw [Subsingleton.elim (NormedSpace.exp X - 1) 0]; exact Submodule.zero_mem _
  | succ n =>
      rw [exp_eq_sum _ X hX, Finset.sum_range_succ']
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
        add_sub_cancel_right]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (pow_mem hX (Nat.succ_pos j))

private theorem log_mem {n : ℕ} {A : Mat n} (hA : A ∈ unitriangularValue n) :
    logValue A ∈ strictUpperValue n := by
  apply Submodule.sum_mem
  intro j hj
  exact Submodule.smul_mem _ _ (pow_mem hA ((mem_Ico.mp hj).1))

open PowerSeries in
private theorem aeval_trunc_coe {R : Type*} [Ring R] [Algebra ℝ R]
    {U : R} {n : ℕ} (hU : U ^ n = 0) (p : Polynomial ℝ) :
    Polynomial.aeval U (trunc n (p : PowerSeries ℝ)) = Polynomial.aeval U p := by
  have hd : (Polynomial.X : Polynomial ℝ) ^ n ∣ p - trunc n (p : PowerSeries ℝ) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    simp [coeff_trunc, hd]
  obtain ⟨q, hq⟩ := hd
  have h := congrArg (Polynomial.aeval U) hq
  exact (sub_eq_zero.mp (by simpa [hU] using h)).symm

/-- Evaluate modulo the power of the variable that vanishes at the matrix. -/
private def evalTrunc {R : Type*} [Ring R] [Algebra ℝ R]
    {U : R} {n : ℕ} (hU : U ^ n = 0) : PowerSeries ℝ →ₐ[ℝ] R where
  toFun f := Polynomial.aeval U (PowerSeries.trunc n f)
  map_zero' := by simp
  map_add' f g := by simp
  map_one' := by
    simpa only [Polynomial.coe_one, map_one] using aeval_trunc_coe hU (1 : Polynomial ℝ)
  map_mul' f g := by
    rw [← PowerSeries.trunc_trunc_mul_trunc]
    simpa only [Polynomial.coe_mul, map_mul] using
      (aeval_trunc_coe hU (PowerSeries.trunc n f * PowerSeries.trunc n g))
  commutes' r := by
    simpa only [Polynomial.coe_C, PowerSeries.algebraMap_apply, Polynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply] using aeval_trunc_coe hU (Polynomial.C r)

private theorem evalTrunc_coe {R : Type*} [Ring R] [Algebra ℝ R]
    {U : R} {n : ℕ} (hU : U ^ n = 0) (p : Polynomial ℝ) :
    evalTrunc hU (p : PowerSeries ℝ) = Polynomial.aeval U p :=
  aeval_trunc_coe hU p

private theorem evalTrunc_X {R : Type*} [Ring R] [Algebra ℝ R]
    {U : R} {n : ℕ} (hU : U ^ n = 0) : evalTrunc hU PowerSeries.X = U := by
  rw [← Polynomial.coe_X, evalTrunc_coe, Polynomial.aeval_X]

private theorem evalTrunc_sum {R : Type*} [Ring R] [Algebra ℝ R]
    {U : R} {n : ℕ} (hU : U ^ n = 0) (f : PowerSeries ℝ) :
    evalTrunc hU f = ∑ j ∈ range n, PowerSeries.coeff j f • U ^ j := by
  change Polynomial.aeval U (PowerSeries.trunc n f) = _
  rw [Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range]
  simp only [Algebra.smul_def]

/-- Substituting before evaluating gives the same result as evaluating twice. -/
private theorem evalTrunc_subst {R : Type*} [Ring R] [Algebra ℝ R]
    {U : R} {n : ℕ} (hU : U ^ n = 0) (f g : PowerSeries ℝ)
    (hg : PowerSeries.HasSubst g) (hV : (evalTrunc hU g) ^ n = 0) :
    evalTrunc hU (f.subst g) = evalTrunc hV f := by
  let T := evalTrunc hU
  let σ : PowerSeries ℝ →ₐ[ℝ] PowerSeries ℝ := PowerSeries.substAlgHom hg
  rw [← PowerSeries.coe_substAlgHom hg]
  change T (σ f) = Polynomial.aeval (T g) (PowerSeries.trunc n f)
  have hX : σ PowerSeries.X = g := PowerSeries.substAlgHom_X hg
  have hpoly (p : Polynomial ℝ) : T (σ (p : PowerSeries ℝ)) = Polynomial.aeval (T g) p := by
    rw [show σ (p : PowerSeries ℝ) = (Polynomial.aeval g) p from
        PowerSeries.substAlgHom_coe hg p]
    exact (Polynomial.aeval_algHom_apply T g p).symm
  conv_lhs => rw [PowerSeries.eq_shift_mul_X_pow_add_trunc n f]
  rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, hX]
  change T _ * (evalTrunc hU g) ^ n + T (σ _) = _
  rw [hV, mul_zero, zero_add, hpoly]

private theorem evalTrunc_exp {n : ℕ} {U : Mat n} (hU : U ∈ strictUpperValue n) :
    evalTrunc (pow_eq_zero _ _ hU) (PowerSeries.exp ℝ) = NormedSpace.exp U := by
  rw [evalTrunc_sum, exp_eq_sum _ _ hU]
  apply sum_congr rfl
  intro j _
  simp [PowerSeries.coeff_exp, one_div]

private theorem evalTrunc_log {n : ℕ} {U : Mat n} (hU : U ∈ strictUpperValue n) :
    evalTrunc (pow_eq_zero _ _ hU) (PowerSeries.log ℝ) = logValue (1 + U) := by
  rw [evalTrunc_sum]
  simp only [logValue, add_sub_cancel_left, PowerSeries.coeff_log]
  rw [← sum_subset (s₁ := Ico 1 n) (s₂ := range n)]
  · apply sum_congr rfl
    intro j hj
    have hj0 : j ≠ 0 := Nat.ne_of_gt (mem_Ico.mp hj).1
    simp [hj0]
  · intro j hj
    exact mem_range.mpr (mem_Ico.mp hj).2
  · intro j hj hnot
    have : j = 0 := by simp only [mem_range, mem_Ico] at *; omega
    simp [this]

theorem exp_log : exp_logType := by
  intro n A hA
  change A - 1 ∈ strictUpperValue n at hA
  let U := A - 1
  let hU := pow_eq_zero n U hA
  let L := evalTrunc hU (PowerSeries.log ℝ)
  have add_U : 1 + U = A := by dsimp [U]; abel
  have hL : L = logValue A := (evalTrunc_log hA).trans (congrArg logValue add_U)
  have hLm : L ∈ strictUpperValue n := hL.symm ▸ log_mem hA
  refine ⟨log_mem hA, ?_⟩
  calc
    NormedSpace.exp (logValue A) = NormedSpace.exp L := congrArg NormedSpace.exp hL.symm
    _ = evalTrunc (pow_eq_zero n L hLm) (PowerSeries.exp ℝ) := (evalTrunc_exp hLm).symm
    _ = evalTrunc hU ((PowerSeries.exp ℝ).subst (PowerSeries.log ℝ)) :=
      (evalTrunc_subst hU _ _ PowerSeries.HasSubst.log (pow_eq_zero n L hLm)).symm
    _ = 1 + U := by rw [PowerSeries.subst_exp_log, map_add, map_one, evalTrunc_X]
    _ = A := add_U

theorem log_exp : log_expType := by
  intro n X hX
  let hXn := pow_eq_zero n X hX
  let G := PowerSeries.exp ℝ - 1
  let V := evalTrunc hXn G
  have hV : V = NormedSpace.exp X - 1 := by
    dsimp only [V, G]
    rw [map_sub, map_one, evalTrunc_exp hX]
  have hVm : V ∈ strictUpperValue n := hV.symm ▸ exp_sub_one_mem hX
  have add_V : 1 + V = NormedSpace.exp X := by rw [hV]; abel
  refine ⟨exp_sub_one_mem hX, ?_⟩
  calc
    logValue (NormedSpace.exp X) = logValue (1 + V) := congrArg logValue add_V.symm
    _ = evalTrunc (pow_eq_zero n V hVm) (PowerSeries.log ℝ) := (evalTrunc_log hVm).symm
    _ = evalTrunc hXn ((PowerSeries.log ℝ).subst G) :=
      (evalTrunc_subst hXn _ _ PowerSeries.HasSubst.exp_sub_one (pow_eq_zero n V hVm)).symm
    _ = X := by rw [show G = PowerSeries.exp ℝ - 1 by rfl,
        PowerSeries.subst_log_exp_sub_one, evalTrunc_X]

private theorem log_contDiff (n : ℕ) : ContDiff ℝ ∞ (@logValue n) := by
  unfold logValue
  apply ContDiff.sum
  intro j _
  have h : ContDiff ℝ ∞ (fun A : Mat n => A - 1) := contDiff_id.sub contDiff_const
  exact (h.pow j).const_smul (((-1 : ℝ) ^ (j + 1)) / (j : ℝ))

theorem exp_diffeomorphism : exp_diffeomorphismType := by
  intro n
  let S := strictUpperValue n
  let e : S ≃ S :=
    { toFun := fun X => ⟨NormedSpace.exp (X : Mat n) - 1, exp_sub_one_mem X.property⟩
      invFun := fun U => ⟨logValue (1 + (U : Mat n)), log_mem
        (show 1 + (U : Mat n) - 1 ∈ S by simpa only [add_sub_cancel_left] using U.property)⟩
      left_inv := fun X => Subtype.ext (by
        change logValue (1 + (NormedSpace.exp (X : Mat n) - 1)) = _
        have h : 1 + (NormedSpace.exp (X : Mat n) - 1) = NormedSpace.exp (X : Mat n) := by abel
        rw [h]
        exact (log_exp n X X.property).2)
      right_inv := fun U => Subtype.ext (by
        change NormedSpace.exp (logValue (1 + (U : Mat n))) - 1 = _
        rw [(exp_log n (1 + (U : Mat n)) (show 1 + (U : Mat n) - 1 ∈ S by
          simpa only [add_sub_cancel_left] using U.property)).2, add_sub_cancel_left]) }
  obtain ⟨Q, hQ⟩ := S.exists_isCompl
  let p : Mat n →L[ℝ] S := (S.projectionOnto Q hQ).toContinuousLinearMap
  have hp (x : S) : p (x : Mat n) = x := Submodule.projectionOnto_apply_left hQ x
  have hi : ContDiff ℝ ∞ (fun x : S => (x : Mat n)) := S.subtypeL.contDiff
  have he : ContDiff ℝ ∞ (fun X : S => NormedSpace.exp (X : Mat n)) := by
    simp_rw [show ∀ X : S, NormedSpace.exp (X : Mat n) = _ from
      fun X => exp_eq_sum n X X.property]
    exact ContDiff.sum fun j _ => (hi.pow j).const_smul ((j.factorial : ℝ)⁻¹)
  refine ⟨e, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · have h := p.contDiff.comp (he.sub (contDiff_const (c := (1 : Mat n))))
    convert h using 1
    funext X
    exact (hp (e X)).symm
  · have h := p.contDiff.comp ((log_contDiff n).comp ((contDiff_const (c := (1 : Mat n))).add hi))
    convert h using 1
    funext U
    exact (hp (e.symm U)).symm

end GeoEleven.UnitriangularLog
