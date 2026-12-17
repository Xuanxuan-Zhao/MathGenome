import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.UnitLog
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.RingTheory.PowerSeries.Log

open scoped BigOperators PowerSeries.WithPiTopology
open Finset

namespace ArithmeticShiftLaws.UnitLog

variable {A : Type*} [CommRing A] [Algebra ℂ A]

omit [Algebra ℂ A] in
private theorem pow_zero_of_mem {I : Ideal A} {b : ℕ} (h : I ^ b = ⊥)
    {x : A} (hx : x ∈ I) : x ^ b = 0 :=
  Ideal.mem_bot.mp (h ▸ Ideal.pow_mem_pow hx b)

theorem exp_sub_one_mem (I : Ideal A) {b : ℕ} (hb : 0 < b)
    {x : A} (hx : x ∈ I) : exp b x - 1 ∈ I := by
  unfold exp
  rw [← sum_range_add_sum_Ico _ (show 1 ≤ b from hb)]
  simp only [sum_range_one, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_smul,
    add_sub_cancel_left]
  exact I.sum_mem fun j hj => by
    rw [Algebra.smul_def]
    exact I.mul_mem_left _ (I.pow_mem_of_mem hx j (mem_Ico.mp hj).1)

theorem logOneAdd_mem (I : Ideal A) (b : ℕ) {x : A} (hx : x ∈ I) :
    logOneAdd b x ∈ I := by
  exact I.sum_mem fun j hj => by
    rw [Algebra.smul_def]
    exact I.mul_mem_left _ (I.pow_mem_of_mem hx j (mem_Ico.mp hj).1)

noncomputable local instance : Algebra ℚ A := ((algebraMap ℂ A).comp (algebraMap ℚ ℂ)).toAlgebra

local instance : IsScalarTower ℚ ℂ A := IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem exp_eq_nilpotentExp {b : ℕ} {x : A} (hx : x ^ b = 0) :
    exp b x = IsNilpotent.exp x := by
  rw [IsNilpotent.exp_eq_sum hx, exp]
  apply sum_congr rfl
  intro j _
  rw [one_div, ← algebraMap_smul ℂ ((j.factorial : ℚ)⁻¹)]
  simp

theorem expAdd : Specs.expAdd := by
  intro A _ _ I b _ h x hx y hy
  rw [exp_eq_nilpotentExp (pow_zero_of_mem h (I.add_mem hx hy)),
    exp_eq_nilpotentExp (pow_zero_of_mem h hx), exp_eq_nilpotentExp (pow_zero_of_mem h hy)]
  exact IsNilpotent.exp_add_of_commute (Commute.all x y)
    ⟨b, pow_zero_of_mem h hx⟩ ⟨b, pow_zero_of_mem h hy⟩

section Evaluation

-- The discrete topology permits formal evaluation at nilpotent elements in any algebra.
variable [UniformSpace A] [DiscreteUniformity A]
attribute [local instance] DiscreteTopology.instContinuousSMul

omit [Algebra ℂ A] in
open PowerSeries in
private theorem evaluate_X {x : A} (hx : HasEval x) :
    aeval hx (X : PowerSeries A) = x := by
  rw [coe_aeval, eval₂_X]

omit [Algebra ℂ A] in
open PowerSeries in
private theorem evaluate_eq_sum {x : A} (hx : HasEval x) {b : ℕ} (h : x ^ b = 0)
    (f : PowerSeries A) : aeval hx f = ∑ j ∈ range b, coeff j f * x ^ j := by
  rw [aeval_eq_sum, tsum_eq_sum (s := range b)]
  · simp only [smul_eq_mul]
  · intro j hj
    have hbj : b ≤ j := Nat.le_of_not_gt (mt mem_range.mpr hj)
    rw [pow_eq_zero_of_le hbj h, smul_zero]

open PowerSeries in
private theorem evaluate_exp {x : A} (hx : HasEval x) {b : ℕ} (h : x ^ b = 0) :
    aeval hx (PowerSeries.exp A) = UnitLog.exp b x := by
  rw [evaluate_eq_sum hx h, UnitLog.exp]
  apply sum_congr rfl
  intro j _
  rw [coeff_exp, Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ ℂ A]
  simp

open PowerSeries in
private theorem evaluate_log {x : A} (hx : HasEval x) {b : ℕ} (h : x ^ b = 0)
    (hb : 0 < b) : aeval hx (PowerSeries.log A) = logOneAdd b x := by
  rw [evaluate_eq_sum hx h, logOneAdd, ← sum_range_add_sum_Ico _ (show 1 ≤ b from hb)]
  simp only [sum_range_one, coeff_log, ite_true, zero_mul, zero_add]
  apply sum_congr rfl
  intro j hj
  have hj0 : j ≠ 0 := Nat.ne_of_gt (mem_Ico.mp hj).1
  simp only [hj0, ite_false, Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ ℂ A]
  simp

omit [Algebra ℂ A] in
open PowerSeries in
private theorem evaluate_subst {x : A} (hx : HasEval x) {g : PowerSeries A} (hg : HasSubst g)
    (f : PowerSeries A) :
    aeval hx (f.subst g) = aeval (hg.hasEval.map (continuous_aeval hx)) f := by
  have h := DFunLike.congr_fun
    (comp_aeval (S := PowerSeries A) (ε := aeval hx) hg.hasEval (continuous_aeval hx)) f
  simpa only [AlgHom.comp_apply, ← substAlgHom_eq_aeval hg, coe_substAlgHom] using h

private theorem inverseLaws_discrete (I : Ideal A) (b : ℕ) (hb : 0 < b)
    (h : I ^ b = ⊥) (x : A) (hx : x ∈ I) :
    exp b x - 1 ∈ I ∧ logOneAdd b x ∈ I ∧
      logOneAdd b (exp b x - 1) = x ∧ exp b (logOneAdd b x) = 1 + x := by
  have he := exp_sub_one_mem I hb hx
  have hl := logOneAdd_mem I b hx
  let px : PowerSeries.HasEval x :=
    (show IsNilpotent x from ⟨b, pow_zero_of_mem h hx⟩).isTopologicallyNilpotent
  refine ⟨he, hl, ?_, ?_⟩
  · have H := congrArg (PowerSeries.aeval px) (PowerSeries.subst_log_exp_sub_one A)
    rw [evaluate_subst px PowerSeries.HasSubst.exp_sub_one, evaluate_X px] at H
    have he' : PowerSeries.aeval px (PowerSeries.exp A - 1) = exp b x - 1 := by
      rw [map_sub, map_one, evaluate_exp px (pow_zero_of_mem h hx)]
    have hp : PowerSeries.aeval px (PowerSeries.exp A - 1) ^ b = 0 := by
      rw [he']
      exact pow_zero_of_mem h he
    rw [evaluate_log _ hp hb, he'] at H
    exact H
  · have H := congrArg (PowerSeries.aeval px) (PowerSeries.subst_exp_log A)
    rw [evaluate_subst px PowerSeries.HasSubst.log, map_add, map_one, evaluate_X px] at H
    have hl' := evaluate_log px (pow_zero_of_mem h hx) hb
    have hp : PowerSeries.aeval px (PowerSeries.log A) ^ b = 0 := by
      rw [hl']
      exact pow_zero_of_mem h hl
    rw [evaluate_exp _ hp, hl'] at H
    exact H

end Evaluation

theorem inverseLaws : Specs.inverseLaws := by
  intro A _ _ I b hb h x hx
  let : UniformSpace A := ⊥
  let : DiscreteUniformity A := ⟨rfl⟩
  exact inverseLaws_discrete I b hb h x hx

private theorem normalized_mem_ker (χ : A →ₐ[ℂ] ℂ) {g : A} (hg : χ g ≠ 0) :
    (χ g)⁻¹ • g - 1 ∈ RingHom.ker χ.toRingHom := by
  change χ ((χ g)⁻¹ • g - 1) = 0
  simp [smul_eq_mul, hg]

private theorem scalar_exp (χ : A →ₐ[ℂ] ℂ) {b : ℕ} (hb : 0 < b) {x : A}
    (hx : x ∈ RingHom.ker χ.toRingHom) : χ (exp b x) = 1 := by
  have h := exp_sub_one_mem (RingHom.ker χ.toRingHom) hb hx
  change χ (exp b x - 1) = 0 at h
  rwa [map_sub, map_one, sub_eq_zero] at h

theorem unitIff : Specs.unitIff := by
  intro A _ _ χ b _ h g
  constructor
  · intro hg
    exact isUnit_iff_ne_zero.mp (hg.map χ.toRingHom)
  · intro hg
    let y := (χ g)⁻¹ • g - 1
    have hy : IsNilpotent y := ⟨b, pow_zero_of_mem h (normalized_mem_ker χ hg)⟩
    have hu : IsUnit (algebraMap ℂ A (χ g)) :=
      (isUnit_iff_ne_zero.mpr hg).map (algebraMap ℂ A)
    have he : algebraMap ℂ A (χ g) * (1 + y) = g := by
      rw [← Algebra.smul_def, add_comm, show y + 1 = (χ g)⁻¹ • g by simp [y],
        smul_smul, mul_inv_cancel₀ hg, one_smul]
    exact he ▸ hu.mul hy.isUnit_one_add

theorem coordinates : Specs.coordinates := by
  intro A _ _ χ b hb h g hg
  let I := RingHom.ker χ.toRingHom
  let y := (χ g)⁻¹ • g - 1
  have hy : y ∈ I := normalized_mem_ker χ hg
  obtain ⟨_, hv, _, he⟩ := inverseLaws I b hb h y hy
  refine ⟨hv, ?_, ?_⟩
  · change χ g • exp b (logOneAdd b y) = g
    rw [he, add_comm, show y + 1 = (χ g)⁻¹ • g by simp [y],
      smul_smul, mul_inv_cancel₀ hg, one_smul]
  · intro z w hw hwg
    have hz : z = χ g := by
      simpa [scalar_exp χ hb hw] using congrArg χ hwg
    refine ⟨hz, ?_⟩
    have hwy : exp b w - 1 = y := by
      change exp b w - 1 = (χ g)⁻¹ • g - 1
      have hnormalized := congrArg (fun a : A => (χ g)⁻¹ • a) hwg
      rw [hz, smul_smul, inv_mul_cancel₀ hg, one_smul] at hnormalized
      rw [hnormalized]
    exact (inverseLaws I b hb h w hw).2.2.1.symm.trans (congrArg (logOneAdd b) hwy)

theorem continuousCoordinates : Specs.continuousCoordinates := by
  intro A _ _ _ _ _ χ b _ _
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing ℂ A
  have hχ : Continuous (χ : A → ℂ) :=
    IsModuleTopology.continuous_of_linearMap χ.toLinearMap
  have hExp : Continuous (exp b : A → A) := by
    unfold exp
    exact continuous_finsetSum _ fun j _ => (continuous_id.pow j).const_smul _
  have hLog : Continuous (logOneAdd b : A → A) := by
    unfold logOneAdd
    exact continuous_finsetSum _ fun j _ => (continuous_id.pow j).const_smul _
  refine ⟨hχ.continuousOn.prodMk ?_, ?_⟩
  · exact hLog.comp_continuousOn
      (((hχ.continuousOn.inv₀ fun _ hx => hx).smul continuous_id.continuousOn).sub
        continuous_const.continuousOn)
  · exact continuous_fst.smul (hExp.comp (continuous_subtype_val.comp continuous_snd))

end ArithmeticShiftLaws.UnitLog
