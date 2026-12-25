import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cones
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StateQuotient
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.LinearAlgebra.Quotient.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JointGeometry.GEO13

open scoped BigOperators

noncomputable section

variable {n : ℕ}

local notation "P" => MvPolynomial (Fin n) ℝ

abbrev stateRadical := @Specs.JointGeometry.GEO13.stateRadical
abbrev StateQuotient := @Specs.JointGeometry.GEO13.StateQuotient
abbrev StateQuotientData := @Specs.JointGeometry.GEO13.StateQuotientData

theorem mem_stateRadical {L : P →ₗ[ℝ] ℝ} {a : P} :
    a ∈ stateRadical L ↔ ∀ b : P, L (a * b) = 0 := by
  simp [Specs.JointGeometry.GEO13.stateRadical, mul_comm]

/-- The null vectors of a positive semidefinite polynomial form are its radical. -/
theorem mem_stateRadical_iff (L : P →ₗ[ℝ] ℝ) (h : ∀ a, 0 ≤ L (a ^ 2)) (a : P) :
    a ∈ stateRadical L ↔ L (a ^ 2) = 0 := by
  rw [mem_stateRadical]
  refine ⟨fun ha => by simpa only [pow_two] using ha a, fun ha b => ?_⟩
  have hquad (t : ℝ) : 0 ≤ L (a ^ 2) * (t * t) + (2 * L (a * b)) * t + L (b ^ 2) := by
    have hexpand : (t • a + b) ^ 2 =
        (t * t) • a ^ 2 + (2 * t) • (a * b) + b ^ 2 := by
      simp only [← MvPolynomial.C_mul', map_mul, map_ofNat]
      ring
    have ht := h (t • a + b)
    rw [hexpand] at ht
    simp only [map_add, map_smul, smul_eq_mul] at ht
    convert ht using 1; ring
  have hd := discrim_le_zero hquad
  rw [discrim, ha, mul_zero, zero_mul, sub_zero] at hd
  nlinarith [sq_nonneg (2 * L (a * b))]

private theorem state_sq_nonneg {M : Set P} {L : P →ₗ[ℝ] ℝ}
    (hM : IsQuadraticModule M) (hL : ∀ a ∈ M, 0 ≤ L a) (a : P) : 0 ≤ L (a ^ 2) := by
  apply hL
  simpa only [mul_one] using hM.2.2 a hM.1

/-- Applying the state to the ball certificate scaled by a square bounds the sum
of squared coordinate terms. Each summand is nonnegative. -/
theorem state_coordinate_sq_bound (M : Set P) (L : P →ₗ[ℝ] ℝ) (B : ℝ)
    (hM : IsQuadraticModule M) (hL : ∀ a ∈ M, 0 ≤ L a)
    (hball : MvPolynomial.C B - (∑ i : Fin n, MvPolynomial.X i ^ 2) ∈ M) :
    (∀ a : P, (∑ i : Fin n, L ((MvPolynomial.X i * a) ^ 2)) ≤ B * L (a ^ 2)) ∧
    (∀ (a : P) (j : Fin n),
      L ((MvPolynomial.X j * a) ^ 2) ≤ ∑ i : Fin n, L ((MvPolynomial.X i * a) ^ 2)) := by
  constructor
  · intro a
    have h := hL _ (hM.2.2 a hball)
    rw [mul_sub, mul_comm (a ^ 2) (MvPolynomial.C B), MvPolynomial.C_mul',
      Finset.mul_sum, map_sub, map_smul, smul_eq_mul, map_sum] at h
    simp_rw [← mul_pow, mul_comm a (MvPolynomial.X _)] at h
    exact sub_nonneg.mp h
  · intro a j
    exact Finset.single_le_sum (fun i _ => state_sq_nonneg hM hL (MvPolynomial.X i * a))
      (Finset.mem_univ j)

variable (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ)

private def stateForm : P →ₗ[ℝ] P →ₗ[ℝ] ℝ :=
  (LinearMap.mul ℝ P).compr₂ L

private def quotientForm : StateQuotient L →ₗ[ℝ] StateQuotient L →ₗ[ℝ] ℝ :=
  (stateForm L).liftQ₂ (stateRadical L) (stateRadical L)
    (by
      intro a ha
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro b
      exact (mem_stateRadical.mp ha) b)
    (by
      intro a ha
      rw [LinearMap.mem_ker]
      apply LinearMap.ext
      intro b
      change L (b * a) = 0
      rw [mul_comm b a]
      exact (mem_stateRadical.mp ha) b)

@[instance_reducible]
private def quotientCore (hsq : ∀ a, 0 ≤ L (a ^ 2)) :
    InnerProductSpace.Core ℝ (StateQuotient L) where
  inner u v := quotientForm L u v
  conj_inner_symm u v := by
    obtain ⟨a, rfl⟩ := (stateRadical L).mkQ_surjective u
    obtain ⟨b, rfl⟩ := (stateRadical L).mkQ_surjective v
    change L (b * a) = L (a * b)
    rw [mul_comm]
  re_inner_nonneg u := by
    obtain ⟨a, rfl⟩ := (stateRadical L).mkQ_surjective u
    change 0 ≤ L (a * a)
    simpa only [pow_two] using hsq a
  add_left u v w := by rw [map_add, LinearMap.add_apply]
  smul_left u v t := by
    change quotientForm L (t • u) v = t * quotientForm L u v
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  definite u := by
    obtain ⟨a, rfl⟩ := (stateRadical L).mkQ_surjective u
    change L (a * a) = 0 → Submodule.Quotient.mk a = 0
    rw [← pow_two, Submodule.Quotient.mk_eq_zero, mem_stateRadical_iff L hsq]
    exact id

/-- Multiplication descends because the radical is stable under multiplication
by any polynomial. -/
def stateQuotientMul (p : P) : StateQuotient L →ₗ[ℝ] StateQuotient L :=
  (stateRadical L).mapQ (stateRadical L) (LinearMap.mul ℝ P p) (by
    intro a ha
    change p * a ∈ stateRadical L
    rw [mem_stateRadical]
    intro b
    rw [mul_comm p a, mul_assoc]
    exact (mem_stateRadical.mp ha) (p * b))

@[simp]
theorem stateQuotientMul_mk (p a : P) :
    stateQuotientMul L p ((stateRadical L).mkQ a) = (stateRadical L).mkQ (p * a) :=
  rfl

/-- The normalized state endows the quotient by its radical with the induced
inner product and the bounded coordinate multiplications. -/
def makeStateQuotient (M : Set P) (B : ℝ) (hM : IsQuadraticModule M)
    (hone : L 1 = 1) (hL : ∀ a ∈ M, 0 ≤ L a)
    (hball : MvPolynomial.C B - (∑ i : Fin n, MvPolynomial.X i ^ 2) ∈ M) :
    StateQuotientData L B := by
  let core := quotientCore L (state_sq_nonneg hM hL)
  letI := core.toNormedAddCommGroup
  have norm_sq_mk (a : P) : ‖(stateRadical L).mkQ a‖ ^ 2 = L (a ^ 2) := by
    change (Real.sqrt (L (a * a))) ^ 2 = L (a ^ 2)
    rw [← pow_two, Real.sq_sqrt (state_sq_nonneg hM hL a)]
  refine
    { core := core
      coord := fun j => stateQuotientMul L (MvPolynomial.X j)
      inner_mk := fun _ _ => rfl
      coord_mk := fun j a => stateQuotientMul_mk L (MvPolynomial.X j) a
      coord_symmetric := ?_
      coord_commute := ?_
      norm_one := ?_
      coord_norm_sq_le := ?_ }
  · intro j u v
    obtain ⟨a, rfl⟩ := (stateRadical L).mkQ_surjective u
    obtain ⟨b, rfl⟩ := (stateRadical L).mkQ_surjective v
    change L (MvPolynomial.X j * a * b) = L (a * (MvPolynomial.X j * b))
    rw [mul_comm (MvPolynomial.X j) a, mul_assoc]
  · intro i j
    apply LinearMap.ext
    intro u
    obtain ⟨a, rfl⟩ := (stateRadical L).mkQ_surjective u
    change (stateRadical L).mkQ (MvPolynomial.X i * (MvPolynomial.X j * a)) =
      (stateRadical L).mkQ (MvPolynomial.X j * (MvPolynomial.X i * a))
    rw [mul_left_comm]
  · change ‖(stateRadical L).mkQ 1‖ = 1
    have h := norm_sq_mk (1 : P)
    rw [one_pow, hone] at h
    nlinarith [norm_nonneg ((stateRadical L).mkQ (1 : P))]
  · intro j u
    obtain ⟨a, rfl⟩ := (stateRadical L).mkQ_surjective u
    simp only [stateQuotientMul_mk]
    obtain ⟨hsum, hcoord⟩ := state_coordinate_sq_bound M L B hM hL hball
    calc
      _ = L ((MvPolynomial.X j * a) ^ 2) := norm_sq_mk _
      _ ≤ B * L (a ^ 2) := (hcoord a j).trans (hsum a)
      _ = _ := (congrArg (B * ·) (norm_sq_mk a)).symm

theorem state_quotient_exists (M : Set P) (L : P →ₗ[ℝ] ℝ) (B : ℝ)
    (hM : IsQuadraticModule M) (hone : L 1 = 1) (hL : ∀ a ∈ M, 0 ≤ L a) (_ : 0 < B)
    (hball : MvPolynomial.C B - (∑ i : Fin n, MvPolynomial.X i ^ 2) ∈ M) :
    Nonempty (StateQuotientData L B) :=
  ⟨makeStateQuotient L M B hM hone hL hball⟩

end

end JointGeometry.GEO13
