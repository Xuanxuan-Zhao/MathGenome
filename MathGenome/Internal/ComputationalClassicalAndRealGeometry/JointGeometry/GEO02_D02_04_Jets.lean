import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_04_Jets
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_04_Charts
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.DiscreteValuationRing.Basic

noncomputable section

open AlgebraicGeometry
open scoped AlgebraicGeometry TensorProduct Polynomial

universe u w z

set_option linter.style.haveILetI false

namespace JointGeometry.PlaneCurveJets

open Specs.JointGeometry.PlaneCurveJets
open Polynomial (X coeff)

section Polynomial

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {σ : Type w} [DecidableEq σ]

private theorem squareZeroSubstitution {R : Type z} [CommRing R] [Algebra k R]
    (x : σ → R) (v : σ) (δ : R) (hδ : δ * δ = 0) (F : MvPolynomial σ k) :
    MvPolynomial.aeval (fun j => if j = v then x j + δ else x j) F =
      MvPolynomial.aeval x F + MvPolynomial.aeval x (MvPolynomial.pderiv v F) * δ := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G ihF ihG =>
    simp only [map_add, ihF, ihG]
    ring
  | mul_X F j ih =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, map_add, ih]
    by_cases h : j = v
    · subst j
      simp only [ite_true, MvPolynomial.pderiv_X_self, map_one, mul_one]
      linear_combination MvPolynomial.aeval x (MvPolynomial.pderiv v F) * hδ
    · simp [h, MvPolynomial.pderiv_X_of_ne h]
      ring

private theorem eval_zero_substitute (x : σ → K) (v : σ) (V : K[X])
    (hV : V.coeff 0 = x v) (F : MvPolynomial σ k) :
    (substitute x v V F).coeff 0 = MvPolynomial.aeval x F := by
  let f : K[X] →ₐ[k] K := (Polynomial.aeval (0 : K)).restrictScalars k
  have h : f.comp (substitute x v V) = MvPolynomial.aeval x := by
    ext j
    by_cases hj : j = v
    · subst j
      simpa [f, substitute, ← Polynomial.coeff_zero_eq_eval_zero] using hV
    · simp [f, substitute, hj]
  simpa [f, ← Polynomial.coeff_zero_eq_eval_zero] using DFunLike.congr_fun h F

private theorem quotient_coeff_eq {N d : ℕ} (hd : d < N) {f g : K[X]}
    (h : Ideal.Quotient.mk (Ideal.span ({X ^ N} : Set K[X])) f =
      Ideal.Quotient.mk (Ideal.span ({X ^ N} : Set K[X])) g) : f.coeff d = g.coeff d := by
  have hz : Ideal.Quotient.mk (Ideal.span ({X ^ N} : Set K[X])) (f - g) = 0 := by
    rw [map_sub, h, sub_self]
  have hc := (Polynomial.X_pow_dvd_iff.mp ((Ideal.Quotient.eq_zero_iff_dvd _ _).mp hz)) d hd
  exact sub_eq_zero.mp (by simpa using hc)

private theorem quotient_substitute_congr (x : σ → K) (v : σ) (F : MvPolynomial σ k)
    {N : ℕ} {V W : K[X]} (hvw : X ^ N ∣ V - W) :
    Ideal.Quotient.mk (Ideal.span ({X ^ N} : Set K[X])) (substitute x v V F) =
      Ideal.Quotient.mk (Ideal.span ({X ^ N} : Set K[X])) (substitute x v W F) := by
  let q := Ideal.Quotient.mkₐ k (Ideal.span ({X ^ N} : Set K[X]))
  have h : q V = q W := sub_eq_zero.mp (by
    rw [← map_sub]
    exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr hvw)
  have hh : q.comp (substitute x v V) = q.comp (substitute x v W) := by
    ext j
    by_cases hj : j = v <;> simp [substitute, hj, h]
  exact DFunLike.congr_fun hh F

theorem triangularStep : TriangularStep.{u,w} := by
  intro k K _ _ _ σ _ F x v V n a hV hn
  let q := Ideal.Quotient.mkₐ k (Ideal.span ({X ^ (n + 1)} : Set K[X]))
  let δ := q (Polynomial.monomial n a)
  have hδ : δ * δ = 0 := by
    dsimp [δ]
    rw [← map_mul, Polynomial.monomial_mul_monomial]
    apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega : n + 1 ≤ n + n)) _
  let y : σ → Truncated K (n + 1) :=
    fun j => q (if j = v then V else Polynomial.C (x j) + X)
  have hbase : q.comp (substitute x v V) = MvPolynomial.aeval y := by
    ext j
    simp [substitute, y]
  have hplus : q.comp (substitute x v (V + Polynomial.monomial n a)) =
      MvPolynomial.aeval (fun j => if j = v then y j + δ else y j) := by
    ext j
    by_cases hj : j = v <;> simp [substitute, y, δ, hj]
  let G := substitute x v V (MvPolynomial.pderiv v F)
  let D := MvPolynomial.aeval x (MvPolynomial.pderiv v F)
  have hG : X ∣ G - Polynomial.C D := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub]
    change ((substitute x v V (MvPolynomial.pderiv v F)).coeff 0) - _ = 0
    rw [eval_zero_substitute x v V hV, Polynomial.coeff_C_zero, sub_self]
  have hprod : q G * δ = q (Polynomial.monomial n (D * a)) := by
    have hz : q ((G - Polynomial.C D) * Polynomial.monomial n a) = 0 := by
      apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
      rw [pow_succ', ← Polynomial.C_mul_X_pow_eq_monomial]
      exact mul_dvd_mul hG (by rw [mul_comm]; exact dvd_mul_right _ _)
    rw [map_mul, map_sub, sub_mul, sub_eq_zero] at hz
    change q G * q (Polynomial.monomial n a) = _
    rw [hz, ← map_mul, Polynomial.C_mul_monomial]
  change (q.comp (substitute x v (V + Polynomial.monomial n a))) F =
    q (substitute x v V F + Polynomial.monomial n (D * a))
  rw [hplus, squareZeroSubstitution y v δ hδ F, ← hbase, map_add]
  exact congrArg (q (substitute x v V F) + ·) hprod


private theorem isSolution (F : MvPolynomial σ k) (x : σ → K) (v : σ)
    (hF : MvPolynomial.aeval x F = 0)
    (hD : MvPolynomial.aeval x (MvPolynomial.pderiv v F) ≠ 0) (N : ℕ) :
    (∀ d ≥ N, (solution F x v N).coeff d = 0) ∧
    (0 < N → (solution F x v N).coeff 0 = x v) ∧
    X ^ N ∣ substitute x v (solution F x v N) F := by
  match N with
  | 0 => simp [solution]
  | 1 =>
    refine ⟨fun d hd => Polynomial.coeff_C_of_ne_zero (by omega), by simp [solution], ?_⟩
    rw [pow_one, Polynomial.X_dvd_iff]
    exact (eval_zero_substitute x v _ (by simp [solution]) F).trans hF
  | n + 2 =>
    obtain ⟨hdeg, hconst, hvanish⟩ := isSolution F x v hF hD (n + 1)
    let V := solution F x v (n + 1)
    let D := MvPolynomial.aeval x (MvPolynomial.pderiv v F)
    let a := -(substitute x v V F).coeff (n + 1) / D
    change (∀ d ≥ n + 2, (V + Polynomial.monomial (n + 1) a).coeff d = 0) ∧
      (0 < n + 2 → (V + Polynomial.monomial (n + 1) a).coeff 0 = x v) ∧ _
    refine ⟨fun d hd => ?_, fun _ => ?_, ?_⟩
    · simp [Polynomial.coeff_monomial, show n + 1 ≠ d by omega]
      exact hdeg d (by omega)
    · simp [hconst (Nat.succ_pos _), Polynomial.coeff_monomial, V]
    · apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mp
      change Ideal.Quotient.mk _ (substitute x v (V + Polynomial.monomial (n + 1) a) F) = 0
      rw [triangularStep F x v V (n + 1) a (hconst (Nat.succ_pos _)) (Nat.succ_pos _)]
      apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
      rw [Polynomial.X_pow_dvd_iff] at hvanish ⊢
      intro j hj
      by_cases he : j = n + 1
      · subst j
        have ha : D * a = -(substitute x v V F).coeff (n + 1) := by
          dsimp [a]
          field_simp [show D ≠ 0 from hD]
        simp only [Polynomial.coeff_add, Polynomial.coeff_monomial, ite_true]
        change (substitute x v V F).coeff (n + 1) + D * a = 0
        rw [ha, add_neg_cancel]
      · simp [Polynomial.coeff_monomial, Ne.symm he]
        exact hvanish j (by omega)

theorem solution_spec : SolutionSpec.{u,w} := by
  intro k K _ _ _ σ _ F x v hF hD N
  dsimp only
  have hsol := isSolution F x v hF hD N
  refine ⟨hsol, ⟨solution F x v N, hsol, ?_⟩⟩
  rintro V ⟨hVdeg, hVconst, hVeq⟩
  let W := solution F x v N
  obtain ⟨hWdeg, hWconst, hWeq⟩ := hsol
  change V = W
  ext d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d < N
    · by_cases hz : d = 0
      · subst d
        exact (hVconst hd).trans (hWconst hd).symm
      · let a := V.coeff d - W.coeff d
        have hcongr : X ^ (d + 1) ∣ V - (W + Polynomial.monomial d a) := by
          rw [Polynomial.X_pow_dvd_iff]
          intro j hj
          by_cases h : j = d
          · subst j
            simp [a]
          · simp [Polynomial.coeff_monomial, Ne.symm h, ih j (by omega)]
        have hstep := (quotient_substitute_congr x v F hcongr).trans
          (triangularStep F x v W d a (hWconst (by omega)) (by omega))
        have hcancel := quotient_coeff_eq (Nat.lt_succ_self d) hstep
        rw [Polynomial.X_pow_dvd_iff] at hVeq hWeq
        change ((substitute x v V F).coeff d) = _ at hcancel
        rw [hVeq d hd, Polynomial.coeff_add, show (substitute x v W F).coeff d = 0 from
          hWeq d hd, Polynomial.coeff_monomial, ite_eq_left rfl, zero_add] at hcancel
        exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel.symm).resolve_left hD)
    · rw [hVdeg d (by omega), hWdeg d (by omega)]

end Polynomial

section ExactArithmetic

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {σ : Type w} [DecidableEq σ]

omit [DecidableEq σ] in
private theorem expression_coefficient (f : Expression k σ) (y : σ → K[X]) (d : ℕ) :
    f.coefficient (fun j n => (y j).coeff n) d =
      (MvPolynomial.aeval y f.polynomial).coeff d := by
  induction f generalizing d with
  | scalar a =>
    simp [Expression.coefficient, Expression.polynomial,
      Polynomial.coeff_C]
  | var j => simp [Expression.coefficient, Expression.polynomial]
  | add f g hf hg =>
    simp [Expression.coefficient, Expression.polynomial, hf, hg]
  | mul f g hf hg =>
    simp [Expression.coefficient, Expression.polynomial, hf, hg, Polynomial.coeff_mul]

private theorem expression_differentiate (f : Expression k σ) (v : σ) :
    (f.differentiate v).polynomial = MvPolynomial.pderiv v f.polynomial := by
  induction f with
  | scalar a => simp [Expression.differentiate, Expression.polynomial]
  | var j =>
    by_cases hj : j = v
    · subst j
      simp [Expression.differentiate, Expression.polynomial]
    · simp [Expression.differentiate, Expression.polynomial, hj, MvPolynomial.pderiv_X_of_ne hj]
  | add f g hf hg => simp [Expression.differentiate, Expression.polynomial, hf, hg]
  | mul f g hf hg =>
    simp [Expression.differentiate, Expression.polynomial, hf, hg,
      Derivation.leibniz, smul_eq_mul, mul_comm]

private theorem expression_substitute (f : Expression k σ) (x : σ → K)
    (v : σ) (V : K[X]) (d : ℕ) :
    f.coefficient (Expression.chartCoefficients x v V.coeff) d =
      (substitute x v V f.polynomial).coeff d := by
  let y := fun j => if j = v then V else Polynomial.C (x j) + Polynomial.X
  have h : Expression.chartCoefficients x v V.coeff = fun j n => (y j).coeff n := by
    funext j n
    by_cases hj : j = v
    · simp [Expression.chartCoefficients, y, hj]
    · simp only [Expression.chartCoefficients, y, hj, ite_false, Polynomial.coeff_add,
        Polynomial.coeff_X, Polynomial.coeff_C]
      rcases n with _ | _ | n <;> simp
  rw [h]
  exact expression_coefficient f y d

private theorem expression_derivative_value (F : Expression k σ) (x : σ → K) (v : σ) :
    (F.differentiate v).coefficient (fun j d => if d = 0 then x j else 0) 0 =
      MvPolynomial.aeval x (MvPolynomial.pderiv v F.polynomial) := by
  have h : (fun j d => if d = 0 then x j else 0) =
      fun j d => (Polynomial.C (x j)).coeff d := by
    funext j d
    simp [Polynomial.coeff_C]
  rw [h, expression_coefficient, expression_differentiate]
  have hc := MvPolynomial.comp_aeval_apply x (Polynomial.CAlgHom : K →ₐ[k] K[X])
    (MvPolynomial.pderiv v F.polynomial)
  change Polynomial.C _ = (MvPolynomial.aeval (fun j => Polynomial.C (x j))) _ at hc
  rw [← hc]
  exact Polynomial.coeff_C_zero

private theorem expression_solution (F : Expression k σ) (x : σ → K) (v : σ) (N : ℕ) :
    Expression.solutionCoefficients F x v N = (solution F.polynomial x v N).coeff := by
  match N with
  | 0 => funext j; simp [Expression.solutionCoefficients, solution]
  | 1 => funext j; simp [Expression.solutionCoefficients, solution, Polynomial.coeff_C]
  | n + 2 =>
    have ih := expression_solution F x v (n + 1)
    funext j
    simp only [Expression.solutionCoefficients, solution, Polynomial.coeff_add,
      Polynomial.coeff_monomial, ih, expression_substitute, expression_derivative_value]
    by_cases hj : j = n + 1
    · subst j
      rw [ite_eq_left rfl, ite_eq_left rfl, neg_div, sub_eq_add_neg]
    · rw [ite_eq_right hj, ite_eq_right (Ne.symm hj), add_zero]

theorem exactArithmetic : ExactArithmetic.{u,w} := by
  refine ⟨?_, ?_⟩
  · intro k _ σ f
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨.scalar a, rfl⟩
    | add f g hf hg =>
      obtain ⟨p, rfl⟩ := hf
      obtain ⟨q, rfl⟩ := hg
      exact ⟨.add p q, rfl⟩
    | mul_X f j hf =>
      obtain ⟨p, rfl⟩ := hf
      exact ⟨.mul p (.var j), rfl⟩
  · intro k K _ _ _ σ _ F f x v N d
    rw [expression_solution, expression_substitute]

end ExactArithmetic

section Truncation

open Polynomial (constantCoeff C)
open IsLocalRing (maximalIdeal residue)

variable {K : Type u} [Field K]

private abbrev truncConstant {N : ℕ} (hN : 0 < N) : Truncated K N →+* K :=
  constantTerm hN

private theorem truncConstant_mk {N : ℕ} (hN : 0 < N) (p : K[X]) :
    truncConstant hN (Ideal.Quotient.mk _ p) = p.coeff 0 := rfl

private abbrev parameter (K : Type u) [Field K] (N : ℕ) : Truncated K N :=
  Ideal.Quotient.mk _ X

private theorem parameter_pow {N : ℕ} : parameter K N ^ N = 0 := by
  rw [parameter, ← map_pow, Ideal.Quotient.eq_zero_iff_dvd]

private theorem dvd_parameter {N : ℕ} (hN : 0 < N) {p : Truncated K N}
    (hp : truncConstant hN p = 0) : parameter K N ∣ p := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  rw [truncConstant_mk, ← Polynomial.X_dvd_iff] at hp
  exact map_dvd (Ideal.Quotient.mk _) hp

private theorem truncUnit {N : ℕ} (hN : 0 < N) {p : Truncated K N}
    (hp : truncConstant hN p ≠ 0) : IsUnit p := by
  let r := Ideal.Quotient.mk (Ideal.span ({X ^ N} : Set K[X])) (C (truncConstant hN p))
  have hr : IsUnit r := (isUnit_iff_ne_zero.mpr hp).map
    ((Ideal.Quotient.mk (Ideal.span ({X ^ N} : Set K[X]))).comp C)
  obtain ⟨b, hb⟩ := dvd_parameter hN (p := p - r) (by
    rw [map_sub, show truncConstant hN r = truncConstant hN p by simp [r, truncConstant_mk],
      sub_self])
  rw [show p = (p - r) + r by ring, hb]
  exact IsNilpotent.isUnit_add_right_of_commute
    (show IsNilpotent (parameter K N * b) from ⟨N, by rw [mul_pow, parameter_pow, zero_mul]⟩)
    hr (Commute.all _ _)

private theorem parameter_pow_ne_zero {N j : ℕ} (hj : j < N) :
    parameter K N ^ j ≠ 0 := by
  intro h
  have hh : Ideal.Quotient.mk (Ideal.span ({X ^ N} : Set K[X])) (X ^ j) =
      Ideal.Quotient.mk _ (0 : K[X]) := by rw [map_pow, map_zero]; exact h
  have hc := quotient_coeff_eq hj hh
  simp at hc

variable {A : Type u} [CommRing A] [IsLocalRing A]

omit [IsLocalRing A] in
/-- Successively lift residues and divide the remainder by the image of pi.
The last remainder vanishes because the parameter is nilpotent. -/
private theorem truncSurj {N : ℕ} (hN : 0 < N) (f : A →+* Truncated K N)
    (hf : Function.Surjective ((truncConstant hN).comp f)) {π : A}
    (hπ : ∃ w : (Truncated K N)ˣ, f π = parameter K N * w) : Function.Surjective f := by
  obtain ⟨w, hw⟩ := hπ
  have hstep (j : ℕ) (b : Truncated K N) : ∃ a c, b = f a + (f π)^j * c := by
    induction j generalizing b with
    | zero => exact ⟨0, b, by simp⟩
    | succ j ih =>
      obtain ⟨a, ha⟩ := hf (truncConstant hN b)
      obtain ⟨c, hc⟩ := dvd_parameter hN (p := b - f a) (by
        rw [map_sub, show truncConstant hN (f a) = truncConstant hN b from ha, sub_self])
      obtain ⟨a', c', hc'⟩ := ih (↑(w⁻¹) * c)
      refine ⟨a + π * a', c', ?_⟩
      have hb : b = f a + f π * (↑(w⁻¹) * c) := by
        rw [hw, mul_assoc, ← mul_assoc (↑w : Truncated K N), Units.mul_inv, one_mul]
        linear_combination hc
      rw [hb, hc', map_add, map_mul, pow_succ]
      ring
  intro b
  obtain ⟨a, c, hc⟩ := hstep N b
  exact ⟨a, by simpa [hw, mul_pow, parameter_pow] using hc.symm⟩

set_option linter.overlappingInstances false in
private theorem truncDvrIso [IsDomain A] [IsDiscreteValuationRing A] {N : ℕ}
    (hN : 1 < N) (f : A →+* Truncated (IsLocalRing.ResidueField A) N)
    (hf : (truncConstant (by omega : 0 < N)).comp f = residue A)
    {π : A} (hπ : ∃ w : (Truncated (IsLocalRing.ResidueField A) N)ˣ,
      f π = parameter (IsLocalRing.ResidueField A) N * (w : Truncated (IsLocalRing.ResidueField A) N)) :
    ∃ e : (A ⧸ maximalIdeal A ^ N) ≃+* Truncated (IsLocalRing.ResidueField A) N,
      e.toRingHom.comp (Ideal.Quotient.mk _) = f := by
  obtain ⟨w, hw⟩ := hπ
  have hres (a : A) : truncConstant (by omega : 0 < N) (f a) = residue A a :=
    DFunLike.congr_fun hf a
  have hπm : π ∈ maximalIdeal A := by
    rw [← IsLocalRing.ker_residue, RingHom.mem_ker, ← hres, hw, map_mul, truncConstant_mk]
    simp
  obtain ⟨ρ, hρ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hρm := hρ.maximalIdeal_eq
  have hρr : residue A ρ = 0 := by
    apply RingHom.mem_ker.mp
    rw [IsLocalRing.ker_residue, hρm]
    exact Ideal.subset_span (Set.mem_singleton ρ)
  obtain ⟨b, hb⟩ := dvd_parameter (by omega : 0 < N) ((hres ρ).trans hρr)
  have hπirr : Irreducible π := by
    apply (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mpr
    rw [hρm] at hπm ⊢
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hπm
    have hcu : IsUnit c := by
      by_contra hn
      have hcm : c ∈ maximalIdeal A := hn
      rw [hρm, Ideal.mem_span_singleton] at hcm
      obtain ⟨d, hd⟩ := hcm
      have hbad := hw
      rw [hc, hd, map_mul, map_mul, hb] at hbad
      obtain ⟨b', hb'⟩ := Ideal.Quotient.mk_surjective b
      obtain ⟨d', hd'⟩ := Ideal.Quotient.mk_surjective (f d)
      obtain ⟨w', hw'⟩ := Ideal.Quotient.mk_surjective (w : Truncated (IsLocalRing.ResidueField A) N)
      rw [← hb', ← hd', ← hw'] at hbad
      simp only [parameter, ← map_mul] at hbad
      have he := quotient_coeff_eq hN hbad
      have hzero : ((X * b') * (X * b' * d')).coeff 1 = 0 := by
        rw [show (X * b') * (X * b' * d') = X ^ 2 * (b' * b' * d') by ring]
        exact (Polynomial.X_pow_dvd_iff.mp (dvd_mul_right _ _)) 1 (by decide)
      rw [hzero, show X * w' = w' * X by ring, Polynomial.coeff_mul_X] at he
      have hunit := w.isUnit.map (truncConstant (K := IsLocalRing.ResidueField A) (by omega : 0 < N))
      rw [← hw', truncConstant_mk, ← he] at hunit
      exact not_isUnit_zero hunit
    exact Ideal.span_singleton_eq_span_singleton.mpr ⟨hcu.unit, by simp [hc]⟩
  have hker : RingHom.ker f = maximalIdeal A ^ N := by
    ext a
    rw [hπirr.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton, RingHom.mem_ker]
    constructor
    · intro ha
      by_cases hz : a = 0
      · simp [hz]
      obtain ⟨j, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz hπirr
      have hj : N ≤ j := by
        by_contra! hj
        have hz' := ha
        rw [hu, map_mul, map_pow, hw, mul_pow, ← mul_assoc, mul_comm (f ↑u)] at hz'
        have hh : IsUnit (f ↑u * (↑w : Truncated _ N)^j) :=
          (u.isUnit.map f).mul (w.isUnit.pow j)
        exact parameter_pow_ne_zero hj (hh.mul_left_eq_zero.mp (by simpa only [mul_assoc] using hz'))
      rw [hu, mul_comm]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ hj) _
    · rintro ⟨b, rfl⟩
      rw [map_mul, map_pow, hw, mul_pow, parameter_pow, zero_mul, zero_mul]
  have hsurj : Function.Surjective f := truncSurj (by omega) f
    (by rw [hf]; exact Ideal.Quotient.mk_surjective) ⟨w, hw⟩
  let e := RingHom.quotientKerEquivOfSurjective hsurj
  refine ⟨(Ideal.quotEquivOfEq hker.symm).trans e, ?_⟩
  ext a
  rfl

end Truncation

section Curve

open Specs.JointGeometry.PlaneCurve Specs.JointGeometry.PlaneCurveCharts
open Specs.SchemeFoundations.ProjectiveDehomogenization (Coordinates dehomogenize)
open Polynomial (C)
open IsLocalRing (residue)

private theorem otherVariable (i : Fin 3) (v : Indices i) : ∃ j : Indices i, j ≠ v := by
  have hc : Fintype.card (Indices i) = 2 := by
    change Fintype.card {j : Fin 3 // ¬j = i} = 2
    rw [Fintype.card_subtype_compl (fun j : Fin 3 => j = i), Fintype.card_subtype_eq,
      Fintype.card_fin]
  letI : Nontrivial (Indices i) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact exists_ne v

private def truncOneEquiv (K : Type u) [Field K] : Truncated K 1 ≃+* K := by
  apply RingEquiv.ofBijective (truncConstant (by decide : 0 < 1))
  refine ⟨(RingHom.injective_iff_ker_eq_bot _).mpr ?_, ?_⟩
  · apply le_antisymm _ bot_le
    intro p hp
    change p = 0
    obtain ⟨b, hb⟩ := dvd_parameter (by decide : 0 < 1) (RingHom.mem_ker.mp hp)
    rw [hb, show parameter K 1 = 0 by simpa only [pow_one] using
      (parameter_pow (K := K) (N := 1)), zero_mul]
  · intro a
    exact ⟨Ideal.Quotient.mk _ (C a), Polynomial.coeff_C_zero⟩

private theorem translatedMinpoly {k L : Type u} [Field k] [Field L] [Algebra k L]
    [Algebra.IsSeparable k L] (a : L) (N : ℕ) (hN : 0 < N) :
    ∃ w : (Truncated L N)ˣ,
      Ideal.Quotient.mk _ (Polynomial.aeval (C a + X) (minpoly k a)) =
        parameter L N * (w : Truncated L N) := by
  let p := minpoly k a
  let T := Polynomial.taylor a (p.map (algebraMap k L))
  have hT : Polynomial.aeval (C a + X) p = T := by
    dsimp [T]
    rw [Polynomial.taylor_apply, add_comm X]
    change Polynomial.eval₂ (algebraMap k L[X]) (C a + X) p =
      Polynomial.eval₂ C (C a + X) (p.map (algebraMap k L))
    rw [Polynomial.eval₂_map]
    rfl
  have h0 : T.coeff 0 = 0 := by
    rw [Polynomial.taylor_coeff_zero, Polynomial.eval_map]
    exact minpoly.aeval k a
  have h1 : T.coeff 1 ≠ 0 := by
    rw [Polynomial.taylor_coeff_one, Polynomial.derivative_map, Polynomial.eval_map]
    exact (Algebra.IsSeparable.isSeparable k a).aeval_derivative_ne_zero (minpoly.aeval k a)
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr h0
  have hq0 : q.coeff 0 ≠ 0 := by
    rw [hq, mul_comm, Polynomial.coeff_mul_X] at h1
    exact h1
  let m := Ideal.Quotient.mk (Ideal.span ({X ^ N} : Set L[X]))
  let hu : IsUnit (m q) := truncUnit hN (by rwa [truncConstant_mk])
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec, hT, hq, map_mul]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem residueJet : ResidueJet.{u} := by
  classical
  intro k _ D hs hg P i hi
  dsimp only
  intro hsep
  let S := scheme D
  let U := standardOpen D i
  let A := localRing D P
  let L := residueField D P
  letI : Algebra k L := (residueScalars D P).toAlgebra
  letI : Algebra.IsSeparable k L := hsep
  let x := fun j : Indices i => evaluation D P i hi (MvPolynomial.X j)
  let G := (S.presheaf.germ U P.val hi).hom
  let a := (JointGeometry.PlaneCurveCharts.chartCover D).1 i
  let q := a.primeIdealOf ⟨P.val, hi⟩
  obtain ⟨c, hc, _⟩ := JointGeometry.PlaneCurveCharts.chartPresentation D i
  obtain ⟨_, _, hx, heq⟩ := JointGeometry.PlaneCurveCharts.closedPointCoordinates D P i hi
  change (MvPolynomial.aeval x).toRingHom = evaluation D P i hi at hx
  have heval (p : Coordinates k i) :
      MvPolynomial.aeval x p = residue A (G (chartPolynomials D i p)) :=
    DFunLike.congr_fun hx p
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv⟩ := ((JointGeometry.PlaneCurveCharts.chartSmooth D).mp hs) i
      (PrimeSpectrum.comap c.toRingHom q)
    refine ⟨v, fun hz => hv ?_⟩
    change c (Ideal.Quotient.mk _ (MvPolynomial.pderiv v (equation D i))) ∈ q.asIdeal
    rw [show q = Spec.map (S.presheaf.germ U P.val hi) (IsLocalRing.closedPoint A) from
      a.primeIdealOf_eq_map_closedPoint ⟨P.val, hi⟩]
    change G (c (Ideal.Quotient.mk _ (MvPolynomial.pderiv v (equation D i)))) ∈ IsLocalRing.maximalIdeal A
    rw [← IsLocalRing.ker_residue, RingHom.mem_ker]
    have hc' := DFunLike.congr_fun hc (MvPolynomial.pderiv v (equation D i))
    change c (Ideal.Quotient.mk _ _) = _ at hc'
    rw [hc', ← heval]
    exact hz
  · intro v hv N
    by_cases hN : N = 0
    · subst N
      letI : Subsingleton (Jet D P 0) := Ideal.Quotient.subsingleton_iff.mpr (by simp)
      letI : Subsingleton (Truncated L 0) := Ideal.Quotient.subsingleton_iff.mpr (by simp)
      letI : Unique (Jet D P 0) := uniqueOfSubsingleton 0
      letI : Unique (Truncated L 0) := uniqueOfSubsingleton 0
      exact ⟨RingEquiv.ofUnique, fun hn => (Nat.lt_irrefl 0 hn).elim,
        fun _ => Subsingleton.elim _ _⟩
    have hn : 0 < N := Nat.pos_of_ne_zero hN
    let m := Ideal.Quotient.mk (Ideal.span ({X ^ N} : Set L[X]))
    let V : L[X] := solution (equation D i) x v N
    have hF : MvPolynomial.aeval x (equation D i) = 0 := by
      rw [show MvPolynomial.aeval x (equation D i) = evaluation D P i hi (equation D i) from
        DFunLike.congr_fun hx _]
      exact heq
    obtain ⟨_, hconst, hsolve⟩ := isSolution (equation D i) x v hF hv N
    let T : Coordinates k i →+* Truncated L N := m.comp (substitute x v V).toRingHom
    let qT : ChartRing D i →+* Truncated L N :=
      Ideal.Quotient.lift _ T (by
        change Ideal.span {equation D i} ≤ RingHom.ker T
        rw [Ideal.span_le, Set.singleton_subset_iff]
        exact (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr hsolve)
    let H := qT.comp c.symm.toRingHom
    have hH (p : Coordinates k i) : H (chartPolynomials D i p) = T p := by
      have hc' : c (Ideal.Quotient.mk _ p) = chartPolynomials D i p := DFunLike.congr_fun hc p
      rw [← hc']
      simp [H, qT]
    have hsurj : Function.Surjective (chartPolynomials D i) := by
      intro b
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (c.symm b)
      exact ⟨p, (DFunLike.congr_fun hc p).symm.trans (by change c _ = b; rw [hp, c.apply_symm_apply])⟩
    have hreduce : (truncConstant hn).comp H = (residue A).comp G := by
      ext b
      obtain ⟨p, rfl⟩ := hsurj b
      change truncConstant hn (H (chartPolynomials D i p)) = residue A (G (chartPolynomials D i p))
      rw [hH, ← heval]
      exact eval_zero_substitute x v V (hconst hn) p
    letI : Algebra Γ(S, U) A := G.toAlgebra
    letI : IsLocalization.AtPrime A q.asIdeal := a.isLocalization_stalk ⟨P.val, hi⟩
    have hunit (b : q.asIdeal.primeCompl) : IsUnit (H b) := by
      obtain ⟨b, hb⟩ := b
      apply truncUnit hn
      rw [show truncConstant hn (H b) = residue A (G b) from DFunLike.congr_fun hreduce b]
      intro hz
      apply hb
      rw [show q = Spec.map (S.presheaf.germ U P.val hi) (IsLocalRing.closedPoint A) from
        a.primeIdealOf_eq_map_closedPoint ⟨P.val, hi⟩]
      change G b ∈ IsLocalRing.maximalIdeal A
      rw [← IsLocalRing.ker_residue, RingHom.mem_ker]
      exact hz
    let f : A →+* Truncated L N := IsLocalization.lift (M := q.asIdeal.primeCompl) hunit
    have hf : f.comp G = H := IsLocalization.lift_comp hunit
    have hred : (truncConstant hn).comp f = residue A := by
      apply IsLocalization.ringHom_ext q.asIdeal.primeCompl
      change ((truncConstant hn).comp f).comp G = (residue A).comp G
      rw [RingHom.comp_assoc, hf, hreduce]
    have hiso : ∃ e : Jet D P N ≃+* Truncated L N,
        e.toRingHom.comp (Ideal.Quotient.mk _) = f := by
      rcases eq_or_lt_of_le (show 1 ≤ N by omega) with h1 | h2
      · subst N
        let e : (A ⧸ IsLocalRing.maximalIdeal A ^ 1) ≃+* Truncated L 1 :=
          (Ideal.quotEquivOfEq (pow_one _)).trans (truncOneEquiv L).symm
        refine ⟨e, ?_⟩
        ext b
        apply (truncOneEquiv L).injective
        change (truncOneEquiv L) ((truncOneEquiv L).symm (residue A b)) =
          truncConstant (by decide : 0 < 1) (f b)
        exact ((truncOneEquiv L).apply_symm_apply _).trans (DFunLike.congr_fun hred b).symm
      · obtain ⟨j, hj⟩ := otherVariable i v
        let p := Polynomial.aeval (MvPolynomial.X j : Coordinates k i) (minpoly k (x j))
        have hT : substitute x v V p = Polynomial.aeval (C (x j) + X) (minpoly k (x j)) := by
          rw [← Polynomial.aeval_algHom_apply (substitute x v V)]
          simp [substitute, hj]
        obtain ⟨w, hw⟩ := translatedMinpoly (k := k) (x j) N hn
        have hp : f (G (chartPolynomials D i p)) = parameter L N * (w : Truncated L N) := by
          rw [show f (G (chartPolynomials D i p)) = H (chartPolynomials D i p) from
            DFunLike.congr_fun hf _, hH]
          change m (substitute x v V p) = _
          rwa [hT]
        obtain ⟨hdom, hdvr⟩ := JointGeometry.PlaneCurveCharts.closedPointDVR D hs hg P
        letI : IsDomain A := hdom
        letI : IsDiscreteValuationRing A := hdvr
        exact truncDvrIso h2 f hred ⟨w, hp⟩
    obtain ⟨e, he⟩ := hiso
    refine ⟨e, ?_, ?_⟩
    · intro h
      apply RingHom.ext
      intro b
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      change truncConstant hn (e (Ideal.Quotient.mk _ a)) = residue A a
      exact (congrArg (truncConstant hn) (DFunLike.congr_fun he a)).trans
        (DFunLike.congr_fun hred a)
    · intro p
      change (e.toRingHom.comp (Ideal.Quotient.mk _)) (G (chartPolynomials D i p)) = T p
      rw [he]
      exact (DFunLike.congr_fun hf _).trans (hH p)

theorem chartJetRepresentative : ChartJetRepresentative.{u} := by
  intro k _ D M m P i hU hi N s
  obtain ⟨c, hc, _⟩ := JointGeometry.PlaneCurveCharts.chartPresentation D i
  let r := (scheme D).presheaf.map (CategoryTheory.eqToHom hU).op
  have hr : Function.Surjective r :=
    (CategoryTheory.ConcreteCategory.bijective_of_isIso r).2
  obtain ⟨b, hb⟩ := hr (chartCoefficient D M m i s)
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (c.symm b)
  have hc' : chartPolynomials D i p = b :=
    (DFunLike.congr_fun hc p).symm.trans (by change c _ = b; rw [hp, c.apply_symm_apply])
  have hcoeff : r (chartPolynomials D i p) = chartCoefficient D M m i s :=
    hc' ▸ hb
  refine ⟨p, hcoeff, ?_⟩
  unfold polynomialJet localJet
  change Ideal.Quotient.mk _ ((scheme D).presheaf.germ _ _ (hU ▸ hi) (chartPolynomials D i p)) =
    Ideal.Quotient.mk _ ((scheme D).presheaf.germ _ _ hi (chartCoefficient D M m i s))
  rw [← hcoeff]
  exact congrArg (Ideal.Quotient.mk _) ((scheme D).presheaf.germ_res_apply
    (CategoryTheory.eqToHom hU) P.val hi (chartPolynomials D i p)).symm

end Curve

section Extension

open Specs.JointGeometry.PlaneCurve Specs.JointGeometry.PlaneCurveCharts
open Specs.SchemeFoundations.ProjectiveDehomogenization (Coordinates dehomogenize)
open Polynomial (C)

private theorem substitute_map {k L K : Type u} [Field k] [Field L] [Field K]
    [Algebra k L] [Algebra k K] (ι : L →ₐ[k] K)
    {σ : Type w} [DecidableEq σ] (x : σ → L) (v : σ) (V : L[X]) (p : MvPolynomial σ k) :
    (substitute x v V p).map ι.toRingHom =
      substitute (ι ∘ x) v (V.map ι.toRingHom) p := by
  have h : (Polynomial.mapAlgHom ι).comp (substitute x v V) =
      substitute (ι ∘ x) v (V.map ι.toRingHom) := by
    ext j
    by_cases hj : j = v <;> simp [substitute, hj]
  exact DFunLike.congr_fun h p

private theorem solution_map {k L K : Type u} [Field k] [Field L] [Field K]
    [Algebra k L] [Algebra k K] (ι : L →ₐ[k] K)
    {σ : Type w} [DecidableEq σ] (x : σ → L) (v : σ) (F : MvPolynomial σ k) (N : ℕ) :
    (solution F x v N).map ι.toRingHom = solution F (ι ∘ x) v N := by
  match N with
  | 0 => simp [solution]
  | 1 => simp [solution]
  | n + 2 =>
    have ih := solution_map ι x v F (n + 1)
    have hD := MvPolynomial.comp_aeval_apply x ι (MvPolynomial.pderiv v F)
    simp only [solution, Polynomial.map_add, Polynomial.map_monomial, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, map_div₀, map_neg, hD]
    rw [show ι ((substitute x v (solution F x v (n + 1)) F).coeff (n + 1)) =
      ((substitute x v (solution F x v (n + 1)) F).map ι.toRingHom).coeff (n + 1) from
        (Polynomial.coeff_map _ _).symm, substitute_map, ih]
    exact congrArg (fun p : K[X] => p + _) ih

variable {L K : Type u} [Field L] [Field K] [Algebra L K]

private def truncMap (N : ℕ) : Truncated L N →ₐ[L] Truncated K N :=
  Ideal.quotientMapₐ _ (Polynomial.mapAlg L K) (by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change (Polynomial.mapAlg L K) (X ^ N) ∈ Ideal.span ({X ^ N} : Set K[X])
    rw [map_pow, Polynomial.mapAlg_eq_map, Polynomial.map_X]
    exact Ideal.subset_span (Set.mem_singleton _))

private theorem truncMap_mk (N : ℕ) (p : L[X]) :
    truncMap (K := K) N (Ideal.Quotient.mk _ p) =
      Ideal.Quotient.mk _ (p.map (algebraMap L K)) := rfl

private theorem truncMap_injective (N : ℕ) :
    Function.Injective (truncMap (L := L) (K := K) N) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [truncMap_mk, Ideal.Quotient.eq_zero_iff_dvd, Polynomial.X_pow_dvd_iff] at ha
  apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr
  rw [Polynomial.X_pow_dvd_iff]
  intro j hj
  have h := ha j hj
  rwa [Polynomial.coeff_map, map_eq_zero] at h

private def truncTensorEquiv (N : ℕ) : K ⊗[L] Truncated L N ≃ₐ[K] Truncated K N := by
  let f := AlgHom.liftEquiv L K (Truncated L N) (Truncated K N) (truncMap N)
  let t : K ⊗[L] Truncated L N := 1 ⊗ₜ[L] parameter L N
  have ht : t ^ N = 0 := by
    change (Algebra.TensorProduct.includeRight (parameter L N) : K ⊗[L] Truncated L N) ^ N = 0
    rw [← map_pow, parameter_pow, map_zero]
  let g := Ideal.Quotient.liftₐ (Ideal.span ({X ^ N} : Set K[X])) (Polynomial.aeval (R := K) t) (by
    change Ideal.span ({X ^ N} : Set K[X]) ≤ RingHom.ker (Polynomial.aeval t).toRingHom
    rw [Ideal.span_le, Set.singleton_subset_iff]
    change Polynomial.aeval (R := K) t ((X : K[X]) ^ N) = 0
    calc
      _ = (Polynomial.aeval (R := K) t (X : K[X])) ^ N :=
        (Polynomial.aeval (R := K) t).map_pow _ _
      _ = 0 := by rw [Polynomial.aeval_X, ht])
  have hf : f t = parameter K N := by
    change f (1 ⊗ₜ[L] Ideal.Quotient.mk _ X) = _
    simp [f, truncMap_mk]
  have hg : g (parameter K N) = t := by
    change Polynomial.aeval t X = t
    simp
  refine AlgEquiv.ofAlgHom f g ?_ ?_
  · apply AlgHom.ext
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    have h : (f.comp g).comp (Ideal.Quotient.mkₐ K _) = Ideal.Quotient.mkₐ K _ := by
      apply Polynomial.algHom_ext
      change f (g (parameter K N)) = parameter K N
      rw [hg, hf]
    exact DFunLike.congr_fun h p
  · apply Algebra.TensorProduct.ext_ring
    apply AlgHom.ext
    intro b
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    let J := Ideal.span ({X ^ N} : Set L[X])
    have h : (((g.comp f).restrictScalars L).comp
        (Algebra.TensorProduct.includeRight (R := L) (A := K))).comp (Ideal.Quotient.mkₐ L J) =
        (Algebra.TensorProduct.includeRight (R := L) (A := K)).comp (Ideal.Quotient.mkₐ L J) := by
      apply Polynomial.algHom_ext
      change g (f t) = t
      rw [hf, hg]
    exact DFunLike.congr_fun h p

private theorem truncTensorEquiv_apply_one (N : ℕ) (a : Truncated L N) :
    truncTensorEquiv (K := K) N (1 ⊗ₜ[L] a) = truncMap N a := by
  change AlgHom.liftEquiv L K (Truncated L N) (Truncated K N) (truncMap N) (1 ⊗ₜ[L] a) = _
  simp

set_option maxHeartbeats 800000 in
theorem extensionJet : ExtensionJet.{u} := by
  classical
  intro k _ D hs hg P i hi
  dsimp only
  intro K _ _ _ _ ι
  let L := residueField D P
  letI : Algebra k L := (residueScalars D P).toAlgebra
  letI : Algebra L K := ι.toRingHom.toAlgebra
  intro v hv N
  let x := fun j : Indices i => evaluation D P i hi (MvPolynomial.X j)
  have hsep := Algebra.IsSeparable.of_algHom k K ι
  have hv' : MvPolynomial.aeval x (MvPolynomial.pderiv v (equation D i)) ≠ 0 := by
    intro hz
    apply hv
    rw [← MvPolynomial.comp_aeval_apply x ι, hz, map_zero]
  obtain ⟨e, hre, he⟩ := (residueJet D hs hg P i hi hsep).2 v hv' N
  let s : L →+* Jet D P N := e.symm.toRingHom.comp (algebraMap L (Truncated L N))
  letI : Algebra L (Jet D P N) := s.toAlgebra
  let eL : Jet D P N ≃ₐ[L] Truncated L N :=
    AlgEquiv.ofRingEquiv (f := e) (fun a => e.apply_symm_apply _)
  let E := (Algebra.TensorProduct.congr (AlgEquiv.refl : K ≃ₐ[K] K) eL).trans (truncTensorEquiv N)
  have hE (a : Jet D P N) : E (1 ⊗ₜ[L] a) = truncMap N (e a) := by
    simp only [E, AlgEquiv.trans_apply, Algebra.TensorProduct.congr_apply,
      Algebra.TensorProduct.map_tmul, AlgEquiv.refl_toAlgHom, AlgHom.id_apply]
    exact truncTensorEquiv_apply_one N (e a)
  have hcal (p : Coordinates k i) :
      E (1 ⊗ₜ[L] polynomialJet D P i hi N p) =
        Ideal.Quotient.mk _ (substitute (ι ∘ x) v (solution (equation D i) (ι ∘ x) v N) p) := by
    rw [hE, he, truncMap_mk]
    change Ideal.Quotient.mk _
      ((substitute x v (solution (equation D i) x v N) p).map ι.toRingHom) = _
    rw [substitute_map, solution_map]
  refine ⟨s, ?_, E, ?_, hcal, fun p => hcal (dehomogenize k i p)⟩
  · intro hN
    apply RingHom.ext
    intro a
    change jetResidue D P N hN (s a) = a
    have ha := DFunLike.congr_fun (hre hN) (s a)
    change constantTerm hN (e (e.symm (algebraMap L (Truncated L N) a))) =
      jetResidue D P N hN (s a) at ha
    rw [RingEquiv.apply_symm_apply] at ha
    exact ha.symm.trans ((truncConstant_mk hN (Polynomial.C a)).trans Polynomial.coeff_C_zero)
  · intro a b hab
    change E (1 ⊗ₜ[L] a) = E (1 ⊗ₜ[L] b) at hab
    rw [hE, hE] at hab
    exact e.injective (truncMap_injective N hab)

end Extension

end JointGeometry.PlaneCurveJets
