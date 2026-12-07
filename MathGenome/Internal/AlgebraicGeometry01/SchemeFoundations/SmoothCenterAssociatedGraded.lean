import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothCenterAssociatedGraded
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.TensorProduct.Maps

noncomputable section

open scoped TensorProduct
open MvPolynomial

namespace SchemeFoundations.SmoothCenterAssociatedGraded

private def reesMonomial {R : Type*} [CommRing R] {I : Ideal R}
    {n : ℕ} {a : R} (ha : a ∈ I ^ n) : reesAlgebra I :=
  ⟨Polynomial.monomial n a, reesAlgebra.monomial_mem.mpr ha⟩

private def reesDegreeOne {R : Type*} [CommRing R] {I : Ideal R} (a : I) : reesAlgebra I :=
  reesMonomial (n := 1) (a := a.1) (by rw [pow_one]; exact a.2)

section InitialForm

variable {A σ : Type*} [CommRing A]

private lemma homogeneousComponent_mul_of_mem_powers {m n : ℕ}
    {p q : MvPolynomial σ A} (hp : p ∈ idealOfVars σ A ^ m)
    (hq : q ∈ idealOfVars σ A ^ n) :
    homogeneousComponent (m + n) (p * q) =
      homogeneousComponent m p * homogeneousComponent n q := by
  classical
  ext d
  rw [coeff_homogeneousComponent, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  split_ifs with hd
  · apply Finset.sum_congr rfl
    intro ⟨a, b⟩ hab
    have hsum : a.degree + b.degree = m + n := by
      simpa using (congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hab)).trans hd
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases ha : a.degree = m
    · have hb : b.degree = n := by omega
      simp [ha, hb]
    · have hlt : a.degree < m ∨ b.degree < n := by omega
      rcases hlt with h | h
      · simp [ha, (mem_pow_idealOfVars_iff' _ _).mp hp _ h]
      · simp [show b.degree ≠ n by omega, (mem_pow_idealOfVars_iff' _ _).mp hq _ h]
  · symm
    apply Finset.sum_eq_zero
    intro ⟨a, b⟩ hab
    have hs := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hab)
    simp only [map_add] at hs
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    dsimp only
    split_ifs <;> first | omega | simp

private def initialFormAdd :
    reesAlgebra (idealOfVars σ A) →+ MvPolynomial σ A :=
  (Polynomial.lsum (R := A) (homogeneousComponent (σ := σ) (R := A))).toAddMonoidHom.comp
    (reesAlgebra (idealOfVars σ A)).val.toRingHom.toAddMonoidHom

private lemma initialFormAdd_monomial {n : ℕ} {a : MvPolynomial σ A}
    (ha : a ∈ idealOfVars σ A ^ n) :
    initialFormAdd (reesMonomial ha) = homogeneousComponent n a := by
  change (Polynomial.monomial n a).sum (fun i b => homogeneousComponent i b) = _
  exact Polynomial.sum_monomial_index a _ (map_zero (homogeneousComponent n))

private lemma initialFormAdd_one :
    initialFormAdd (1 : reesAlgebra (idealOfVars σ A)) = 1 := by
  have h : (1 : reesAlgebra (idealOfVars σ A)) =
      reesMonomial (n := 0) (a := 1) (by simp) := Subtype.ext (by simp [reesMonomial])
  rw [h, initialFormAdd_monomial]
  exact homogeneousComponent_eq_self (isHomogeneous_one σ A)

set_option maxHeartbeats 1000000 in
private lemma initialFormAdd_mul (p q : reesAlgebra (idealOfVars σ A)) :
    initialFormAdd (p * q) = initialFormAdd p * initialFormAdd q := by
  rw [reesAlgebra.as_sum_support p, reesAlgebra.as_sum_support q]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  have hp := p.2 i
  have hq := q.2 j
  change initialFormAdd (reesMonomial hp * reesMonomial hq) =
    initialFormAdd (reesMonomial hp) * initialFormAdd (reesMonomial hq)
  have hmul : reesMonomial hp * reesMonomial hq = reesMonomial (n := i + j)
        (by rw [pow_add]; exact Ideal.mul_mem_mul hp hq) :=
      Subtype.ext (Polynomial.monomial_mul_monomial _ _ _ _)
  rw [hmul]
  simpa only [initialFormAdd_monomial] using homogeneousComponent_mul_of_mem_powers hp hq

/-- Keep exactly the homogeneous terms of degree `n` in the `n`-th Rees coefficient. -/
private def initialForm : reesAlgebra (idealOfVars σ A) →+* MvPolynomial σ A where
  __ := initialFormAdd
  map_one' := initialFormAdd_one
  map_mul' := initialFormAdd_mul

private lemma initialForm_algebraMap (p : MvPolynomial σ A) :
    initialForm (algebraMap _ (reesAlgebra (idealOfVars σ A)) p) =
      MvPolynomial.C (constantCoeff p) := by
  change initialFormAdd _ = _
  rw [show algebraMap _ (reesAlgebra (idealOfVars σ A)) p =
    reesMonomial (n := 0) (a := p) (by simp) from Subtype.ext (Polynomial.monomial_zero_left (a := p)).symm]
  rw [initialFormAdd_monomial, homogeneousComponent_zero]
  rfl

private lemma initialForm_X (i : σ) :
    initialForm (reesDegreeOne (I := idealOfVars σ A)
      ⟨X i, Ideal.subset_span (Set.mem_range_self i)⟩) = X i := by
  change initialFormAdd (reesMonomial _) = _
  rw [initialFormAdd_monomial, homogeneousComponent_eq_self (isHomogeneous_X _ _)]

end InitialForm



section FlatBaseChange

open Algebra.TensorProduct

variable {P R : Type*} [CommRing P] [CommRing R] [Algebra P R]

private def reesMap (I : Ideal P) :
    reesAlgebra I →ₐ[P] reesAlgebra (I.map (algebraMap P R)) :=
  (((Polynomial.mapAlg P R).comp (reesAlgebra I).val).codRestrict
    ((reesAlgebra (I.map (algebraMap P R))).restrictScalars P) fun p n => by
      change (Polynomial.map (algebraMap P R) p.1).coeff n ∈ (I.map (algebraMap P R)) ^ n
      rw [Polynomial.coeff_map, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ (p.2 n))

private lemma reesMap_monomial (I : Ideal P) {n : ℕ} {a : P} (ha : a ∈ I ^ n) :
    reesMap (R := R) I (reesMonomial ha) =
      reesMonomial (n := n) (a := algebraMap P R a)
        (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ ha) := by
  apply Subtype.ext
  exact Polynomial.map_monomial _

private def reesBaseChange (I : Ideal P) :
    R ⊗[P] reesAlgebra I →ₐ[R] reesAlgebra (I.map (algebraMap P R)) :=
  lift (Algebra.ofId _ _) (reesMap I) (fun _ _ => mul_comm _ _)

private lemma reesBaseChange_tmul (I : Ideal P) (r : R) (p : reesAlgebra I) :
    reesBaseChange I (r ⊗ₜ[P] p) = r • reesMap I p := by
  exact (Algebra.smul_def r (reesMap I p)).symm

private def polynomialBaseChange : R ⊗[P] Polynomial P ≃ₐ[R] Polynomial R :=
  (congr (.refl : R ≃ₐ[R] R) (Polynomial.toFinsuppIsoAlg P)).trans
    ((AddMonoidAlgebra.scalarTensorEquiv (M := ℕ) P R).trans
      (Polynomial.toFinsuppIsoAlg R).symm)

private lemma polynomialBaseChange_tmul (r : R) (p : Polynomial P) :
    polynomialBaseChange (r ⊗ₜ[P] p) = r • Polynomial.map (algebraMap P R) p := by
  apply (Polynomial.toFinsuppIsoAlg R).injective
  simp only [polynomialBaseChange, AlgEquiv.trans_apply, congr_apply, map_tmul,
    AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
    AddMonoidAlgebra.scalarTensorEquiv_tmul]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, Polynomial.map_add, smul_add] at *
    rw [← hp, ← hq]
  | monomial n a =>
    change r • AddMonoidAlgebra.mapAlgHom ℕ (Algebra.ofId P R)
        (Polynomial.monomial n a).toFinsupp = (r • Polynomial.map (algebraMap P R)
          (Polynomial.monomial n a)).toFinsupp
    rw [Polynomial.toFinsupp_smul, Polynomial.map_monomial, Polynomial.toFinsupp_monomial,
      Polynomial.toFinsupp_monomial]
    rw [AddMonoidAlgebra.mapAlgHom_single]
    rfl

private lemma reesBaseChange_injective [Module.Flat P R] (I : Ideal P) :
    Function.Injective (reesBaseChange (R := R) I) := by
  have h : (reesAlgebra (I.map (algebraMap P R))).val.comp (reesBaseChange I) =
      (polynomialBaseChange (P := P) (R := R)).toAlgHom.comp
        (map (.id R R) (reesAlgebra I).val) := by
    apply Algebra.TensorProduct.ext'
    intro r p
    change (reesBaseChange I (r ⊗ₜ[P] p)).1 =
      polynomialBaseChange (r ⊗ₜ[P] p.1)
    rw [reesBaseChange_tmul, polynomialBaseChange_tmul]
    rfl
  have hinj : Function.Injective
      ((reesAlgebra (I.map (algebraMap P R))).val.comp (reesBaseChange I)) := by
    rw [h, AlgHom.coe_comp]
    apply (polynomialBaseChange (P := P) (R := R)).injective.comp
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := R)
      (reesAlgebra I).val.toLinearMap Subtype.val_injective
  intro a b hab
  exact hinj (congrArg Subtype.val hab)

private lemma reesBaseChange_surjective (I : Ideal P) :
    Function.Surjective (reesBaseChange (R := R) I) := by
  rw [← AlgHom.range_eq_top]
  let U := (reesBaseChange (R := R) I).range
  suffices ∀ {n : ℕ} {a : R} (ha : a ∈ (I.map (algebraMap P R)) ^ n),
      reesMonomial ha ∈ U by
    apply top_unique
    intro p _
    rw [reesAlgebra.as_sum_support p]
    exact U.sum_mem (fun i _ => this (p.2 i))
  intro n a ha
  have h : a ∈ (I ^ n).map (algebraMap P R) := by rwa [Ideal.map_pow]
  revert ha
  refine Submodule.span_induction ?_ ?_ ?_ ?_ h
  · rintro _ ⟨b, hb, rfl⟩ ha
    refine ⟨1 ⊗ₜ[P] reesMonomial hb, ?_⟩
    change reesBaseChange I (1 ⊗ₜ[P] reesMonomial hb) = reesMonomial ha
    rw [reesBaseChange_tmul, one_smul, reesMap_monomial]
  · intro ha
    convert U.zero_mem using 1
    exact Subtype.ext (map_zero (Polynomial.monomial n))
  · intro a b ha hb ha' hb' hab
    convert U.add_mem (ha' (by rwa [← Ideal.map_pow])) (hb' (by rwa [← Ideal.map_pow])) using 1
    exact Subtype.ext (map_add (Polynomial.monomial n) a b)
  · intro r a ha ha' hra
    convert U.smul_mem (ha' (by rwa [← Ideal.map_pow])) r using 1
    exact Subtype.ext (Polynomial.smul_monomial r n a).symm

private def reesBaseChangeEquiv [Module.Flat P R] (I : Ideal P) :
    R ⊗[P] reesAlgebra I ≃ₐ[R] reesAlgebra (I.map (algebraMap P R)) :=
  AlgEquiv.ofBijective (reesBaseChange I) ⟨reesBaseChange_injective I, reesBaseChange_surjective I⟩

end FlatBaseChange



section Comparison

open Algebra.TensorProduct

variable {P R A σ : Type*} [CommRing P] [CommRing R] [Algebra P R] [CommRing A]

variable (e : P ≃+* MvPolynomial σ A) (I : Ideal P)
  (hI : I.map e = idealOfVars σ A)

private def reesSplit : reesAlgebra I →+* reesAlgebra (idealOfVars σ A) :=
  ((Polynomial.mapRingHom e.toRingHom).comp (reesAlgebra I).val.toRingHom).codRestrict
    (reesAlgebra (idealOfVars σ A)).toSubring fun p n => by
      change (Polynomial.map e.toRingHom p.1).coeff n ∈ idealOfVars σ A ^ n
      rw [Polynomial.coeff_map, ← hI, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem e (p.2 n)

private lemma reesSplit_algebraMap (p : P) :
    reesSplit e I hI (algebraMap P (reesAlgebra I) p) =
      algebraMap (MvPolynomial σ A) (reesAlgebra (idealOfVars σ A)) (e p) := by
  apply Subtype.ext
  exact Polynomial.map_C _

private lemma reesSplit_monomial {n : ℕ} {a : P} (ha : a ∈ I ^ n) :
    reesSplit e I hI (reesMonomial ha) =
      reesMonomial (n := n) (a := e a)
        (by rw [← hI, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem e ha) := by
  apply Subtype.ext
  exact Polynomial.map_monomial _

local notation "J" => I.map (algebraMap P R)
local notation "Q" => R ⧸ J

private def initialFormOverQuotient :
    reesAlgebra I →ₐ[P] MvPolynomial σ Q where
  __ := (MvPolynomial.map ((algebraMap P Q).comp (e.symm.toRingHom.comp MvPolynomial.C))).comp
    (initialForm.comp (reesSplit e I hI))
  commutes' p := by
    change MvPolynomial.map _ (initialForm (reesSplit e I hI (algebraMap P _ p))) = _
    rw [reesSplit_algebraMap, initialForm_algebraMap, MvPolynomial.map_C]
    have hz : e.symm (C (constantCoeff (e p))) - p ∈ I := by
      rw [← Ideal.comap_map_of_bijective e e.bijective (I := I), hI, Ideal.mem_comap, map_sub,
        e.apply_symm_apply, ← pow_one (idealOfVars σ A), mem_pow_idealOfVars_iff']
      intro m hm
      have hm' : m = 0 := (Finsupp.degree_eq_zero_iff m).mp (by omega)
      subst m
      simp [← MvPolynomial.constantCoeff_eq]
    have hz' := Ideal.mem_map_of_mem (algebraMap P R) hz
    rw [map_sub] at hz'
    have he := (Ideal.Quotient.mk_eq_mk_iff_sub_mem (I := J) _ _).2 hz'
    change (C ((algebraMap P Q) (e.symm (C (constantCoeff (e p))))) : MvPolynomial σ Q) = _
    have : algebraMap P Q (e.symm (C (constantCoeff (e p)))) = algebraMap P Q p := he
    rw [this]
    exact (IsScalarTower.algebraMap_apply P Q (MvPolynomial σ Q) p).symm

private lemma initialFormOverQuotient_X (i : σ) (h : e.symm (X i) ∈ I) :
    initialFormOverQuotient (R := R) e I hI (reesDegreeOne ⟨e.symm (X i), h⟩) = X i := by
  change MvPolynomial.map _ (initialForm (reesSplit e I hI (reesMonomial _))) = _
  rw [reesSplit_monomial]
  have hs : ∀ a : MvPolynomial σ A, a = X i → ∀ ha : a ∈ idealOfVars σ A ^ 1,
      initialForm (reesMonomial ha) = X i := by
    rintro _ rfl ha
    exact initialForm_X i
  rw [hs _ (e.apply_symm_apply _)]
  simp

variable [Module.Flat P R]

/-- Transport the initial-form map to the Rees algebra reduced modulo the center. -/
private def quotientInitialForm : Q ⊗[R] reesAlgebra J →ₐ[Q] MvPolynomial σ Q :=
  let bc := (congr (.refl : Q ≃ₐ[Q] Q) (reesBaseChangeEquiv (R := R) I).symm).trans
    (cancelBaseChange P R Q Q (reesAlgebra I))
  (lift (Algebra.ofId _ _) (initialFormOverQuotient e I hI) (fun _ _ => Commute.all _ _)).comp
    bc.toAlgHom

private lemma quotientInitialForm_X (i : σ) (h : e.symm (X i) ∈ I) :
    quotientInitialForm (R := R) e I hI
      (1 ⊗ₜ[R] reesDegreeOne ⟨algebraMap P R (e.symm (X i)),
        Ideal.mem_map_of_mem _ h⟩) = X i := by
  have hb : reesBaseChangeEquiv (R := R) I
      (1 ⊗ₜ[P] reesDegreeOne ⟨e.symm (X i), h⟩) =
      reesDegreeOne ⟨algebraMap P R (e.symm (X i)), Ideal.mem_map_of_mem _ h⟩ := by
    change reesBaseChange I (1 ⊗ₜ[P] reesMonomial _) = _
    rw [reesBaseChange_tmul, one_smul, reesMap_monomial]
    rfl
  rw [← hb]
  simp only [quotientInitialForm, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply,
    congr_apply, map_tmul, AlgEquiv.symm_apply_apply, cancelBaseChange_tmul,
    one_smul, lift_tmul, map_one, one_mul]
  exact initialFormOverQuotient_X e I hI i h

end Comparison


section Generators

open Algebra.TensorProduct

variable {R σ : Type*} [CommRing R] (J : Ideal R)

private def degreeOneLinear : J →ₗ[R] reesAlgebra J :=
  ((Polynomial.monomial 1).comp J.subtype).codRestrict (reesAlgebra J).toSubmodule
    (fun a => (reesDegreeOne a).2)

private def cotangentToRees : J.Cotangent →ₗ[R ⧸ J] (R ⧸ J) ⊗[R] reesAlgebra J :=
  (Ideal.Cotangent.lift ((TensorProduct.mk R (R ⧸ J) (reesAlgebra J) 1).comp
    (degreeOneLinear J)) (by
      intro x y
      change (1 : R ⧸ J) ⊗ₜ[R] reesDegreeOne (x * y) = 0
      have h : reesDegreeOne (x * y) = (x : R) • reesDegreeOne y :=
        Subtype.ext (show Polynomial.monomial 1 ((x : R) * (y : R)) =
          (x : R) • Polynomial.monomial 1 (y : R) by
          rw [Polynomial.smul_monomial, smul_eq_mul])
      rw [h, ← TensorProduct.smul_tmul]
      have hx : (x : R) • (1 : R ⧸ J) = 0 := by
        rw [Algebra.smul_def, mul_one]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr x.2
      rw [hx, TensorProduct.zero_tmul])).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective

private lemma cotangentToRees_apply (a : J) :
    cotangentToRees J (J.toCotangent a) = (1 : R ⧸ J) ⊗ₜ[R] reesDegreeOne a := rfl

variable (x : σ → J) (hx : Ideal.span (Set.range fun i => (x i : R)) = J)

include hx

private lemma rees_adjoin_eq_top :
    Algebra.adjoin R (Set.range (reesDegreeOne ∘ x)) = ⊤ := by
  apply Subalgebra.map_injective (f := (reesAlgebra J).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val]
  have hs : (J : Submodule R R) = Submodule.span R (Set.range fun i => (x i : R)) := hx.symm
  conv_rhs => rw [← adjoin_monomial_eq_reesAlgebra, hs, Submodule.map_span, Algebra.adjoin_span]
  simp only [← Set.range_comp]
  rfl

private lemma reesQuotient_aeval_surjective :
    Function.Surjective (MvPolynomial.aeval (R := R ⧸ J)
      (fun i => (1 : R ⧸ J) ⊗ₜ[R] reesDegreeOne (x i))) := by
  rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
  let f : reesAlgebra J →ₐ[R] (R ⧸ J) ⊗[R] reesAlgebra J := includeRight
  have hs : Function.Surjective f := includeRight_surjective _ Ideal.Quotient.mk_surjective
  let U := Algebra.adjoin (R ⧸ J)
    (Set.range fun i => (1 : R ⧸ J) ⊗ₜ[R] reesDegreeOne (x i))
  have hU : Algebra.adjoin R (Set.range (reesDegreeOne ∘ x)) ≤
      (U.restrictScalars R).comap f := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact Algebra.subset_adjoin (Set.mem_range_self i)
  rw [rees_adjoin_eq_top J x hx, top_le_iff] at hU
  apply top_unique
  intro y _
  obtain ⟨p, rfl⟩ := hs y
  exact show p ∈ (U.restrictScalars R).comap f by rw [hU]; trivial

private lemma cotangent_span :
    Submodule.span (R ⧸ J) (Set.range (J.toCotangent ∘ x)) = ⊤ := by
  have hx' : Submodule.span R (Set.range x) = ⊤ :=
    (Submodule.span_range_subtype_eq_top_iff J (fun i => (x i).2)).mpr hx
  have hs : Submodule.span R (Set.range (J.toCotangent ∘ x)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span, hx', ← LinearMap.range_eq_map,
      Ideal.toCotangent_range]
  exact Submodule.span_eq_top_of_span_eq_top R (R ⧸ J) _ hs

private theorem symmetricRees_of_polynomialEquiv
    (g : (R ⧸ J) ⊗[R] reesAlgebra J →ₐ[R ⧸ J] MvPolynomial σ (R ⧸ J))
    (hg : ∀ i, g (1 ⊗ₜ[R] reesDegreeOne (x i)) = X i) :
    ∃ (b : Module.Basis σ (R ⧸ J) J.Cotangent)
      (f : J.Cotangent →ₗ[R ⧸ J] (R ⧸ J) ⊗[R] reesAlgebra J),
      (∀ i, b i = J.toCotangent (x i)) ∧
      (∀ a : J, f (J.toCotangent a) = (1 : R ⧸ J) ⊗ₜ[R] reesDegreeOne a) ∧
      IsSymmetricAlgebra f := by
  let f := cotangentToRees J
  have hgf : ∀ i, g (f (J.toCotangent (x i))) = X i := hg
  have hl : LinearIndependent (R ⧸ J) (J.toCotangent ∘ x) := by
    apply LinearIndependent.of_comp (g.toLinearMap.comp f)
    change LinearIndependent (R ⧸ J) (fun i => g (f (J.toCotangent (x i))))
    rw [show (fun i => g (f (J.toCotangent (x i)))) = X from funext hgf]
    exact linearIndependent_X _ _
  let b := Module.Basis.mk hl (cotangent_span J x hx).ge
  have hb : ∀ i, b i = J.toCotangent (x i) := by
    intro i
    exact Module.Basis.mk_apply _ _ _
  let h := MvPolynomial.aeval (R := R ⧸ J) (fun i => f (J.toCotangent (x i)))
  have hh : g.comp h = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [h, hgf]
  have hh' : Function.Bijective h := by
    refine ⟨?_, reesQuotient_aeval_surjective J x hx⟩
    intro p q hpq
    have hp := congrArg (fun k : MvPolynomial σ (R ⧸ J) →ₐ[R ⧸ J] _ => k p) hh
    have hq := congrArg (fun k : MvPolynomial σ (R ⧸ J) →ₐ[R ⧸ J] _ => k q) hh
    exact hp.symm.trans ((congrArg g hpq).trans hq)
  refine ⟨b, f, hb, cotangentToRees_apply J, IsSymmetricAlgebra.of_equiv
    ((SymmetricAlgebra.equivMvPolynomial b).trans (AlgEquiv.ofBijective h hh')) ?_⟩
  apply b.ext
  intro i
  change h (SymmetricAlgebra.equivMvPolynomial b (SymmetricAlgebra.ι _ _ (b i))) = f (b i)
  rw [SymmetricAlgebra.equivMvPolynomial_ι_apply, hb]
  exact MvPolynomial.aeval_X _ _

end Generators

/-- For the flat extension of a polynomial coordinate ideal, the cotangent classes of
the selected coordinates form a basis and the degree-one map presents the reduced
Rees algebra as its symmetric algebra. -/
theorem affineSymmetricRees : Specs.affineSymmetricReesStatement := by
  intro k _ d R _ _ _ S
  dsimp only
  classical
  let P := MvPolynomial (Fin d) k
  let A := MvPolynomial {i : Fin d // i ∉ S} k
  let e : P ≃+* MvPolynomial S A :=
    ((renameEquiv k (Equiv.sumCompl (· ∈ S)).symm).trans (sumAlgEquiv k S _)).toRingEquiv
  let I : Ideal P := Ideal.span (MvPolynomial.X '' (S : Set (Fin d)))
  let J := I.map (algebraMap P R)
  let x : S → J := fun i => ⟨algebraMap P R (X i.1),
    Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i.1, i.2, rfl⟩)⟩
  have he (i : S) : e (X i.1) = X i := by
    change sumAlgEquiv k S _ (renameEquiv k (Equiv.sumCompl (· ∈ S)).symm (X i.1)) = _
    rw [renameEquiv_apply, rename_X, Equiv.sumCompl_symm_apply_pos, sumAlgEquiv_X_inl]
  have hI : I.map e = idealOfVars S A := by
    change (Ideal.span (MvPolynomial.X '' (S : Set (Fin d)))).map e = _
    rw [Ideal.map_span]
    congr 1
    ext p
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨⟨i, hi⟩, he ⟨i, hi⟩ |>.symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨X i.1, ⟨i.1, i.2, rfl⟩, he i⟩
  have hx : Ideal.span (Set.range fun i => (x i : R)) = J := by
    change _ = (Ideal.span (MvPolynomial.X '' (S : Set (Fin d)))).map (algebraMap P R)
    rw [Ideal.map_span]
    congr 1
    ext r
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨X i.1, ⟨i.1, i.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  refine symmetricRees_of_polynomialEquiv J x hx (quotientInitialForm e I hI) ?_
  intro i
  have hi : e.symm (X i) = X i.1 := e.symm_apply_eq.mpr (he i).symm
  have hm : e.symm (X i) ∈ I := by
    rw [hi]
    exact Ideal.subset_span ⟨i.1, i.2, rfl⟩
  have h : (⟨algebraMap P R (e.symm (X i)), Ideal.mem_map_of_mem _ hm⟩ : J) = x i :=
    Subtype.ext (congrArg (algebraMap P R) hi)
  rw [← h]
  exact quotientInitialForm_X (R := R) e I hI i hm

end SchemeFoundations.SmoothCenterAssociatedGraded
