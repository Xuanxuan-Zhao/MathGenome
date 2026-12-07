import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CompletionAtContractedCurve
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FormalFunctions
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveLineTwistSectionProducts
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ContractedCurveConormalComparison
import Batteries.Tactic.OpenPrivate
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ContractedCurveConormalComparison
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ContractingLinearSystem
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.NilpotentCartierThickeningLayers
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing TopologicalSpace

universe u

namespace SchemeFoundations.CompletionAtContractedCurve

open Specs.SchemeFoundations.CompletionAtContractedCurve
open Specs.SchemeFoundations.ContractingLinearSystem
open Specs.SchemeFoundations.AssociatedAffineSheaves (structureMap)
open Specs.SchemeFoundations.FormalFunctions (globalBaseMap)
open Scheme.IdealSheafData (inclusion inclusion_comp inclusion_subschemeι)

private theorem idealPowerAntitone {X : Scheme.{u}} (I : X.IdealSheafData) :
    Antitone (fun n : ℕ ↦ I ^ n) :=
  fun _ _ h _ ↦ Ideal.pow_le_pow_right h

/-- Restrict compatible sections using a specified comparison of two towers of ideal powers. -/
def compareRestrictions {X : Scheme.{u}} {I J : X.IdealSheafData}
    (index : ℕ → ℕ) (mono : Monotone index) (bound : ∀ n, I ^ index n ≤ J ^ n) :
    restrictionLimit I →+* restrictionLimit J where
  toFun x := ⟨fun n ↦ (inclusion (bound n)).appTop (x.val (index n)), by
    intro m n h
    have hi := idealPowerAntitone I (mono h)
    have hj := idealPowerAntitone J h
    change (inclusion hj).appTop ((inclusion (bound n)).appTop _) =
      (inclusion (bound m)).appTop _
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, inclusion_comp]
    rw [← x.property (index m) (index n) (mono h)]
    change _ = (inclusion (bound m)).appTop ((inclusion hi).appTop _)
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, inclusion_comp]⟩
  map_zero' := Subtype.ext (funext fun n ↦ map_zero (inclusion (bound n)).appTop.hom)
  map_one' := Subtype.ext (funext fun n ↦ map_one (inclusion (bound n)).appTop.hom)
  map_add' x y := Subtype.ext (funext fun n ↦ map_add (inclusion (bound n)).appTop.hom _ _)
  map_mul' x y := Subtype.ext (funext fun n ↦ map_mul (inclusion (bound n)).appTop.hom _ _)

private theorem compareRestrictions_comp_eq_id {X : Scheme.{u}} {I J : X.IdealSheafData}
    (index back : ℕ → ℕ) (hi : Monotone index) (hb : Monotone back)
    (hIJ : ∀ n, I ^ index n ≤ J ^ n) (hJI : ∀ n, J ^ back n ≤ I ^ n)
    (h : ∀ n, n ≤ index (back n)) (x : restrictionLimit I) :
    compareRestrictions back hb hJI (compareRestrictions index hi hIJ x) = x := by
  apply Subtype.ext
  funext n
  change (inclusion (hJI n)).appTop ((inclusion (hIJ (back n))).appTop
    (x.val (index (back n)))) = x.val n
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, inclusion_comp]
  exact x.property n (index (back n)) (h n)

/-- Two cofinal power filtrations give the same ring of compatible sections. -/
def cofinalRestrictionEquiv {X : Scheme.{u}} {I J : X.IdealSheafData}
    (hIJ : I ≤ J) (a : ℕ) (ha : 0 < a) (hJI : J ^ a ≤ I) :
    restrictionLimit I ≃+* restrictionLimit J := by
  let down : ∀ n : ℕ, I ^ id n ≤ J ^ n := fun n ↦ pow_le_pow_left' hIJ n
  let up : ∀ n : ℕ, J ^ (a * n) ≤ I ^ n := fun n ↦ by
    rw [pow_mul]
    exact pow_le_pow_left' hJI n
  have hm : Monotone (fun n ↦ a * n) := fun _ _ h ↦ Nat.mul_le_mul_left _ h
  have hle (n : ℕ) : n ≤ a * n := by
    simpa using Nat.mul_le_mul_right n ha
  exact
    { compareRestrictions id monotone_id down with
      invFun := compareRestrictions (a * ·) hm up
      left_inv := compareRestrictions_comp_eq_id id (a * ·) monotone_id hm down up hle
      right_inv := compareRestrictions_comp_eq_id (a * ·) id hm monotone_id up down hle }

private theorem globalBaseMap_eq {X : Scheme.{u}} {A : CommRingCat.{u}} (f : X ⟶ Spec A) :
    Specs.SchemeFoundations.FormalFunctions.globalBaseMap f =
      (Scheme.ΓSpecIso A).inv ≫ f.appTop := by
  rw [Specs.SchemeFoundations.FormalFunctions.globalBaseMap,
    Specs.SchemeFoundations.ReesCohomologyFiniteness.baseSection]
  congr 1
  exact f.appLE_eq_app

private theorem thickeningTransition_id {X : Scheme.{u}} (J : X.IdealSheafData) (n : ℕ) :
    thickeningTransition J (le_rfl : n ≤ n) = 𝟙 _ :=
  Scheme.IdealSheafData.inclusion_id _

private theorem thickeningTransition_comp {X : Scheme.{u}} (J : X.IdealSheafData)
    {l m n : ℕ} (h : l ≤ m) (h' : m ≤ n) :
    thickeningTransition J h ≫ thickeningTransition J h' =
      thickeningTransition J (h.trans h') := inclusion_comp _ _

section SectionsOfThickenings

variable {X : Scheme.{u}} (J : X.IdealSheafData)
variable (hs : ∀ m : ℕ, Function.Surjective
    (thickeningTransition J (Nat.le_succ m)).appTop)

private def liftSectionSequence {n : ℕ} (x : Γ(thickening J n, ⊤)) :
    (m : ℕ) → Γ(thickening J m, ⊤)
  | 0 => (thickeningTransition J (Nat.zero_le n)).appTop x
  | m + 1 =>
    if hm : m + 1 ≤ n then (thickeningTransition J hm).appTop x
    else (hs m (liftSectionSequence x m)).choose

private theorem liftSectionSequence_of_le {m n : ℕ} (h : m ≤ n) (x : Γ(thickening J n, ⊤)) :
    liftSectionSequence J hs x m = (thickeningTransition J h).appTop x := by
  cases m with
  | zero => rfl
  | succ m => rw [liftSectionSequence, dite_eq_left h]

private theorem liftSectionSequence_succ {n : ℕ} (x : Γ(thickening J n, ⊤)) (m : ℕ) :
    (thickeningTransition J (Nat.le_succ m)).appTop (liftSectionSequence J hs x (m + 1)) =
      liftSectionSequence J hs x m := by
  by_cases h : m + 1 ≤ n
  · rw [liftSectionSequence_of_le J hs h, liftSectionSequence_of_le J hs ((Nat.le_succ m).trans h),
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, thickeningTransition_comp]
  · rw [liftSectionSequence, dite_eq_right h]
    exact (hs m _).choose_spec

include hs in
/-- In a countable tower with surjective adjacent restriction maps, every
section at a finite level comes from a compatible family. -/
theorem restrictionEval_surjective (n : ℕ) : Function.Surjective (restrictionEval J n) := by
  intro x
  have hcomp (l m : ℕ) (h : l ≤ m) :
      (thickeningTransition J h).appTop (liftSectionSequence J hs x m) =
        liftSectionSequence J hs x l := by
    induction h with
    | refl => rw [thickeningTransition_id, Scheme.Hom.id_appTop, CommRingCat.id_apply]
    | @step m h ih =>
      rw [← thickeningTransition_comp J h (Nat.le_succ m), Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, liftSectionSequence_succ, ih]
  refine ⟨⟨liftSectionSequence J hs x, hcomp⟩, ?_⟩
  change liftSectionSequence J hs x n = x
  rw [liftSectionSequence_of_le J hs le_rfl, thickeningTransition_id,
    Scheme.Hom.id_appTop, CommRingCat.id_apply]

end SectionsOfThickenings

/-- The compatible family of restrictions of a single function on the base. -/
def baseRestrictionFamily {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)
    (J : X.IdealSheafData) : A →+* restrictionLimit J where
  toFun a := ⟨fun n ↦ baseRestriction f J n a, by
    intro m n h
    change (thickeningTransition J h).appTop (baseRestriction f J n a) = baseRestriction f J m a
    simp only [baseRestriction, globalBaseMap_eq]
    rw [← CommRingCat.comp_apply, Category.assoc, ← Scheme.Hom.comp_appTop, ← Category.assoc]
    exact congrArg (fun φ : thickening J m ⟶ Spec A ↦ ((Scheme.ΓSpecIso A).inv ≫ φ.appTop) a)
      (congrArg (· ≫ f) (inclusion_subschemeι (fun _ ↦ Ideal.pow_le_pow_right h)))⟩
  map_zero' := Subtype.ext (funext fun n ↦ map_zero (baseRestriction f J n))
  map_one' := Subtype.ext (funext fun n ↦ map_one (baseRestriction f J n))
  map_add' x y := Subtype.ext (funext fun n ↦ map_add (baseRestriction f J n) _ _)
  map_mul' x y := Subtype.ext (funext fun n ↦ map_mul (baseRestriction f J n) _ _)

theorem baseRestriction_surjective_of_eval {A : CommRingCat.{u}} {X : Scheme.{u}}
    {f : X ⟶ Spec A} {J : X.IdealSheafData} {I : Ideal A}
    (e : AdicCompletion I A ≃+* restrictionLimit J)
    (he : ∀ (z : AdicCompletion I A) (n : ℕ) (x : A),
      AdicCompletion.evalₐ I n z = Ideal.Quotient.mk (I ^ n) x →
      restrictionEval J n (e z) = baseRestriction f J n x)
    (n : ℕ) (hs : Function.Surjective (restrictionEval J n)) :
    Function.Surjective (baseRestriction f J n) := by
  intro s
  obtain ⟨b, hb⟩ := hs s
  let z := e.symm b
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n z)
  refine ⟨x, (he z n x hx.symm).symm.trans ?_⟩
  rw [show e z = b from e.apply_symm_apply b, hb]

private theorem compareRestrictions_baseRestriction {X : Scheme.{u}} {A : CommRingCat.{u}}
    {I J : X.IdealSheafData} (f : X ⟶ Spec A)
    (index : ℕ → ℕ) (mono : Monotone index) (bound : ∀ n, I ^ index n ≤ J ^ n)
    (x : restrictionLimit I) (a : A) (hx : ∀ n, x.val n = baseRestriction f I n a)
    (n : ℕ) :
    (compareRestrictions index mono bound x).val n = baseRestriction f J n a := by
  change (inclusion (bound n)).appTop (x.val (index n)) = _
  rw [hx]
  simp only [baseRestriction, globalBaseMap_eq]
  rw [← CommRingCat.comp_apply, Category.assoc, ← Scheme.Hom.comp_appTop,
    ← Category.assoc, inclusion_subschemeι]


private theorem adicEval_factor {A : Type*} [CommRing A] (I : Ideal A)
    {m n : ℕ} (h : m ≤ n) (x : AdicCompletion I A) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
  have hm : (Ideal.Quotient.mk (I ^ m • ⊤ : Ideal A)) a = x.val m := by
    rw [← x.property h, ← ha]
    rfl
  rw [← AdicCompletion.factor_eval_eq_evalₐ I x (n := n) (by simp),
    ← AdicCompletion.factor_eval_eq_evalₐ I x (n := m) (by simp)]
  simp only [AdicCompletion.eval_apply, ← ha, ← hm]
  rfl

section AdicCompletion

variable {A B : Type*} [CommRing A] [CommRing B] (I : Ideal A) (J : Ideal B)
    (e : ∀ n : ℕ, (A ⧸ I ^ n) ≃+* (B ⧸ J ^ n))
    (he : ∀ (m n : ℕ) (h : m ≤ n) (x : A ⧸ I ^ n),
      Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (e n x) =
        e m (Ideal.Quotient.factor (Ideal.pow_le_pow_right h) x))

include he in
private theorem mapAdicCompletionOfQuotients_compatible {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.factorPow J h).comp
      ((e n).toRingHom.comp (AdicCompletion.evalₐ I n).toRingHom) =
      (e m).toRingHom.comp (AdicCompletion.evalₐ I m).toRingHom := by
  apply RingHom.ext
  intro x
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (e n (AdicCompletion.evalₐ I n x)) =
    e m (AdicCompletion.evalₐ I m x)
  rw [he m n h, adicEval_factor I h]

private def mapAdicCompletionOfQuotients : AdicCompletion I A →+* AdicCompletion J B :=
  AdicCompletion.liftRingHom J
    (fun n ↦ (e n).toRingHom.comp (AdicCompletion.evalₐ I n).toRingHom)
    (mapAdicCompletionOfQuotients_compatible I J e he)

private theorem mapAdicCompletionOfQuotients_eval (x : AdicCompletion I A) (n : ℕ) :
    AdicCompletion.evalₐ J n (mapAdicCompletionOfQuotients I J e he x) =
      e n (AdicCompletion.evalₐ I n x) :=
  AdicCompletion.evalₐ_liftRingHom J _ (mapAdicCompletionOfQuotients_compatible I J e he) n x

/-- Compatible isomorphisms on all power quotients induce an isomorphism of completions. -/
def adicCompletionEquivOfQuotients : AdicCompletion I A ≃+* AdicCompletion J B := by
  let ei n := (e n).symm
  have hei (m n : ℕ) (h : m ≤ n) (x : B ⧸ J ^ n) :
      Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (ei n x) =
        ei m (Ideal.Quotient.factor (Ideal.pow_le_pow_right h) x) := by
    apply (e m).injective
    rw [← he m n h]
    simp [ei]
  exact
    { mapAdicCompletionOfQuotients I J e he with
      invFun := mapAdicCompletionOfQuotients J I ei hei
      left_inv := fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ by
        change AdicCompletion.evalₐ I n (mapAdicCompletionOfQuotients J I ei hei
          (mapAdicCompletionOfQuotients I J e he x)) = AdicCompletion.evalₐ I n x
        rw [mapAdicCompletionOfQuotients_eval, mapAdicCompletionOfQuotients_eval]
        exact (e n).symm_apply_apply _
      right_inv := fun x ↦ AdicCompletion.ext_evalₐ fun n ↦ by
        change AdicCompletion.evalₐ J n (mapAdicCompletionOfQuotients I J e he
          (mapAdicCompletionOfQuotients J I ei hei x)) = AdicCompletion.evalₐ J n x
        rw [mapAdicCompletionOfQuotients_eval, mapAdicCompletionOfQuotients_eval]
        exact (e n).apply_symm_apply _ }

@[simp]
theorem adicCompletionEquivOfQuotients_eval (x : AdicCompletion I A) (n : ℕ) :
    AdicCompletion.evalₐ J n (adicCompletionEquivOfQuotients I J e he x) =
      e n (AdicCompletion.evalₐ I n x) :=
  mapAdicCompletionOfQuotients_eval I J e he x n

end AdicCompletion

/-- The evaluation at level `n` of a completion has the expected kernel. -/
theorem ker_adicEval {A : Type*} [CommRing A] (I : Ideal A) (hI : I.FG) (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ I n).toRingHom =
      (I.map (algebraMap A (AdicCompletion I A))) ^ n := by
  ext x
  have heq : (I ^ n • ⊤ : Ideal A) = I ^ n := by simp
  have hinj := (Ideal.quotientEquivAlgOfEq A heq).injective
  change (Ideal.quotientEquivAlgOfEq A heq) (AdicCompletion.eval I A n x) = 0 ↔ _
  rw [← map_zero (Ideal.quotientEquivAlgOfEq A heq), hinj.eq_iff]
  change x ∈ (AdicCompletion.eval I A n).ker ↔ _
  rw [← AdicCompletion.pow_smul_top_eq_ker_eval hI, ← Ideal.map_pow]
  exact Iff.of_eq (congrArg (fun L : Submodule A (AdicCompletion I A) ↦ x ∈ L)
    (Ideal.smul_top_eq_map (I ^ n)))

/-- A compatible polynomial calculation modulo all powers of the maximal ideal gives
the formal power series isomorphism, with the designated parameters as its variables. -/
theorem powerSeriesOfPolynomialQuotients {k A : Type u} [Field k] [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] [Algebra k A] (t : Fin 2 → A)
    (hs : ∀ n : ℕ, Function.Surjective
      ((Ideal.Quotient.mk (maximalIdeal A ^ n)).comp (MvPolynomial.aeval (R := k) t).toRingHom))
    (hk : ∀ n : ℕ, RingHom.ker
      ((Ideal.Quotient.mk (maximalIdeal A ^ n)).comp (MvPolynomial.aeval (R := k) t).toRingHom) =
        MvPolynomial.idealOfVars (Fin 2) k ^ n) :
    ∃ S : MvPowerSeries (Fin 2) k ≃ₐ[k] AdicCompletion (maximalIdeal A) A,
      (∀ j, S (MvPowerSeries.X j) = algebraMap A (AdicCompletion (maximalIdeal A) A) (t j)) ∧
      Ideal.map S.toRingHom (maximalIdeal (MvPowerSeries (Fin 2) k)) =
        (maximalIdeal A).map (algebraMap A (AdicCompletion (maximalIdeal A) A)) := by
  let I := MvPolynomial.idealOfVars (Fin 2) k
  let m := maximalIdeal A
  let p := (MvPolynomial.aeval (R := k) t).toRingHom
  let f (n : ℕ) := (Ideal.Quotient.mk (m ^ n)).comp p
  let e (n : ℕ) : (MvPolynomial (Fin 2) k ⧸ I ^ n) ≃+* (A ⧸ m ^ n) :=
    (Ideal.quotientEquivAlgOfEq k (hk n).symm).toRingEquiv.trans
      ((f n).quotientKerEquivOfSurjective (hs n))
  have he (n : ℕ) (x : MvPolynomial (Fin 2) k) :
      e n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (p x) := by
    change (f n).quotientKerEquivOfSurjective (hs n)
      (Ideal.quotientEquivAlgOfEq k (hk n).symm (Ideal.Quotient.mk _ x)) = _
    rw [Ideal.quotientEquivAlgOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    rfl
  have hc (l n : ℕ) (h : l ≤ n) (x : MvPolynomial (Fin 2) k ⧸ I ^ n) :
      Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (e n x) =
        e l (Ideal.Quotient.factor (Ideal.pow_le_pow_right h) x) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [he, Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, he]
  let T := adicCompletionEquivOfQuotients I m e hc
  let S := (MvPowerSeries.toAdicCompletionAlgEquiv (Fin 2) k).toRingEquiv.trans T
  have polynomial (x : MvPolynomial (Fin 2) k) :
      S (x : MvPowerSeries (Fin 2) k) = AdicCompletion.of m A (p x) := by
    change T (MvPowerSeries.toAdicCompletion (Fin 2) k (x : MvPowerSeries (Fin 2) k)) = _
    rw [MvPowerSeries.toAdicCompletion_coe]
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [adicCompletionEquivOfQuotients_eval, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, he]
  have scalar (a : k) :
      S (algebraMap k (MvPowerSeries (Fin 2) k) a) = algebraMap k (AdicCompletion m A) a := by
    change S (MvPowerSeries.C a) = AdicCompletion.of m A (algebraMap k A a)
    rw [← MvPolynomial.coe_C, polynomial]
    congr 1
    exact MvPolynomial.aeval_C _ _
  let Salg : MvPowerSeries (Fin 2) k ≃ₐ[k] AdicCompletion m A :=
    { toRingEquiv := S, commutes' := scalar }
  refine ⟨Salg, fun j ↦ ?_, ?_⟩
  · change S (MvPowerSeries.X j) = AdicCompletion.of m A (t j)
    rw [← MvPolynomial.coe_X, polynomial]
    congr 1
    exact MvPolynomial.aeval_X _ _
  · change Ideal.map S.toRingHom (maximalIdeal _) = _
    exact (IsLocalRing.map_ringEquiv_maximalIdeal S).trans (AdicCompletion.maximalIdeal_eq_map (R := A))



section HomogeneousLayers

open MvPolynomial

variable {k : Type u} [CommRing k] {σ : Type v}
variable {R : ℕ → Type*} [∀ n, CommRing (R n)]
variable (f : ∀ n, MvPolynomial σ k →+* R n)
variable (s : ∀ n, R (n + 1) →+* R n)
variable (hs : ∀ n, (s n).comp (f (n + 1)) = f n)
variable (h₀ : ∀ x : R 0, x = 0)
variable (hS : ∀ (n : ℕ) (x : R (n + 1)), s n x = 0 →
    ∃ p : MvPolynomial σ k, p.IsHomogeneous n ∧ f (n + 1) p = x)
variable (hI : ∀ (n : ℕ) (p : MvPolynomial σ k), p.IsHomogeneous n →
    f (n + 1) p = 0 → p = 0)

private theorem sub_homogeneousComponent_mem_succ {n : ℕ} {p : MvPolynomial σ k}
    (hp : p ∈ idealOfVars σ k ^ n) :
    p - homogeneousComponent n p ∈ idealOfVars σ k ^ (n + 1) := by
  rw [mem_pow_idealOfVars_iff'] at hp ⊢
  intro d hd
  rw [coeff_sub, coeff_homogeneousComponent]
  by_cases heq : d.degree = n
  · simp [heq]
  · rw [ite_eq_right heq, hp d (by omega), sub_zero]

include hs h₀ hI in
private theorem ker_polynomialRestrictions (n : ℕ)
    (hN : ∀ n : ℕ, idealOfVars σ k ^ n ≤ RingHom.ker (f n)) :
    RingHom.ker (f n) = idealOfVars σ k ^ n := by
  induction n with
  | zero => simp [Ideal.eq_top_iff_one, h₀ (f 0 1)]
  | succ n ih =>
    refine le_antisymm ?_ (hN _)
    intro p hp
    change f (n + 1) p = 0 at hp
    have hprev : p ∈ idealOfVars σ k ^ n := by
      rw [← ih, RingHom.mem_ker, ← hs n, RingHom.comp_apply, hp, map_zero]
    have hsub := hN (n + 1) (sub_homogeneousComponent_mem_succ hprev)
    change f (n + 1) (p - homogeneousComponent n p) = 0 at hsub
    rw [map_sub, hp, zero_sub, neg_eq_zero] at hsub
    have he := hI n _ (homogeneousComponent_isHomogeneous n p) hsub
    simpa [he] using sub_homogeneousComponent_mem_succ hprev

include hs h₀ hS in
private theorem polynomialRestrictions_surjective (n : ℕ) : Function.Surjective (f n) := by
  induction n with
  | zero => exact fun x ↦ ⟨0, (map_zero _).trans (h₀ x).symm⟩
  | succ n ih =>
    intro x
    obtain ⟨p, hp⟩ := ih (s n x)
    have hd : s n (x - f (n + 1) p) = 0 := by
      rw [map_sub, ← RingHom.comp_apply, hs, hp, sub_self]
    obtain ⟨q, _, hq⟩ := hS n _ hd
    exact ⟨q + p, by rw [map_add, hq, sub_add_cancel]⟩

include hs h₀ hS hI in
/-- A bijective calculation on each homogeneous layer determines all finite polynomial
quotients by induction, using the compatible maps to the thickenings. -/
theorem polynomialRestrictionsOfHomogeneousLayers
    (hN : ∀ n : ℕ, idealOfVars σ k ^ n ≤ RingHom.ker (f n)) :
    (∀ n, Function.Surjective (f n)) ∧
      ∀ n, RingHom.ker (f n) = idealOfVars σ k ^ n :=
  ⟨polynomialRestrictions_surjective f s hs h₀ hS,
    fun n ↦ ker_polynomialRestrictions f s hs h₀ hI n hN⟩

end HomogeneousLayers

section DegreeOne

open MvPolynomial

variable {k : Type u} [CommRing k] {ι : Type*} [Fintype ι]

private def linearPolynomial (c : ι → k) : MvPolynomial ι k :=
  ∑ j, C (c j) * X j

private theorem linearPolynomial_isHomogeneous (c : ι → k) :
    (linearPolynomial c).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro j _
  simpa only [zero_add] using (isHomogeneous_C _ (c j)).mul (isHomogeneous_X k j)

private theorem coeff_linearPolynomial (c : ι → k) (j : ι) :
    (linearPolynomial c).coeff (Finsupp.single j 1) = c j := by
  classical
  simp only [linearPolynomial, coeff_sum, coeff_C_mul, coeff_X,
    Finsupp.single_left_inj one_ne_zero]
  simp

private theorem linearPolynomial_coeff {p : MvPolynomial ι k} (hp : p.IsHomogeneous 1) :
    linearPolynomial (fun j ↦ p.coeff (Finsupp.single j 1)) = p := by
  ext d
  by_cases h : d.degree = 1
  · have hd : d ∈ Set.range (fun j : ι ↦ Finsupp.single j (1 : ℕ)) := by
      rw [Finsupp.range_single_one]
      exact h
    obtain ⟨j, rfl⟩ := hd
    exact coeff_linearPolynomial _ j
  · rw [hp.coeff_eq_zero h, (linearPolynomial_isHomogeneous _).coeff_eq_zero h]

/-- The first homogeneous layer is described by the unique coefficients of the
coordinate variables. -/
theorem firstLayer_coordinates {B C₀ : Type*} [CommRing B] [CommRing C₀]
    (f : MvPolynomial ι k →+* B) (g : B →+* C₀)
    (hS : ∀ b : B, g b = 0 → ∃ p : MvPolynomial ι k, p.IsHomogeneous 1 ∧ f p = b)
    (hI : ∀ p : MvPolynomial ι k, p.IsHomogeneous 1 → f p = 0 → p = 0) :
    ∀ b : B, g b = 0 → ∃! c : ι → k, b = ∑ j, f (C (c j)) * f (X j) := by
  intro b hb
  obtain ⟨p, hp, hpb⟩ := hS b hb
  have hmap (c : ι → k) : f (linearPolynomial c) = ∑ j, f (C (c j)) * f (X j) := by
    simp [linearPolynomial, map_sum, map_mul]
  let c (j : ι) := p.coeff (Finsupp.single j 1)
  refine ⟨c, ?_, ?_⟩
  · change b = ∑ j, f (C (c j)) * f (X j)
    rw [← hmap, linearPolynomial_coeff hp, hpb]
  · intro d hd
    have hzero : f (linearPolynomial d - p) = 0 := by rw [map_sub, hmap, ← hd, hpb, sub_self]
    have heq : linearPolynomial d = p := sub_eq_zero.mp
      (hI _ ((linearPolynomial_isHomogeneous d).sub hp) hzero)
    funext j
    rw [← coeff_linearPolynomial d j, heq]

end DegreeOne

section Quotients

variable {P : Type*} [CommRing P] {X : Scheme.{u}} (I : Ideal P) (J : X.IdealSheafData)
variable (e : ∀ n : ℕ, (P ⧸ I ^ n) ≃+* Γ(thickening J n, ⊤))
variable (h : ∀ (m n : ℕ) (hmn : m ≤ n) (x : P ⧸ I ^ n),
    (thickeningTransition J hmn).appTop (e n x) =
      e m (Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) x))

include h in
private theorem completionToTower_compatible {m n : ℕ} (hmn : m ≤ n) (b : restrictionLimit J) :
    (Ideal.Quotient.factorPow I hmn) ((e n).symm (b.val n)) = (e m).symm (b.val m) := by
  apply (e m).injective
  change e m (Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) ((e n).symm (b.val n))) =
    e m ((e m).symm (b.val m))
  rw [← h m n hmn, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, b.property]

private def completionToTower : AdicCompletion I P →+* restrictionLimit J where
  toFun x := ⟨fun n ↦ e n (AdicCompletion.evalₐ I n x), by
    intro m n hmn
    change (thickeningTransition J hmn).appTop (e n (AdicCompletion.evalₐ I n x)) =
      e m (AdicCompletion.evalₐ I m x)
    rw [h m n hmn, adicEval_factor I hmn]⟩
  map_zero' := Subtype.ext (funext fun n ↦ by simp)
  map_one' := Subtype.ext (funext fun n ↦ by simp)
  map_add' x y := Subtype.ext (funext fun n ↦ by simp)
  map_mul' x y := Subtype.ext (funext fun n ↦ by simp)

/-- Compatible polynomial quotients assemble to the inverse limit of the actual thickenings. -/
def completionEquivOfThickeningQuotients : AdicCompletion I P ≃+* restrictionLimit J := by
  apply RingEquiv.ofBijective (completionToTower I J e h)
  constructor
  · intro x y he
    apply AdicCompletion.ext_evalₐ
    intro n
    exact (e n).injective (congrArg (fun b : restrictionLimit J ↦ b.val n) he)
  · intro b
    let p : restrictionLimit J →+* AdicCompletion I P := AdicCompletion.liftRingHom I
      (fun n ↦ (e n).symm.toRingHom.comp (restrictionEval J n))
      (fun hmn ↦ RingHom.ext (completionToTower_compatible I J e h hmn))
    refine ⟨p b, Subtype.ext (funext fun n ↦ ?_)⟩
    change e n (AdicCompletion.evalₐ I n (p b)) = b.val n
    dsimp only [p]
    rw [AdicCompletion.evalₐ_liftRingHom, RingHom.comp_apply]
    exact (e n).apply_symm_apply _

theorem completionEquivOfThickeningQuotients_eval (x : AdicCompletion I P) (n : ℕ) :
    restrictionEval J n (completionEquivOfThickeningQuotients I J e h x) =
      e n (AdicCompletion.evalₐ I n x) := rfl

end Quotients

section PolynomialTower

open MvPolynomial

variable {k : Type u} [Field k] {X : Scheme.{u}} {A : Type u} [CommRing A]
  [IsLocalRing A] [IsNoetherianRing A] [Algebra k A]
variable (J : X.IdealSheafData)

private theorem polynomialVariableIdeal_isMaximal (σ : Type*) :
    (idealOfVars σ k).IsMaximal := by
  have hker : RingHom.ker (constantCoeff (R := k) (σ := σ)) = idealOfVars σ k := by
    ext p
    rw [RingHom.mem_ker, ← pow_one (idealOfVars σ k), mem_pow_idealOfVars_iff']
    change p.coeff 0 = 0 ↔ _
    constructor
    · intro hp d hd
      have hd' : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
      simpa [hd'] using hp
    · intro h
      exact h 0 (by simp)
  rw [← hker, RingHom.ker_eq_comap_bot]
  exact Ideal.comap_isMaximal_of_surjective _ (fun x ↦ ⟨C x, by simp⟩)

theorem powerSeriesOfThickeningQuotients
    (b : A →+* restrictionLimit J)
    (e : AdicCompletion (maximalIdeal A) A ≃+* restrictionLimit J)
    (he : ∀ x : A, e (algebraMap A _ x) = b x)
    (t : Fin 2 → A)
    (hs : ∀ n : ℕ, Function.Surjective
      ((restrictionEval J n).comp (b.comp (aeval (R := k) t).toRingHom)))
    (hk : ∀ n : ℕ, RingHom.ker
      ((restrictionEval J n).comp (b.comp (aeval (R := k) t).toRingHom)) = idealOfVars (Fin 2) k ^ n) :
    ∃ S : MvPowerSeries (Fin 2) k ≃ₐ[k] AdicCompletion (maximalIdeal A) A,
      (∀ j, S (MvPowerSeries.X j) = algebraMap A _ (t j)) ∧
      ∀ n, RingHom.ker ((restrictionEval J n).comp e.toRingHom) =
        ((maximalIdeal A).map (algebraMap A _)) ^ n := by
  let P := MvPolynomial (Fin 2) k
  let I : Ideal P := idealOfVars (Fin 2) k
  let m := maximalIdeal A
  let p := b.comp (aeval (R := k) t).toRingHom
  let f (n : ℕ) := (restrictionEval J n).comp p
  let q (n : ℕ) : (P ⧸ I ^ n) ≃+* Γ(thickening J n, ⊤) :=
    (Ideal.quotientEquivAlgOfEq k (hk n).symm).toRingEquiv.trans
      ((f n).quotientKerEquivOfSurjective (hs n))
  have hq (n : ℕ) (x : P) : q n (Ideal.Quotient.mk _ x) = (p x).val n := by
    change (f n).quotientKerEquivOfSurjective (hs n)
      (Ideal.quotientEquivAlgOfEq k (hk n).symm (Ideal.Quotient.mk _ x)) = _
    rw [Ideal.quotientEquivAlgOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
    rfl
  have hc (m n : ℕ) (h : m ≤ n) (x : P ⧸ I ^ n) :
      (thickeningTransition J h).appTop (q n x) = q m (Ideal.Quotient.factor (Ideal.pow_le_pow_right h) x) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hq, Ideal.Quotient.factor_mk, hq]
    exact (p a).property m n h
  let U := completionEquivOfThickeningQuotients I J q hc
  let W := e.trans U.symm
  let V := MvPowerSeries.toAdicCompletionAlgEquiv (Fin 2) k
  let S := V.toRingEquiv.trans W.symm
  have hpoly (x : P) : S (x : MvPowerSeries (Fin 2) k) =
      algebraMap A (AdicCompletion m A) (aeval t x) := by
    apply e.injective
    change e (W.symm (V (x : MvPowerSeries (Fin 2) k))) = _
    rw [← U.apply_symm_apply (e (W.symm (V (x : MvPowerSeries (Fin 2) k))))]
    change U (W (W.symm (V (x : MvPowerSeries (Fin 2) k)))) = _
    rw [W.apply_symm_apply]
    rw [show V (x : MvPowerSeries (Fin 2) k) = AdicCompletion.of I P x from
      MvPowerSeries.toAdicCompletion_coe x, he]
    apply Subtype.ext
    funext n
    change (restrictionEval J n) (U (AdicCompletion.of I P x)) = (p x).val n
    rw [completionEquivOfThickeningQuotients_eval, AdicCompletion.evalₐ_of, hq]
  have hscalar (a : k) : S (algebraMap k (MvPowerSeries (Fin 2) k) a) =
      algebraMap k (AdicCompletion m A) a := by
    change S (MvPowerSeries.C a) = algebraMap A (AdicCompletion m A) (algebraMap k A a)
    rw [← MvPolynomial.coe_C, hpoly, aeval_C]
  let S' : MvPowerSeries (Fin 2) k ≃ₐ[k] AdicCompletion m A :=
    { toRingEquiv := S, commutes' := hscalar }
  refine ⟨S', fun j ↦ ?_, fun n ↦ ?_⟩
  · change S (MvPowerSeries.X j) = algebraMap A _ (t j)
    rw [← MvPolynomial.coe_X, hpoly, aeval_X]
  · have : I.IsMaximal := polynomialVariableIdeal_isMaximal (k := k) (Fin 2)
    let M := I.map (algebraMap P (AdicCompletion I P))
    have hM : M.IsMaximal := AdicCompletion.isMaximal_map_of_le I I le_rfl (idealOfVars_fg _ _)
    have hM' : (M.comap W.toRingHom).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective W.toRingHom W.surjective
    have heq := IsLocalRing.eq_maximalIdeal hM'
    have hkernel (x : AdicCompletion m A) :
        restrictionEval J n (e x) = 0 ↔ AdicCompletion.evalₐ I n (W x) = 0 := by
      have hW : U (W x) = e x := U.apply_symm_apply _
      rw [← hW, completionEquivOfThickeningQuotients_eval, ← map_zero (q n), (q n).injective.eq_iff]
    have hker : RingHom.ker ((restrictionEval J n).comp e.toRingHom) =
        (M ^ n).comap W.toRingHom := by
      ext x
      change restrictionEval J n (e x) = 0 ↔ W x ∈ M ^ n
      rw [hkernel]
      exact Iff.of_eq (congrArg (fun K : Ideal (AdicCompletion I P) ↦ W x ∈ K)
        (ker_adicEval I (idealOfVars_fg _ _) n))
    rw [hker]
    calc
      _ = (M ^ n).map W.symm.toRingHom := (Ideal.map_symm (I := M ^ n) W).symm
      _ = (M.comap W.toRingHom) ^ n := by
        rw [Ideal.map_pow]
        exact congrArg (· ^ n) (Ideal.map_symm (I := M) W)
      _ = _ := by rw [heq, AdicCompletion.maximalIdeal_eq_map]

end PolynomialTower

/-- Two maximal-ideal generators suffice for regularity in dimension two. -/
theorem regularLocalRing_of_two_parameters {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (hd : ringKrullDim A = 2) (t : Fin 2 → A)
    (ht : Ideal.span (Set.range t) = maximalIdeal A) : IsRegularLocalRing A := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have hc : (Set.range t).ncard ≤ 2 := by
    rw [← Set.image_univ]
    simpa using (Set.ncard_image_le (f := t) (Set.finite_univ : (Set.univ : Set (Fin 2)).Finite))
  have h := (Submodule.spanFinrank_span_le_ncard_of_finite (R := A) (Set.finite_range t)).trans hc
  rw [hd, ← ht]
  exact_mod_cast h

/-- Generators modulo the square of an ideal in a local ring generate the ideal. -/
theorem ideal_eq_of_generatesModuloSquare {R : Type*} [CommRing R] [IsLocalRing R]
    (D J : Ideal R) (hJ : J.FG) (hproper : J ≤ maximalIdeal R) (hD : D ≤ J)
    (hgen : J ≤ D ⊔ J ^ 2) : D = J := by
  apply hD.antisymm
  apply Submodule.le_of_le_smul_of_le_jacobson_bot (I := maximalIdeal R) hJ
  · exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  · refine hgen.trans (sup_le_sup_left ?_ D)
    rw [pow_two, smul_eq_mul]
    exact mul_le_mul' hproper le_rfl

section ParameterGeneration

variable {k A : Type u} [Field k] [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra k A]
variable {X : Scheme.{u}} {J : X.IdealSheafData}

/-- The power-kernel calculation identifies the kernels of all restriction maps
from the uncompleted local ring as well. -/
theorem ker_baseFamilyEval
    (b : A →+* restrictionLimit J)
    (e : AdicCompletion (maximalIdeal A) A ≃+* restrictionLimit J)
    (he : ∀ x : A, e (algebraMap A _ x) = b x)
    (hh : ∀ n, RingHom.ker ((restrictionEval J n).comp e.toRingHom) =
      (Ideal.map (algebraMap A _) (maximalIdeal A)) ^ n)
    (n : ℕ) :
    RingHom.ker ((restrictionEval J n).comp b) = maximalIdeal A ^ n := by
  ext x
  change restrictionEval J n (b x) = 0 ↔ x ∈ maximalIdeal A ^ n
  rw [← he]
  change algebraMap A (AdicCompletion (maximalIdeal A) A) x ∈
    RingHom.ker ((restrictionEval J n).comp e.toRingHom) ↔ _
  rw [hh, ← ker_adicEval _ (Ideal.fg_of_isNoetherianRing _)]
  change AdicCompletion.evalₐ (maximalIdeal A) n (AdicCompletion.of (maximalIdeal A) A x) = 0 ↔ _
  rw [AdicCompletion.evalₐ_of, Ideal.Quotient.eq_zero_iff_mem]

/-- A polynomial lift of every second-order restriction and the first-order polynomial
kernel make the two chosen functions generators of the maximal ideal. -/
theorem maximalIdeal_eq_span_of_polynomialRestrictions
    (b : A →+* restrictionLimit J)
    (hker : ∀ n, RingHom.ker ((restrictionEval J n).comp b) = maximalIdeal A ^ n)
    (t : Fin 2 → A)
    (hs : Function.Surjective
      ((restrictionEval J 2).comp (b.comp (MvPolynomial.aeval (R := k) t).toRingHom)))
    (hk : RingHom.ker ((restrictionEval J 1).comp
      (b.comp (MvPolynomial.aeval (R := k) t).toRingHom)) = MvPolynomial.idealOfVars (Fin 2) k) :
    Ideal.span (Set.range t) = maximalIdeal A := by
  let a := (MvPolynomial.aeval (R := k) t).toRingHom
  let D := Ideal.span (Set.range t)
  let m := maximalIdeal A
  have hmap : Ideal.map a (MvPolynomial.idealOfVars (Fin 2) k) = D := by
    have ht : (fun x ↦ a x) ∘ MvPolynomial.X = t :=
      funext (MvPolynomial.aeval_X t)
    rw [MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp]
    change Ideal.span (Set.range ((fun x ↦ a x) ∘ MvPolynomial.X)) = _
    rw [ht]
  have hDt : D ≤ m := by
    rw [Ideal.span_le, Set.range_subset_iff, ← pow_one m, ← hker 1]
    intro j
    have hx : MvPolynomial.X (R := k) j ∈
        RingHom.ker ((restrictionEval J 1).comp (b.comp a)) :=
      hk.symm ▸ Ideal.subset_span (Set.mem_range_self j)
    change restrictionEval J 1 (b (t j)) = 0
    change restrictionEval J 1 (b (a (MvPolynomial.X j))) = 0 at hx
    rwa [show a (MvPolynomial.X j) = t j from MvPolynomial.aeval_X t j] at hx
  apply ideal_eq_of_generatesModuloSquare _ _ (Ideal.fg_of_isNoetherianRing _) le_rfl hDt
  intro x hx
  obtain ⟨p, hp⟩ := hs (restrictionEval J 2 (b x))
  change restrictionEval J 2 (b (a p)) = restrictionEval J 2 (b x) at hp
  have hz : restrictionEval J 1 (b x) = 0 := by
    have hh : x ∈ RingHom.ker ((restrictionEval J 1).comp b) :=
      (hker 1).symm ▸ (show x ∈ m ^ 1 from by rwa [pow_one])
    exact hh
  have hpa : a p ∈ D := by
    have hp₁ : p ∈ RingHom.ker ((restrictionEval J 1).comp (b.comp a)) := by
      change (b (a p)).val 1 = 0
      rw [← (b (a p)).property 1 2 (by decide)]
      change (thickeningTransition J (by decide : 1 ≤ 2)).appTop (restrictionEval J 2 (b (a p))) = 0
      rw [hp]
      exact ((b x).property 1 2 (by decide)).trans hz
    rw [← hmap]
    exact Ideal.mem_map_of_mem _ (hk ▸ hp₁)
  have hxpa : x - a p ∈ m ^ 2 := by
    rw [← hker 2, RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr hp.symm
  rw [← sub_add_cancel x (a p)]
  exact (D ⊔ m ^ 2).add_mem ((le_sup_right : m ^ 2 ≤ D ⊔ m ^ 2) hxpa)
    ((le_sup_left : D ≤ D ⊔ m ^ 2) hpa)

end ParameterGeneration

/-- The morphism from the spectrum of the stalk to the scheme is flat by affine localization. -/
theorem flat_fromSpecStalk (Y : Scheme.{u}) (z : Y) : Flat (Y.fromSpecStalk z) := by
  obtain ⟨U, hU, hz, _⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show z ∈ (⊤ : Y.Opens) from trivial)
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hz]
  unfold IsAffineOpen.fromSpecStalk
  let a := Y.presheaf.germ U z hz
  let : Algebra Γ(Y, U) (Y.presheaf.stalk z) := a.hom.toAlgebra
  have := hU.isLocalization_stalk ⟨z, hz⟩
  have : Flat (Spec.map a) := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _
      (hU.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl))
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  change Flat (Spec.map a ≫ hU.fromSpec)
  infer_instance

/-- The global functions on the base change to the spectrum of a stalk
are the stalk itself if the proper morphism has isomorphic structure map. -/
theorem isIso_localGlobalBaseMap {X Y : Scheme.{u}} (g : X ⟶ Y) (z : Y)
    [IsProper g] [IsIso (structureMap g)] :
    IsIso (globalBaseMap (localProjection g z)) := by
  let f := Y.fromSpecStalk z
  let a := pullback.fst g f
  let b := localProjection g z
  let H : IsPullback a b g f := IsPullback.of_hasPullback g f
  obtain ⟨U, hU, hz, _⟩ := Opens.isBasis_iff_nbhd.mp Y.isBasis_affineOpens
    (show z ∈ (⊤ : Y.Opens) from trivial)
  have hpre : f ⁻¹ᵁ U = ⊤ := by
    apply top_unique
    intro s _
    have hs : f s ⤳ z := by
      have h : f s ∈ Set.range (Y.fromSpecStalk z) := ⟨s, rfl⟩
      rwa [Scheme.range_fromSpecStalk] at h
    exact hs.mem_open U.isOpen hz
  have hs : (⊤ : (Spec (Y.presheaf.stalk z)).Opens) ≤ f ⁻¹ᵁ U :=
    hpre.ge
  have ht : (⊤ : (localModel g z).Opens) = a ⁻¹ᵁ (g ⁻¹ᵁ U) ⊓ b ⁻¹ᵁ ⊤ := by
    rw [← Scheme.Hom.comp_preimage, H.w, Scheme.Hom.comp_preimage, hpre]
    simp
  let : Flat f := flat_fromSpecStalk Y z
  let : IsIso (g.app U) := by
    have h := (TopCat.Sheaf.forget CommRingCat Y.toTopCat).map_isIso (structureMap g)
    exact (NatTrans.isIso_iff_isIso_app _).mp h (Opposite.op U)
  let : IsIso (g.appLE U (g ⁻¹ᵁ U) le_rfl) := by
    rw [g.appLE_eq_app]
    infer_instance
  let p := pushoutSection H hs (le_rfl : g ⁻¹ᵁ U ≤ g ⁻¹ᵁ U) ht
  have : IsIso p :=
    isIso_pushoutSection_of_isQuasiSeparated_of_flat_right H hs le_rfl ht hU
      (isAffineOpen_top _) (g.isCompact_preimage hU.isCompact)
      (g.isQuasiSeparated_preimage hU.isQuasiSeparated)
  have hb : pushout.inr _ _ ≫ p = b.appTop := by
    dsimp only [p, pushoutSection]
    rw [pushout.inr_desc]
    exact b.appLE_eq_app (U := ⊤)
  let : IsIso b.appTop := hb ▸ (inferInstance : IsIso (pushout.inr _ _ ≫ p))
  rw [globalBaseMap_eq]
  infer_instance

/-- The scalar map of the local ring gives the same structure morphism as
the composition from the spectrum of the stalk to the original field. -/
theorem stalkAlgebra_specMap {k : Type u} [Field k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of k)) (z : Y) :
    letI := stalkAlgebra q z
    Spec.map (CommRingCat.ofHom (algebraMap k (Y.presheaf.stalk z))) =
      Y.fromSpecStalk z ≫ q := by
  have hq : q = Y.toSpecΓ ≫ Spec.map (globalBaseMap q) := by
    rw [globalBaseMap_eq, Spec.map_comp, ← Scheme.toSpecΓ_naturality_assoc,
      ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.comp_id]
  calc
    _ = Spec.map (globalBaseMap q ≫ Y.presheaf.germ ⊤ z trivial) := rfl
    _ = Y.fromSpecStalk z ≫ (Y.toSpecΓ ≫ Spec.map (globalBaseMap q)) := by
      rw [Spec.map_comp, ← Scheme.fromSpecStalk_toSpecΓ, Category.assoc]
    _ = _ := congrArg (Y.fromSpecStalk z ≫ ·) hq.symm

set_option backward.isDefEq.respectTransparency false in
theorem localProjection_over_base {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y) (z : Y)
    (h : g ≫ q = p) :
    letI := stalkAlgebra q z
    localProjection g z ≫ Spec.map (CommRingCat.ofHom (algebraMap k (Y.presheaf.stalk z))) =
      pullback.fst g (Y.fromSpecStalk z) ≫ p := by
  rw [stalkAlgebra_specMap q z, ← Category.assoc]
  change (pullback.snd g (Y.fromSpecStalk z) ≫ Y.fromSpecStalk z) ≫ q = _
  rw [← pullback.condition, Category.assoc, h]

theorem scalarRestriction_eq {k : Type u} [Field k] {X : Scheme.{u}} {A : CommRingCat.{u}}
    (F : X ⟶ Spec A) (J : X.IdealSheafData) (n : ℕ) (φ : CommRingCat.of k ⟶ A)
    (a : k) :
    globalBaseMap (thickeningι J n ≫ F ≫ Spec.map φ) a =
      baseRestriction F J n (φ a) := by
  have he : globalBaseMap (thickeningι J n ≫ F ≫ Spec.map φ) =
      φ ≫ globalBaseMap (thickeningι J n ≫ F) := by
    rw [← Category.assoc, globalBaseMap_eq, globalBaseMap_eq, Scheme.Hom.comp_appTop,
      ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  exact congrArg (fun f : CommRingCat.of k ⟶ _ ↦ f a) he

/-- For maps between affine schemes, equality of the kernels of the ring maps
gives equality of the defining ideal sheaves. -/
theorem ker_specMap_eq_of_ringKer_eq {A B C : CommRingCat.{u}}
    (f : A ⟶ B) (g : A ⟶ C) (h : RingHom.ker f.hom = RingHom.ker g.hom) :
    (Spec.map f).ker = (Spec.map g).ker := by
  rw [Scheme.ker_of_isAffine, Scheme.ker_of_isAffine]
  congr 1
  ext x
  simp only [RingHom.mem_ker]
  have hf := congrArg (fun t : Γ(Spec A, ⊤) ⟶ B ↦ t x) (Scheme.ΓSpecIso_naturality f)
  have hg := congrArg (fun t : Γ(Spec A, ⊤) ⟶ C ↦ t x) (Scheme.ΓSpecIso_naturality g)
  change (Scheme.ΓSpecIso B).hom ((Spec.map f).appTop x) = f ((Scheme.ΓSpecIso A).hom x) at hf
  change (Scheme.ΓSpecIso C).hom ((Spec.map g).appTop x) = g ((Scheme.ΓSpecIso A).hom x) at hg
  have h1 : (Spec.map f).appTop x = 0 ↔ f ((Scheme.ΓSpecIso A).hom x) = 0 := by
    rw [← hf]
    exact (map_eq_zero_iff (Scheme.ΓSpecIso B).hom.hom
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso B).hom).1).symm
  have h2 : (Spec.map g).appTop x = 0 ↔ g ((Scheme.ΓSpecIso A).hom x) = 0 := by
    rw [← hg]
    exact (map_eq_zero_iff (Scheme.ΓSpecIso C).hom.hom
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso C).hom).1).symm
  exact h1.trans ((Iff.of_eq (congrArg (fun I : Ideal A ↦ (Scheme.ΓSpecIso A).hom x ∈ I) h)).trans
    h2.symm)

/-- Agreement modulo the square of a nilpotent thickening determines the ideal. -/
theorem ideal_eq_of_square_and_power {R : Type*} [CommRing R]
    (I J : Ideal R) (a : ℕ) (hIJ : I ≤ J) (hpow : J ^ a ≤ I)
    (hsq : J ≤ I ⊔ J ^ 2) : I = J := by
  apply hIJ.antisymm
  let π := Ideal.Quotient.mk I
  let P := J.map π
  have hnil : P ^ a = ⊥ := by
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    change J ^ a ≤ RingHom.ker (Ideal.Quotient.mk I)
    rw [Ideal.mk_ker]
    exact hpow
  have hs : P ≤ P ^ 2 := by
    have hπ : Ideal.map π I = ⊥ := Ideal.map_quotient_self I
    have h := Ideal.map_mono (f := π) hsq
    rwa [Ideal.map_sup, hπ, bot_sup_eq, Ideal.map_pow] at h
  have hle (n : ℕ) : P ≤ P ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      exact (hs.trans_eq (pow_two P)).trans (mul_le_mul' ih le_rfl)
  have hbot : J.map π = ⊥ := eq_bot_iff.mpr ((hle a).trans_eq hnil)
  have h : J ≤ RingHom.ker (Ideal.Quotient.mk I) :=
    (Ideal.map_eq_bot_iff_le_ker π).mp hbot
  rwa [Ideal.mk_ker] at h

/-- Apply the square and power criterion on every affine open. -/
theorem idealSheaf_eq_of_square_and_power {X : Scheme.{u}} (I J : X.IdealSheafData)
    (a : ℕ) (hIJ : I ≤ J) (hpow : J ^ a ≤ I)
    (hsq : J ≤ I ⊔ J ^ 2) : I = J := by
  ext U : 2
  exact ideal_eq_of_square_and_power _ _ a (hIJ U) (hpow U) (hsq U)

/-- Constants surject onto the residue field of a rational point. -/
private theorem rational_residue_surjective {k : Type u} [Field k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of k)) (y : Spec (.of k) ⟶ Y) (h : y ≫ q = 𝟙 _) :
    letI := SchemeFoundations.Specs.IntegralSchemeDimension.residueFieldAlgebra q (y (closedPoint k))
    Function.Surjective (algebraMap k (Y.residueField (y (closedPoint k)))) := by
  let c : Spec (CommRingCat.of k) := closedPoint k
  let eval := (Scheme.ΓSpecIso (.of k)).inv ≫ q.appTop ≫ Y.Γevaluation (y c)
  let r := y.residueFieldMap c ≫ (Scheme.Spec.residueFieldIsoOfField c).hom
  have he : eval ≫ r = 𝟙 _ := by
    dsimp only [eval, r]
    simp only [Category.assoc]
    rw [Scheme.Γevaluation_naturality_assoc]
    rw [← Scheme.Hom.comp_appTop_assoc, h]
    simp [Scheme.Spec.residueFieldIsoOfField]
  intro x
  refine ⟨r x, r.hom.injective ?_⟩
  change r (eval (r x)) = r x
  rw [← CommRingCat.comp_apply, he]
  rfl

/-- A rational point of an integral finite-type surface has local dimension two. -/
theorem rationalPoint_stalkDimension {k : Type u} [Field k] {Y : Scheme.{u}}
    [IsIntegral Y] (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q]
    (y : Spec (.of k) ⟶ Y) (hy : y ≫ q = 𝟙 _) (hY : topologicalKrullDim Y = 2) :
    ringKrullDim (Y.presheaf.stalk (y (closedPoint k))) = 2 := by
  let z := y (closedPoint k)
  let := SchemeFoundations.Specs.IntegralSchemeDimension.residueFieldAlgebra q z
  have hs := rational_residue_surjective q y hy
  let : Algebra.IsAlgebraic k (Y.residueField z) := ⟨by
    intro x
    obtain ⟨a, rfl⟩ := hs x
    exact isAlgebraic_algebraMap a⟩
  obtain ⟨d, h, r, hd, hh, hr, hdhr⟩ :=
    SchemeFoundations.IntegralSchemeDimension.stalk_dimension k Y q z
  have hr0 : r = 0 := by simpa [trdeg_eq_zero] using hr.symm
  subst r
  simp only [Nat.add_zero] at hdhr
  subst d
  exact hh.trans (hd.symm.trans hY)

set_option backward.isDefEq.respectTransparency false in
/-- A rational closed point is a closed immersion. -/
theorem rationalPoint_isClosedImmersion {k : Type u} [Field k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of k)) (y : Spec (.of k) ⟶ Y)
    (hy : y ≫ q = 𝟙 _) (hc : IsClosed ({y (closedPoint k)} : Set Y)) :
    IsClosedImmersion y := by
  let r := Y.descResidueField (Scheme.stalkClosedPointTo y)
  have hs : Function.Surjective r.hom := by
    have hs' (f : Spec (.of k) ⟶ Spec (.of k)) (h : f = 𝟙 _) :
        Function.Surjective (Scheme.stalkClosedPointTo f).hom := by
      subst f
      let : IsIso (Scheme.stalkClosedPointTo (𝟙 (Spec (.of k)))) := by
        let c : Spec (CommRingCat.of k) := closedPoint k
        change IsIso ((𝟙 (Spec (.of k)) : Spec (.of k) ⟶ Spec (.of k)).stalkMap c ≫
          (stalkClosedPointIso (.of k)).hom)
        rw [Scheme.Hom.stalkMap_id]
        exact (inferInstance : IsIso (𝟙 _ ≫ (stalkClosedPointIso (.of k)).hom))
      exact (ConcreteCategory.bijective_of_isIso (Scheme.stalkClosedPointTo (𝟙 _))).2
    intro a
    obtain ⟨b, hb⟩ := hs' (y ≫ q) hy a
    refine ⟨Y.residue _ (q.stalkMap _ b), ?_⟩
    rw [← CommRingCat.comp_apply]
    change (Y.residue _ ≫ Y.descResidueField (Scheme.stalkClosedPointTo y)) _ = _
    rw [Scheme.residue_descResidueField]
    have he := Scheme.stalkClosedPointTo_comp y q
    exact (congrArg (fun f : (Spec (.of k)).presheaf.stalk ((y ≫ q) (closedPoint k)) ⟶
      CommRingCat.of k => f b) he).symm.trans hb
  let : IsIso r := (RingEquiv.ofBijective r.hom ⟨r.hom.injective, hs⟩).toCommRingCatIso.isIso_hom
  rw [IsClosedImmersion.iff_isPreimmersion]
  constructor
  · rw [← Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k Y y]
    have : IsIso (Spec.map r) := by
      change IsIso (Scheme.Spec.map r.op)
      infer_instance
    infer_instance
  · convert hc using 1
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      have : c = closedPoint k := Subsingleton.elim _ _
      simp [this]
    · intro hx
      exact ⟨closedPoint k, (Set.mem_singleton_iff.mp hx).symm⟩

/-- When a closed immersion from a reduced scheme has the support of an ideal,
its defining ideal is the radical of that ideal. -/
theorem radical_eq_ker_of_support {X E : Scheme.{u}} (I : X.IdealSheafData)
    (i : E ⟶ X) [IsClosedImmersion i] [IsReduced E]
    (h : (I.support : Set X) = Set.range i) :
    I.radical = i.ker := by
  have hs : I.support = i.ker.support := by
    ext1
    rw [Scheme.Hom.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq, h]
  rw [← Scheme.IdealSheafData.vanishingIdeal_support, hs,
    Scheme.IdealSheafData.vanishingIdeal_support]
  ext U : 2
  rw [Scheme.IdealSheafData.radical_ideal, Scheme.Hom.ker_apply]
  exact ((RingHom.ker_isRadical_iff_reduced_of_surjective
    (i.app_surjective U U.2)).mpr inferInstance).radical

/-- The ideal of a reduced contracted curve is the radical of the scheme-theoretic fibre. -/
theorem contractionFiber_radical {k : Type u} [Field k] {X E Y : Scheme.{u}}
    (i : E ⟶ X) [IsClosedImmersion i] [IsReduced E]
    (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y) (y : Spec (.of k) ⟶ Y)
    (h : IsContractionPoint i q g y) :
    (y.ker.comap g).radical = i.ker := by
  let : IsClosedImmersion y := rationalPoint_isClosedImmersion q y h.over h.closed
  apply radical_eq_ker_of_support _ i
  have hr : Set.range y = {y (closedPoint k)} := by
    ext x
    constructor
    · rintro ⟨c, rfl⟩
      have : c = closedPoint k := Subsingleton.elim _ _
      simp [this]
    · intro hx
      exact ⟨closedPoint k, (Set.mem_singleton_iff.mp hx).symm⟩
  rw [Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
    Scheme.Hom.support_ker, y.isClosedEmbedding.isClosed_range.closure_eq, hr, h.fiber]

set_option backward.isDefEq.respectTransparency false in
private theorem ideal_le_of_affineCover {X : Scheme.{u}} (I J : X.IdealSheafData)
    (cover : X.OpenCover) [hAff : ∀ j, IsAffine (cover.X j)]
    (h : ∀ j, I.ideal ⟨(cover.f j).opensRange, isAffineOpen_opensRange (cover.f j)⟩ ≤
      J.ideal ⟨(cover.f j).opensRange, isAffineOpen_opensRange (cover.f j)⟩) :
    I ≤ J := by
  rw [← J.ker_subschemeι,
    ← J.subschemeι.iInf_ker_openCover_map_comp (cover.pullback₁ J.subschemeι)]
  refine le_iInf fun j₀ ↦ ?_
  let j : cover.I₀ := j₀
  change I ≤ (pullback.fst J.subschemeι (cover.f j) ≫ J.subschemeι).ker
  rw [pullback.condition, Scheme.Hom.ker_comp, Scheme.IdealSheafData.le_map_iff_comap_le]
  rw [← Scheme.Hom.ker_comp_of_isIso (pullbackSymmetry J.subschemeι (cover.f j)).inv,
    pullbackSymmetry_inv_comp_snd, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    J.ker_subschemeι]
  let : IsAffine (cover.X j) := hAff j
  apply Scheme.IdealSheafData.le_of_isAffine
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  apply Ideal.comap_mono
  have hu (h₁ : IsAffineOpen ((cover.f j) ''ᵁ ⊤)) :
      (⟨(cover.f j) ''ᵁ ⊤, h₁⟩ : X.affineOpens) =
        ⟨(cover.f j).opensRange, isAffineOpen_opensRange (cover.f j)⟩ :=
    Subtype.ext (cover.f j).image_top_eq_opensRange
  rw [hu]
  exact h j

set_option backward.isDefEq.respectTransparency false in
/-- A radical ideal sheaf on a Noetherian scheme has a power in the original ideal. -/
theorem exists_radicalPower_le {X : Scheme.{u}} [IsNoetherian X] (I : X.IdealSheafData) :
    ∃ a : ℕ, 0 < a ∧ I.radical ^ a ≤ I := by
  classical
  let cover := X.affineCover.finiteSubcover
  let : ∀ j, IsAffine (cover.X j) := fun j ↦ by
    exact Scheme.isAffine_affineCover X (X.affineCover.idx j.1)
  let U (j : cover.I₀) : X.affineOpens :=
    ⟨(cover.f j).opensRange, isAffineOpen_opensRange (cover.f j)⟩
  have hn (j : cover.I₀) : ∃ n, ((I.ideal (U j)).radical) ^ n ≤ I.ideal (U j) := by
    let : IsNoetherianRing Γ(X, (U j).1) := IsLocallyNoetherian.component_noetherian (U j)
    exact Ideal.exists_radical_pow_le_of_fg _ (Ideal.fg_of_isNoetherianRing _)
  choose n hn using hn
  let a := (Finset.univ.sup n).succ
  refine ⟨a, Nat.succ_pos _, ideal_le_of_affineCover _ _ cover ?_⟩
  intro j
  change (I.ideal (U j)).radical ^ a ≤ I.ideal (U j)
  exact (Ideal.pow_le_pow_right
    ((Finset.le_sup (f := n) (Finset.mem_univ j)).trans (Nat.le_succ _))).trans (hn j)

set_option backward.isDefEq.respectTransparency false in
/-- The contracted curve itself survives passage to the spectrum of the local ring. -/
theorem localCurve {k : Type u} [Field k] {X E Y : Scheme.{u}}
    (i : E ⟶ X) [IsClosedImmersion i] [IsReduced E]
    (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y) (y : Spec (.of k) ⟶ Y)
    (h : IsContractionPoint i q g y) :
    let z := y (closedPoint k)
    ∃ j : E ⟶ localModel g z,
      IsClosedImmersion j ∧ j ≫ pullback.fst g (Y.fromSpecStalk z) = i ∧
      j.ker = curveIdeal i g z := by
  let z := y (closedPoint k)
  let S := Spec (Y.presheaf.stalk z)
  let a := pullback.fst g (Y.fromSpecStalk z)
  let yA : Spec (.of k) ⟶ S := Spec.map (Scheme.stalkClosedPointTo y)
  let : IsClosedImmersion y := rationalPoint_isClosedImmersion q y h.over h.closed
  have hle : y.ker ≤ (i ≫ g).ker := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.le_map_iff_comap_le,
      ← contractionFiber_radical i q g y h]
    exact Scheme.IdealSheafData.le_radical _
  let l := IsClosedImmersion.lift y (i ≫ g) hle
  have he : i ≫ g = (l ≫ yA) ≫ Y.fromSpecStalk z := by
    rw [Category.assoc, Scheme.Spec_stalkClosedPointTo_fromSpecStalk, IsClosedImmersion.lift_fac]
  let j := pullback.lift i (l ≫ yA) he
  have hj : j ≫ a = i := pullback.lift_fst _ _ _
  have ha : Mono a := by
    change Mono (pullback.fst g (Y.fromSpecStalk z))
    infer_instance
  have pb : IsPullback j (𝟙 E) a i :=
    IsPullback.of_vert_isIso_mono ⟨by simpa using hj⟩
  have hje : j = pb.isoPullback.hom ≫ pullback.fst a i := pb.isoPullback_hom_fst.symm
  refine ⟨j, ?_, hj, ?_⟩
  · rw [hje]
    infer_instance
  · rw [hje, Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]

abbrev extendedIdeal {A : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec A) (I : Ideal A) : X.IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (I.map (Specs.SchemeFoundations.FormalFunctions.globalBaseMap f).hom)

section FormalFunctions

open private thickening_ker_affine from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FormalFunctions
open Specs.SchemeFoundations.ReesCohomologyFiniteness (baseSection)

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) (I : Ideal A)

private theorem baseSection_eq_restrict (U : X.Opens) :
    baseSection f U = Specs.SchemeFoundations.FormalFunctions.globalBaseMap f ≫
      X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op := by
  rw [globalBaseMap_eq, baseSection, Category.assoc]
  congr 1

private theorem extendedIdeal_pow (n : ℕ) :
    extendedIdeal f (I ^ n) = extendedIdeal f I ^ n := by
  ext U : 2
  change (extendedIdeal f (I ^ n)).ideal U = (extendedIdeal f I).ideal U ^ n
  rw [Scheme.IdealSheafData.ofIdealTop_ideal, Scheme.IdealSheafData.ofIdealTop_ideal]
  rw [Ideal.map_pow, Ideal.map_pow]

private theorem formalThickening_ker (n : ℕ) :
    (Specs.SchemeFoundations.FormalFunctions.thickeningι f I n).ker =
      (extendedIdeal f I) ^ n := by
  rw [← extendedIdeal_pow]
  ext U : 2
  rw [Scheme.Hom.ker_apply, thickening_ker_affine f I n U.2, baseSection_eq_restrict]
  simp only [extendedIdeal, Scheme.IdealSheafData.ofIdealTop_ideal,
    CommRingCat.hom_comp, Ideal.map_map]

private def formalThickeningComparison (n : ℕ) :
    thickening (extendedIdeal f I) n ≅ Specs.SchemeFoundations.FormalFunctions.thickening f I n := by
  let i := Specs.SchemeFoundations.FormalFunctions.thickeningι f I n
  let j := thickeningι (extendedIdeal f I) n
  let : IsClosedImmersion i := inferInstanceAs
    (IsClosedImmersion (pullback.fst f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))))))
  let : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion ((extendedIdeal f I ^ n).subschemeι))
  have h : i.ker = j.ker := (formalThickening_ker f I n).trans
    (Scheme.IdealSheafData.ker_subschemeι _).symm
  let a := IsClosedImmersion.lift i j h.le
  let : IsIso a := IsClosedImmersion.isIso_of_ker_eq j i a
    (IsClosedImmersion.lift_fac _ _ _) h.symm
  exact asIso a

set_option maxHeartbeats 800000 in
private theorem formalThickeningComparison_ι (n : ℕ) :
    (formalThickeningComparison f I n).hom ≫
      Specs.SchemeFoundations.FormalFunctions.thickeningι f I n =
      thickeningι (extendedIdeal f I) n :=
  IsClosedImmersion.lift_fac _ _ _

private theorem formalThickeningComparison_naturality {m n : ℕ} (h : m ≤ n) :
    (formalThickeningComparison f I m).hom ≫
      Specs.SchemeFoundations.FormalFunctions.thickeningTransition f I h =
      thickeningTransition (extendedIdeal f I) h ≫ (formalThickeningComparison f I n).hom := by
  let i := Specs.SchemeFoundations.FormalFunctions.thickeningι f I n
  let : Mono i := inferInstanceAs
    (Mono (pullback.fst f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))))))
  rw [← cancel_mono i]
  simp only [i, Category.assoc, formalThickeningComparison_ι,
    Specs.SchemeFoundations.FormalFunctions.thickeningTransition_ι]
  exact (inclusion_subschemeι _).symm

private def formalRestrictionMap :
    Specs.SchemeFoundations.FormalFunctions.structureLimit f I →+*
      restrictionLimit (extendedIdeal f I) where
  toFun x := ⟨fun n ↦ (formalThickeningComparison f I n).hom.appTop (x.val n), by
    intro m n h
    change (thickeningTransition (extendedIdeal f I) h).appTop
      ((formalThickeningComparison f I n).hom.appTop (x.val n)) =
      (formalThickeningComparison f I m).hom.appTop (x.val m)
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← formalThickeningComparison_naturality f I h, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, x.property m n h]⟩
  map_one' := Subtype.ext (funext fun n ↦ map_one (formalThickeningComparison f I n).hom.appTop.hom)
  map_zero' := Subtype.ext (funext fun n ↦ map_zero (formalThickeningComparison f I n).hom.appTop.hom)
  map_add' x y :=
    Subtype.ext (funext fun n ↦ map_add (formalThickeningComparison f I n).hom.appTop.hom _ _)
  map_mul' x y :=
    Subtype.ext (funext fun n ↦ map_mul (formalThickeningComparison f I n).hom.appTop.hom _ _)

private theorem formalThickeningComparison_isIso_appTop (n : ℕ) :
    IsIso (formalThickeningComparison f I n).hom.appTop := by
  change IsIso ((formalThickeningComparison f I n).hom.app ⊤)
  infer_instance

private def formalRestrictionEquiv :
    Specs.SchemeFoundations.FormalFunctions.structureLimit f I ≃+*
      restrictionLimit (extendedIdeal f I) := by
  let H := formalRestrictionMap f I
  apply RingEquiv.ofBijective H
  constructor
  · intro x y e
    apply Subtype.ext
    funext n
    have := formalThickeningComparison_isIso_appTop f I n
    exact (ConcreteCategory.bijective_of_isIso (formalThickeningComparison f I n).hom.appTop).1
      (congrArg (fun s : restrictionLimit (extendedIdeal f I) ↦ s.val n) e)
  · intro x
    let z n := (formalThickeningComparison f I n).inv.appTop (x.val n)
    have hz (m n : ℕ) (h : m ≤ n) :
        (Specs.SchemeFoundations.FormalFunctions.thickeningTransition f I h).appTop (z n) = z m := by
      let E := formalThickeningComparison f I
      have hInv : Specs.SchemeFoundations.FormalFunctions.thickeningTransition f I h ≫ (E n).inv =
          (E m).inv ≫ thickeningTransition (extendedIdeal f I) h := by
        apply (cancel_mono (E n).hom).mp
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rw [← formalThickeningComparison_naturality f I h]
        simp [E]
      change (Specs.SchemeFoundations.FormalFunctions.thickeningTransition f I h).appTop
        ((E n).inv.appTop (x.val n)) = (E m).inv.appTop (x.val m)
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, hInv, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, x.property m n h]
    refine ⟨⟨z, hz⟩, Subtype.ext (funext fun n ↦ ?_)⟩
    change (formalThickeningComparison f I n).hom.appTop
      ((formalThickeningComparison f I n).inv.appTop (x.val n)) = x.val n
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id,
      Scheme.Hom.id_appTop, CommRingCat.id_apply]

/-- Apply degree-zero formal functions and pass from the extended ideal to any
cofinal ideal on the same scheme. The comparison restricts base functions canonically. -/
theorem completionEquivRestrictionLimit
    [IsNoetherianRing A] [IsProper f]
    [IsIso (Specs.SchemeFoundations.FormalFunctions.globalBaseMap f)]
    (J : X.IdealSheafData) (hIJ : extendedIdeal f I ≤ J)
    (a : ℕ) (ha : 0 < a) (hJI : J ^ a ≤ extendedIdeal f I) :
    ∃ e : AdicCompletion I A ≃+* restrictionLimit J,
      ∀ (z : AdicCompletion I A) (n : ℕ) (x : A),
        AdicCompletion.evalₐ I n z = Ideal.Quotient.mk (I ^ n) x →
        restrictionEval J n (e z) = baseRestriction f J n x := by
  let G := Specs.SchemeFoundations.FormalFunctions.globalBaseMap f
  let e₀ := RingEquiv.ofBijective G.hom (ConcreteCategory.bijective_of_isIso G)
  let K := I.map G.hom
  let q (n : ℕ) : (A ⧸ I ^ n) ≃+* (Γ(X, ⊤) ⧸ K ^ n) :=
    Ideal.quotientEquiv _ _ e₀ (Ideal.map_pow G.hom I n).symm
  have hq (m n : ℕ) (hmn : m ≤ n) (x : A ⧸ I ^ n) :
      Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) (q n x) =
        q m (Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) x) := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  let T := adicCompletionEquivOfQuotients I K q hq
  obtain ⟨F, hF⟩ := _root_.SchemeFoundations.FormalFunctions.formalFunctionsRing f I
  let H := formalRestrictionEquiv f I
  let C := cofinalRestrictionEquiv hIJ a ha hJI
  refine ⟨((T.trans F).trans H).trans C, ?_⟩
  intro z n x hz
  let h := pow_le_pow_left' hIJ n
  change (inclusion h).appTop ((formalThickeningComparison f I n).hom.appTop
    ((F (T z)).val n)) = baseRestriction f J n x
  have hx :
      AdicCompletion.evalₐ K n (T z) = Ideal.Quotient.mk (K ^ n) (G x) := by
    rw [adicCompletionEquivOfQuotients_eval, hz]
    exact Ideal.quotientEquiv_mk _ _ _ _ _
  let i := Specs.SchemeFoundations.FormalFunctions.thickeningι f I n
  let α := (formalThickeningComparison f I n).hom
  have hcomm : inclusion h ≫ α ≫ i = thickeningι J n := by
    rw [show α ≫ i = thickeningι (extendedIdeal f I) n from
      formalThickeningComparison_ι f I n]
    exact inclusion_subschemeι h
  have htop := congrArg Scheme.Hom.appTop hcomm
  simp only [Scheme.Hom.comp_appTop, ← Category.assoc] at htop
  rw [hF _ _ _ hx]
  change ((i.appTop ≫ α.appTop) ≫ (inclusion h).appTop) (G x) = _
  rw [htop]
  simp only [G, baseRestriction, globalBaseMap_eq, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- Pulling back the closed point of a local base gives the ideal extended from its
maximal ideal. -/
theorem comap_ker_of_local_field_map [IsLocalRing A] {k : Type u} [Field k]
    (a : A ⟶ CommRingCat.of k) [IsLocalHom a.hom] :
    (Spec.map a).ker.comap f = extendedIdeal f (maximalIdeal A) := by
  let m := maximalIdeal A
  let b := CommRingCat.ofHom (Ideal.Quotient.mk (m ^ 1))
  have hk : RingHom.ker a.hom = RingHom.ker b.hom := by
    change RingHom.ker a.hom = RingHom.ker (Ideal.Quotient.mk (m ^ 1))
    rw [Ideal.mk_ker, pow_one, RingHom.ker_eq_comap_bot, ← IsLocalRing.maximalIdeal_eq_bot (R := k)]
    exact IsLocalRing.maximalIdeal_comap a.hom
  have hb : IsClosedImmersion (Spec.map b) := inferInstanceAs
    (IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (m ^ 1)))))
  rw [ker_specMap_eq_of_ringKer_eq a b hk, ← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  exact (formalThickening_ker f m 1).trans (pow_one _)

end FormalFunctions

section BaseRestrictionKernels

variable {k : Type u} [Field k] {A : CommRingCat.{u}} [Algebra k A] [IsLocalRing A]
    {X : Scheme.{u}} (F : X ⟶ Spec A) (J : X.IdealSheafData)
    (e : AdicCompletion (maximalIdeal A) A ≃+* restrictionLimit J)
    (he : ∀ (z : AdicCompletion (maximalIdeal A) A) (n : ℕ) (x : A),
      AdicCompletion.evalₐ (maximalIdeal A) n z = Ideal.Quotient.mk (maximalIdeal A ^ n) x →
      restrictionEval J n (e z) = baseRestriction F J n x)

open MvPolynomial

include he in
/-- A function in the (n)-th power of the maximal ideal is zero on the (n)-th
thickening if the canonical completion comparison factors through level (n). -/
theorem baseRestriction_eq_zero_of_mem_pow {n : ℕ} {x : A}
    (hx : x ∈ maximalIdeal A ^ n) : baseRestriction F J n x = 0 := by
  let w := AdicCompletion.of (maximalIdeal A) A x
  have hw : AdicCompletion.evalₐ (maximalIdeal A) n w = Ideal.Quotient.mk (maximalIdeal A ^ n) x :=
    AdicCompletion.evalₐ_of _ _ _
  have h := (Ideal.Quotient.eq_zero_iff_mem.mpr hx).trans
    (map_zero (Ideal.Quotient.mk (maximalIdeal A ^ n))).symm
  rw [← he w n x hw, he w n 0 (hw.trans h), map_zero]

include he in
/-- Polynomial substitution by elements of the maximal ideal sends its (n)-th
variable-ideal power to zero on the (n)-th thickening. -/
theorem variablePower_le_ker_baseRestriction
    (t : Fin 2 → A) (ht : ∀ j, t j ∈ maximalIdeal A) (n : ℕ) :
    idealOfVars (Fin 2) k ^ n ≤
      RingHom.ker ((baseRestriction F J n).comp (aeval (R := k) t).toRingHom) := by
  let a := (aeval (R := k) t).toRingHom
  have hm : (idealOfVars (Fin 2) k).map a ≤ maximalIdeal A := by
    rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le, Set.range_subset_iff]
    intro j
    change a (MvPolynomial.X j) ∈ maximalIdeal A
    have hx : a (MvPolynomial.X j) = t j := aeval_X (R := k) t j
    exact hx.symm ▸ ht j
  intro p hp
  apply baseRestriction_eq_zero_of_mem_pow F J e he
  exact ((Ideal.map_pow a _ n).trans_le (pow_le_pow_left' hm n))
    (Ideal.mem_map_of_mem a hp)


end BaseRestrictionKernels

private theorem support_extendedIdeal {A : CommRingCat.{u}} {X : Scheme.{u}}
    (f : X ⟶ Spec A) (I : Ideal A) :
    ((extendedIdeal f I).support : Set X) = f ⁻¹' PrimeSpectrum.zeroLocus I := by
  rw [Scheme.IdealSheafData.coe_support_ofIdealTop, Ideal.map, X.zeroLocus_span, globalBaseMap_eq]
  rw [← Spec_zeroLocus_eq_zeroLocus, Scheme.preimage_zeroLocus]
  rw [Set.image_image]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On the local base the curve ideal is the radical of the extended maximal ideal. -/
theorem localCurve_radical {k : Type u} [Field k] {X E Y : Scheme.{u}}
    (i : E ⟶ X) [IsClosedImmersion i] [IsReduced E]
    (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y) (y : Spec (.of k) ⟶ Y)
    (h : IsContractionPoint i q g y) :
    let z := y (closedPoint k)
    (extendedIdeal (localProjection g z) (maximalIdeal (Y.presheaf.stalk z))).radical =
      curveIdeal i g z := by
  let z := y (closedPoint k)
  let A := Y.presheaf.stalk z
  let F := localProjection g z
  let a := pullback.fst g (Y.fromSpecStalk z)
  obtain ⟨j, hjClosed, _, hj⟩ := localCurve i q g y h
  let : IsClosedImmersion j := hjClosed
  have hs : ((extendedIdeal F (maximalIdeal A)).support : Set (localModel g z)) =
      ((curveIdeal i g z).support : Set (localModel g z)) := by
    rw [support_extendedIdeal, PrimeSpectrum.zeroLocus_eq_singleton,
      Scheme.IdealSheafData.support_comap, TopologicalSpace.Closeds.coe_preimage,
      Scheme.Hom.support_ker, i.isClosedEmbedding.isClosed_range.closure_eq, ← h.fiber]
    change F ⁻¹' {closedPoint A} = a ⁻¹' (g ⁻¹' {z})
    ext x
    have hx : g (a x) = Y.fromSpecStalk z (F x) :=
      congrArg (fun f : localModel g z ⟶ Y ↦ f x) pullback.condition
    simp only [Set.mem_preimage, Set.mem_singleton_iff, hx]
    have hz : Y.fromSpecStalk z (closedPoint A) = z := Scheme.fromSpecStalk_closedPoint
    exact ⟨fun he ↦ (congrArg (Y.fromSpecStalk z) he).trans hz, fun he ↦
      (Y.fromSpecStalk z).isEmbedding.injective (he.trans hz.symm)⟩
  change (extendedIdeal F (maximalIdeal A)).radical = curveIdeal i g z
  rw [← hj] at hs ⊢
  rw [Scheme.Hom.support_ker, j.isClosedEmbedding.isClosed_range.closure_eq] at hs
  exact radical_eq_ker_of_support _ j hs

/-- The powers of the extended maximal ideal and those of the curve ideal are cofinal. -/
theorem localCurve_cofinal {k : Type u} [Field k] {X E Y : Scheme.{u}}
    [IsLocallyNoetherian Y] (i : E ⟶ X) [IsClosedImmersion i] [IsReduced E]
    (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y) [IsProper g] (y : Spec (.of k) ⟶ Y)
    (h : IsContractionPoint i q g y) :
    let z := y (closedPoint k)
    let I := extendedIdeal (localProjection g z) (maximalIdeal (Y.presheaf.stalk z))
    let J := curveIdeal i g z
    I ≤ J ∧ ∃ n : ℕ, 0 < n ∧ J ^ n ≤ I := by
  let z := y (closedPoint k)
  let F := localProjection g z
  let I := extendedIdeal F (maximalIdeal (Y.presheaf.stalk z))
  let : IsLocallyNoetherian (localModel g z) := LocallyOfFiniteType.isLocallyNoetherian F
  let : CompactSpace (localModel g z) := QuasiCompact.compactSpace_of_compactSpace F
  let : IsNoetherian (localModel g z) := ⟨⟩
  change I ≤ curveIdeal i g z ∧ ∃ n : ℕ, 0 < n ∧ curveIdeal i g z ^ n ≤ I
  have hr : I.radical = curveIdeal i g z := localCurve_radical i q g y h
  rw [← hr]
  exact ⟨Scheme.IdealSheafData.le_radical _, exists_radicalPower_le _⟩

set_option backward.isDefEq.respectTransparency false in
/-- Degree-zero formal functions for this local contraction, with the
comparison evaluated on representatives of the base quotients. -/
theorem contractedCurve_completionEquiv {k : Type u} [Field k] {X E Y : Scheme.{u}}
    [IsLocallyNoetherian Y] (i : E ⟶ X) [IsClosedImmersion i] [IsReduced E]
    (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y) [IsProper g] [IsIso (structureMap g)]
    (y : Spec (.of k) ⟶ Y) (hy : IsContractionPoint i q g y) :
    let z := y (closedPoint k)
    let A := Y.presheaf.stalk z
    let m := maximalIdeal A
    let F := localProjection g z
    let J := curveIdeal i g z
    ∃ e : AdicCompletion m A ≃+* restrictionLimit J,
      ∀ (v : AdicCompletion m A) (n : ℕ) (x : A),
        AdicCompletion.evalₐ m n v = Ideal.Quotient.mk (m ^ n) x →
        restrictionEval J n (e v) = baseRestriction F J n x := by
  let z := y (closedPoint k)
  let : IsIso (globalBaseMap (localProjection g z)) := isIso_localGlobalBaseMap g z
  obtain ⟨hIJ, a, ha, hJI⟩ := localCurve_cofinal i q g y hy
  exact completionEquivRestrictionLimit _ _ _ hIJ a ha hJI

/-- Equality of the curve and fibre ideals over the local base descends to the original surface. -/
theorem globalFiberIdeal_of_local {k : Type u} [Field k] {X E Y : Scheme.{u}}
    (i : E ⟶ X) [IsClosedImmersion i] [IsReduced E]
    (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y) (y : Spec (.of k) ⟶ Y)
    (h : IsContractionPoint i q g y)
    (hloc : let z := y (closedPoint k)
      let yA := Spec.map (Scheme.stalkClosedPointTo y)
      yA.ker.comap (localProjection g z) = curveIdeal i g z) :
    y.ker.comap g = i.ker := by
  let z := y (closedPoint k)
  let a := pullback.fst g (Y.fromSpecStalk z)
  let F := localProjection g z
  let yA : Spec (.of k) ⟶ Spec (Y.presheaf.stalk z) := Spec.map (Scheme.stalkClosedPointTo y)
  have hyA : yA ≫ Y.fromSpecStalk z = y := Scheme.Spec_stalkClosedPointTo_fromSpecStalk y
  let : IsClosedImmersion y := rationalPoint_isClosedImmersion q y h.over h.closed
  have hyClosed : IsClosedImmersion yA := by
    let e : IsPullback (𝟙 (Spec (.of k))) yA y (Y.fromSpecStalk z) :=
      IsPullback.of_horiz_isIso_mono ⟨by simp [hyA]⟩
    rw [← e.isoPullback_hom_snd]
    infer_instance
  let : IsClosedImmersion yA := hyClosed
  have hle : y.ker ≤ (i ≫ g).ker := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.le_map_iff_comap_le,
      ← contractionFiber_radical i q g y h]
    exact Scheme.IdealSheafData.le_radical _
  let l := IsClosedImmersion.lift y (i ≫ g) hle
  have hl : l ≫ y = i ≫ g := IsClosedImmersion.lift_fac _ _ _
  obtain ⟨j, hjClosed, hj, hjker⟩ := localCurve i q g y h
  let : IsClosedImmersion j := hjClosed
  have hjF : j ≫ F = l ≫ yA := by
    rw [← cancel_mono (Y.fromSpecStalk z), Category.assoc, Category.assoc, hyA, hl]
    have hfg : F ≫ Y.fromSpecStalk z = a ≫ g := pullback.condition.symm
    rw [hfg, ← Category.assoc, hj]
  have hp : IsPullback j l F yA :=
    AlgebraicGeometry.isPullback_of_isClosedImmersion j yA l F hjF (hloc.trans hjker.symm)
  have pp : IsPullback (j ≫ a) l g (yA ≫ Y.fromSpecStalk z) :=
    hp.paste_horiz (IsPullback.of_hasPullback g (Y.fromSpecStalk z))
  rw [hj, hyA] at pp
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion y g,
    ← Scheme.Hom.ker_comp_of_isIso pp.isoPullback.hom, pp.isoPullback_hom_fst]


/-- Equality with the extended maximal ideal identifies the original closed fibre
scheme-theoretically with the curve. -/
theorem globalFiberIdeal_of_extendedIdeal {k : Type u} [Field k] {X E Y : Scheme.{u}}
    (i : E ⟶ X) [IsClosedImmersion i] [IsReduced E]
    (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y) (y : Spec (.of k) ⟶ Y)
    (h : IsContractionPoint i q g y)
    (heq : let z := y (closedPoint k)
      extendedIdeal (localProjection g z) (maximalIdeal (Y.presheaf.stalk z)) =
        curveIdeal i g z) :
    y.ker.comap g = i.ker := by
  apply globalFiberIdeal_of_local i q g y h
  dsimp only
  rw [comap_ker_of_local_field_map]
  exact heq

section AssembleCompletion

open MvPolynomial

variable {k : Type u} [Field k] {A : CommRingCat.{u}} [IsLocalRing A]
    {W : Scheme.{u}}

private def polynomialRestriction [Algebra k A] (F : W ⟶ Spec A) (J : W.IdealSheafData)
    (t : Fin 2 → A) (n : ℕ) : MvPolynomial (Fin 2) k →+* Γ(thickening J n, ⊤) :=
  (baseRestriction F J n).comp (aeval (R := k) t).toRingHom

private theorem baseRestriction_first_ker (F : W ⟶ Spec A) (J : W.IdealSheafData)
    (e : AdicCompletion (maximalIdeal A) A ≃+* restrictionLimit J)
    (he : ∀ (v : AdicCompletion (maximalIdeal A) A) (n : ℕ) (x : A),
      AdicCompletion.evalₐ (maximalIdeal A) n v = Ideal.Quotient.mk (maximalIdeal A ^ n) x →
      restrictionEval J n (e v) = baseRestriction F J n x)
    [Nontrivial Γ(thickening J 1, ⊤)] :
    RingHom.ker (baseRestriction F J 1) = maximalIdeal A := by
  apply Eq.symm
  apply (maximalIdeal.isMaximal A).eq_of_le (RingHom.ker_ne_top _)
  intro x hx
  exact baseRestriction_eq_zero_of_mem_pow F J e he (n := 1) (by simpa only [pow_one] using hx)

/-- Lift sections in the degree-one kernel to functions in the local maximal ideal. -/
theorem liftSecondLayerToMaximalIdeal (F : W ⟶ Spec A) (J : W.IdealSheafData)
    (e : AdicCompletion (maximalIdeal A) A ≃+* restrictionLimit J)
    (he : ∀ (v : AdicCompletion (maximalIdeal A) A) (n : ℕ) (x : A),
      AdicCompletion.evalₐ (maximalIdeal A) n v = Ideal.Quotient.mk (maximalIdeal A ^ n) x →
      restrictionEval J n (e v) = baseRestriction F J n x)
    [Nontrivial Γ(thickening J 1, ⊤)]
    (hs : ∀ n : ℕ, Function.Surjective (thickeningTransition J (Nat.le_succ n)).appTop)
    (x : Fin 2 → Γ(thickening J 2, ⊤))
    (hx : ∀ j, (thickeningTransition J (by decide : 1 ≤ 2)).appTop (x j) = 0) :
    ∃ t : Fin 2 → A, (∀ j, t j ∈ maximalIdeal A) ∧
      ∀ j, baseRestriction F J 2 (t j) = x j := by
  have hb := baseRestriction_surjective_of_eval e he 2 (restrictionEval_surjective J hs 2)
  choose t ht using fun j ↦ hb (x j)
  refine ⟨t, fun j ↦ ?_, ht⟩
  rw [← baseRestriction_first_ker F J e he]
  change baseRestriction F J 1 (t j) = 0
  have ht' := (baseRestrictionFamily F J (t j)).property 1 2 (by decide)
  change (thickeningTransition J (by decide : 1 ≤ 2)).appTop
    (baseRestriction F J 2 (t j)) = baseRestriction F J 1 (t j) at ht'
  rw [← ht', ht j, hx j]

private theorem ker_comp_ringEquiv_pow {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] [IsLocalRing R] [IsLocalRing S]
    (s : R ≃+* S) (f : S →+* T) (n : ℕ)
    (hf : RingHom.ker f = maximalIdeal S ^ n) :
    RingHom.ker (f.comp s.toRingHom) = maximalIdeal R ^ n := by
  rw [← RingHom.comap_ker, hf]
  have hm : (maximalIdeal R).map s.toRingHom = maximalIdeal S :=
    IsLocalRing.map_ringEquiv_maximalIdeal s
  rw [← hm, ← Ideal.map_pow]
  exact Ideal.comap_map_of_bijective s.toRingHom s.bijective

set_option maxHeartbeats 800000 in
/-- Assemble the stalk and filtration conclusions using the homogeneous sections of the
actual thickenings and generation of the conormal ideal modulo its square. -/
theorem contractCompletion_of_homogeneousLayers
    {X E Y : Scheme.{u}} (i : E ⟶ X) [IsClosedImmersion i] [IsReduced E]
    (q : Y ⟶ Spec (.of k)) (g : X ⟶ Y) (y : Spec (.of k) ⟶ Y)
    [IsLocallyNoetherian Y] [IsProper g] (hy : IsContractionPoint i q g y)
    (hd : ringKrullDim (Y.presheaf.stalk (y (closedPoint k))) = 2) :
    let z := y (closedPoint k)
    let A := Y.presheaf.stalk z
    let m := maximalIdeal A
    let F := localProjection g z
    let J := curveIdeal i g z
    let I := extendedIdeal F m
    letI := stalkAlgebra q z
    ∀ (e : AdicCompletion m A ≃+* restrictionLimit J)
      (_he : ∀ (v : AdicCompletion m A) (n : ℕ) (x : A),
        AdicCompletion.evalₐ m n v = Ideal.Quotient.mk (m ^ n) x →
          restrictionEval J n (e v) = baseRestriction F J n x)
      (t : Fin 2 → A) (_ht : ∀ j, t j ∈ m)
      (_hS : ∀ (n : ℕ) (b : Γ(thickening J (n + 1), ⊤)),
        (thickeningTransition J (Nat.le_succ n)).appTop b = 0 →
        ∃ P : MvPolynomial (Fin 2) k, P.IsHomogeneous n ∧
          polynomialRestriction F J t (n + 1) P = b)
      (_hI : ∀ (n : ℕ) (P : MvPolynomial (Fin 2) k), P.IsHomogeneous n →
        polynomialRestriction F J t (n + 1) P = 0 → P = 0)
      (_hgen : J ≤ I ⊔ J ^ 2), HasContractedCompletion i q g y := by
  dsimp only
  intro e he t ht hS hI hgen
  let z := y (closedPoint k)
  let A := Y.presheaf.stalk z
  let m := maximalIdeal A
  let F := localProjection g z
  let J := curveIdeal i g z
  let := stalkAlgebra q z
  let f (n : ℕ) := polynomialRestriction (k := k) F J t n
  let s (n : ℕ) := (thickeningTransition J (Nat.le_succ n)).appTop.hom
  let b := baseRestrictionFamily F J
  have hs (n : ℕ) : (s n).comp (f (n + 1)) = f n := by
    apply RingHom.ext
    intro P
    exact (b (aeval (R := k) t P)).property n (n + 1) (Nat.le_succ n)
  have hz : IsEmpty (thickening J 0) := by
    change IsEmpty ((J ^ (0 : ℕ)).subscheme)
    rw [pow_zero, Scheme.IdealSheafData.one_eq_top]
    infer_instance
  have h0 : ∀ x : Γ(thickening J 0, ⊤), x = 0 := by
    let := hz
    exact fun x ↦ Subsingleton.elim _ _
  have hN (n : ℕ) : idealOfVars (Fin 2) k ^ n ≤ RingHom.ker (f n) :=
    variablePower_le_ker_baseRestriction F J e he t ht n
  obtain ⟨hsurj, hker⟩ := polynomialRestrictionsOfHomogeneousLayers f s hs h0 hS hI hN
  have hb (x : A) : e (algebraMap A (AdicCompletion m A) x) = b x := by
    apply Subtype.ext
    funext n
    exact he _ n x (AdicCompletion.evalₐ_of _ _ _)
  obtain ⟨T, hT, hpow⟩ := powerSeriesOfThickeningQuotients J b e hb t hsurj hker
  have hbker := ker_baseFamilyEval b e hb hpow
  have htspan : Ideal.span (Set.range t) = m :=
    maximalIdeal_eq_span_of_polynomialRestrictions b hbker t (hsurj 2)
      (show RingHom.ker (f 1) = _ by rw [hker, pow_one])
  obtain ⟨hIJ, a, ha, hJI⟩ := localCurve_cofinal i q g y hy
  have heq : extendedIdeal F m = J :=
    idealSheaf_eq_of_square_and_power _ _ a hIJ hJI hgen
  have hspanJ : Scheme.IdealSheafData.ofIdealTop
      (Ideal.span (Set.range (fun j ↦ (Specs.SchemeFoundations.FormalFunctions.globalBaseMap F).hom (t j)))) = J := by
    rw [← heq]
    change Scheme.IdealSheafData.ofIdealTop _ = Scheme.IdealSheafData.ofIdealTop (_)
    rw [← htspan, Ideal.map_span, ← Set.range_comp]
    rfl
  refine ⟨regularLocalRing_of_two_parameters hd t htspan, hd,
    globalFiberIdeal_of_extendedIdeal i q g y hy heq,
    t, e, T, htspan, hspanJ, ?_, hpow, hT, ?_, ?_, ?_⟩
  · intro x n
    exact he _ n x (AdicCompletion.evalₐ_of _ _ _)
  · intro n
    change RingHom.ker (((restrictionEval J n).comp e.toRingHom).comp
      T.toRingEquiv.toRingHom) = _
    apply ker_comp_ringEquiv_pow
    rw [hpow, AdicCompletion.maximalIdeal_eq_map]
  · intro j
    have hp := RingHom.congr_fun (hs 1) (MvPolynomial.X j)
    change s 1 (baseRestriction F J 2 (aeval t (MvPolynomial.X j))) =
      baseRestriction F J 1 (aeval t (MvPolynomial.X j)) at hp
    rw [aeval_X] at hp
    rw [hp]
    exact baseRestriction_eq_zero_of_mem_pow F J e he (n := 1)
      (by simpa only [pow_one] using ht j)
  · intro c hc
    obtain ⟨v, hv, hu⟩ := firstLayer_coordinates (f 2) (s 1) (hS 1) (hI 1) c hc
    have hfC (a : k) : f 2 (C a) = baseRestriction F J 2 (algebraMap k A a) := by
      change baseRestriction F J 2 (aeval (R := k) t (C a)) = _
      rw [aeval_C]
    have hfX (j : Fin 2) : f 2 (MvPolynomial.X j) = baseRestriction F J 2 (t j) := by
      change baseRestriction F J 2 (aeval (R := k) t (MvPolynomial.X j)) = _
      rw [aeval_X]
    refine ⟨v, ?_, ?_⟩
    · simpa only [hfC, hfX] using hv
    · intro d hd
      apply hu
      simpa only [hfC, hfX] using hd

end AssembleCompletion

/-- Assemble the existence conclusion once the calculation for a specified contraction is proved. -/
theorem existsCompletedContraction_of_completion
    (contract : contractionType.{u}) (complete : completionType.{u}) :
    existsCompletedContractionType.{u} := by
  intro k _ _ X E _ p _ hp hn i _ hi hm
  obtain ⟨Y, q, g, hqp, hY, hnormal, hd, hq, hg, hstructure, y, hy, _⟩ :=
    contract p hp hn i hi hm
  let : IsIntegral Y := hY
  exact ⟨Y, q, g, hqp, hY, hnormal, hd, hq, hg, hstructure, y, hy,
    complete p hp hn i hi hm q g y hqp hnormal hd hq hg hstructure hy⟩

section ConditionalCompletion

set_option backward.isDefEq.respectTransparency false

/-- A kernel in sheaves of modules evaluates to the kernel on sections.
The equivalence sends a section to its image under the kernel inclusion. -/
private def kernelSectionsEquiv {W : Scheme.{u}} {M N : W.Modules}
    (f : M ⟶ N) (U : W.Opens) :
    let G := SheafOfModules.evaluation W.ringCatSheaf (Opposite.op U)
    G.obj (kernel f) ≃ₗ[W.ringCatSheaf.obj.obj (Opposite.op U)] (G.map f).hom.ker := by
  let G := SheafOfModules.evaluation W.ringCatSheaf (Opposite.op U)
  exact ((PreservesKernel.iso G f).trans (ModuleCat.kernelIsoKer (G.map f))).toLinearEquiv

set_option backward.isDefEq.respectTransparency false in
private theorem kernelSectionsEquiv_apply {W : Scheme.{u}} {M N : W.Modules}
    (f : M ⟶ N) (U : W.Opens) (x : Γ(kernel f, U)) :
    (kernelSectionsEquiv f U x).val = (kernel.ι f).app U x := by
  let G := SheafOfModules.evaluation W.ringCatSheaf (Opposite.op U)
  change (((PreservesKernel.iso G f).hom ≫ (ModuleCat.kernelIsoKer (G.map f)).hom) ≫
    ModuleCat.ofHom (G.map f).hom.ker.subtype) x = (G.map (kernel.ι f)) x
  rw [Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype,
    PreservesKernel.iso_hom, kernelComparison_comp_ι]

section MultiplicativeLayers

local notation "thickening" => Specs.SchemeFoundations.NilpotentCartierThickeningLayers.thickening
local notation "thickeningTransition" => Specs.SchemeFoundations.NilpotentCartierThickeningLayers.thickeningTransition


set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

open MvPolynomial
open SchemeFoundations.LineBundleSpecs (tensorPower)
open Specs.SchemeFoundations.NilpotentCartierThickeningLayers
  (LayerComparison IsPowerComparison FrameSystem firstInclusion tensorList
    layerGlobalValue layerInclusion thickeningLayerMap thickeningLayer liftProductType)

variable {W : Scheme.{u}} {J : W.IdealSheafData}

private theorem eqToHom_addCommGrpCat_apply {A B : AddCommGrpCat.{u}} (h : A = B) (a : A) :
    eqToHom h a = cast (congrArg (fun T : AddCommGrpCat.{u} ↦ (T : Type u)) h) a := by
  subst B
  rfl

private def pushTopAdd {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules) :
    Γ(M, ⊤) →+ Γ((Scheme.Modules.pushforward f).obj M, ⊤) :=
  (eqToHom ((Scheme.Modules.pushforward_obj_obj f M ⊤).trans
    (congrArg (fun V ↦ Γ(M, V)) f.preimage_top)).symm).hom

private theorem pushTopAdd_smul {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules)
    (a : Γ(Y, ⊤)) (s : Γ(M, ⊤)) :
    pushTopAdd f M (f.appTop a • s) = a • pushTopAdd f M s := by
  rfl

private theorem pushTopAdd_eq {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules)
    (s : Γ(M, ⊤)) :
    pushTopAdd f M s = cast (congrArg (fun A : AddCommGrpCat.{u} ↦ (A : Type u))
      ((Scheme.Modules.pushforward_obj_obj f M ⊤).trans
        (congrArg (fun V ↦ Γ(M, V)) f.preimage_top)).symm) s :=
  eqToHom_addCommGrpCat_apply _ _

private def applyPushedSection {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules)
    (e : (Scheme.Modules.pushforward f).obj M ⟶ SheafOfModules.unit Y.ringCatSheaf) :
    Γ(M, ⊤) →+ Γ(Y, ⊤) :=
  (e.app ⊤).hom.comp (pushTopAdd f M)

private theorem applyPushedSection_eq {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules)
    (e : (Scheme.Modules.pushforward f).obj M ⟶ SheafOfModules.unit Y.ringCatSheaf)
    (s : Γ(M, ⊤)) :
    applyPushedSection f M e s =
      e.app ⊤ (cast (congrArg (fun A : AddCommGrpCat.{u} ↦ (A : Type u))
        ((Scheme.Modules.pushforward_obj_obj f M ⊤).trans
          (congrArg (fun V ↦ Γ(M, V)) f.preimage_top)).symm) s) :=
  congrArg (fun t : Γ((Scheme.Modules.pushforward f).obj M, ⊤) ↦ e.app ⊤ t)
    (pushTopAdd_eq f M s)

private theorem applyPushedSection_smul {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules)
    (e : (Scheme.Modules.pushforward f).obj M ⟶ SheafOfModules.unit Y.ringCatSheaf)
    (r : Γ(Y, ⊤)) (s : Γ(M, ⊤)) :
    applyPushedSection f M e (f.appTop r • s) = r * applyPushedSection f M e s :=
  (congrArg (fun t : Γ((Scheme.Modules.pushforward f).obj M, ⊤) ↦ e.app ⊤ t)
    (pushTopAdd_smul f M r s)).trans (Scheme.Modules.Hom.app_smul e r _)

private def layerGlobalValueAdd
    {n : ℕ} {M : (thickening J 1).Modules} (e : LayerComparison J n M) :
    Γ(M, ⊤) →+ Γ(thickening J (n + 1), ⊤) :=
  applyPushedSection (firstInclusion J n) M (e.hom ≫ layerInclusion J n)

private theorem layerGlobalValueAdd_apply
    {n : ℕ} {M : (thickening J 1).Modules} (e : LayerComparison J n M) (s : Γ(M, ⊤)) :
    layerGlobalValueAdd e s = layerGlobalValue J e s :=
  applyPushedSection_eq (firstInclusion J n) M (e.hom ≫ layerInclusion J n) s

private theorem layerGlobalValueAdd_smul
    {n : ℕ} {M : (thickening J 1).Modules} (e : LayerComparison J n M)
    (r : Γ(thickening J (n + 1), ⊤)) (s : Γ(M, ⊤)) :
    layerGlobalValueAdd e ((firstInclusion J n).appTop r • s) =
      r * layerGlobalValueAdd e s :=
  applyPushedSection_smul (firstInclusion J n) M (e.hom ≫ layerInclusion J n) r s

private theorem pushTopAdd_bijective {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules) :
    Function.Bijective (pushTopAdd f M) :=
  ConcreteCategory.bijective_of_isIso (eqToHom _)

private theorem pushedKernelValue_range
    {X Y Z : Scheme.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) (M : X.Modules)
    (e : (Scheme.Modules.pushforward f).obj M ≅
      kernel (SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom)) :
    let φ := SheafOfModules.unitToPushforwardObjUnit g.toRingCatSheafHom
    let v : Γ(M, ⊤) →+ Γ(Z, ⊤) :=
      applyPushedSection f M (e.hom ≫ kernel.ι φ)
    Function.Injective v ∧ Set.range v = {x | g.appTop x = 0} := by
  intro φ v
  let s : Γ(M, ⊤) → Γ(kernel φ, ⊤) := fun a ↦ e.hom.app ⊤ (pushTopAdd f M a)
  let T := g.appTop.hom
  let K : Γ(kernel φ, ⊤) ≃ₗ[Γ(Z, ⊤)] RingHom.ker T := kernelSectionsEquiv φ ⊤
  have h (a : Γ(M, ⊤)) : v a = (K (s a)).val :=
    (kernelSectionsEquiv_apply φ ⊤ (s a)).symm
  have hs : Function.Bijective s :=
    (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).comp (pushTopAdd_bijective f M)
  refine ⟨fun a b hab ↦ hs.injective (K.injective (Subtype.ext ((h a).symm.trans
    (hab.trans (h b))))), ?_⟩
  ext x
  change (∃ a, v a = x) ↔ x ∈ RingHom.ker T
  constructor
  · rintro ⟨a, rfl⟩
    rw [h]
    exact (K (s a)).property
  · intro hx
    obtain ⟨a, ha⟩ := hs.surjective (K.symm ⟨x, hx⟩)
    exact ⟨a, (h a).trans (congrArg Subtype.val
      ((congrArg K ha).trans (K.apply_symm_apply ⟨x, hx⟩)))⟩

private theorem layerGlobalValue_kernel
    {n : ℕ} {M : (thickening J 1).Modules} (e : LayerComparison J n M) :
    Function.Injective (layerGlobalValue J e) ∧
      Set.range (layerGlobalValue J e) =
        {x | (thickeningTransition J (Nat.le_succ n)).appTop x = 0} := by
  have h : Function.Injective (layerGlobalValueAdd e) ∧
      Set.range (layerGlobalValueAdd e) =
        {x | (thickeningTransition J (Nat.le_succ n)).appTop x = 0} :=
    pushedKernelValue_range (firstInclusion J n)
      (thickeningTransition J (Nat.le_succ n)) M e
  have he : ⇑(layerGlobalValueAdd e) = layerGlobalValue J e :=
    funext (layerGlobalValueAdd_apply e)
  exact he ▸ h

private theorem indexed_liftProduct
    (multiply : liftProductType.{u})
    (hJ : SchemeFoundations.DivisorSpecs.IsEffectiveCartier J)
    {L : (thickening J 1).Modules} (e₁ : LayerComparison J 1 L) (h₁ : FrameSystem J L e₁)
    {n : ℕ} (hn : 0 < n)
    (e : LayerComparison J n (tensorPower L n)) (he : IsPowerComparison J e₁ e)
    (xs : List Γ(L, ⊤)) (hxs : xs.length = n)
    (ys : List Γ(thickening J (n + 1), ⊤))
    (hys : ys.map (thickeningTransition J (by omega : 2 ≤ n + 1)).appTop =
      xs.map (layerGlobalValue J e₁)) :
    ys.prod = layerGlobalValue J e
      (cast (congrArg (fun m ↦ (Γ(tensorPower L m, ⊤) : Type u)) hxs) (tensorList xs)) := by
  subst n
  exact multiply J hJ e₁ h₁ xs _ e he ys hys

private theorem listVariables_homogeneous {k : Type u} [Field k] (js : List (Fin 2)) :
    ((js.map (MvPolynomial.X (R := k))).prod).IsHomogeneous js.length := by
  induction js with
  | nil => exact MvPolynomial.isHomogeneous_one (Fin 2) k
  | cons j js ih =>
    simpa only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_comm] using
      (MvPolynomial.isHomogeneous_X k j).mul ih

private def monomialVariables (d : Fin 2 →₀ ℕ) : List (Fin 2) :=
  List.replicate (d 0) 0 ++ List.replicate (d 1) 1

private theorem monomialVariables_length (d : Fin 2 →₀ ℕ) :
    (monomialVariables d).length = d.degree := by
  simp [monomialVariables, Finsupp.degree_eq_sum, Fin.sum_univ_two]

private theorem monomialVariables_prod {k : Type u} [Field k] (d : Fin 2 →₀ ℕ) :
    ((monomialVariables d).map (MvPolynomial.X (R := k))).prod = monomial d 1 := by
  simp only [monomialVariables, List.map_append, List.map_replicate,
    List.prod_append, List.prod_replicate, X_pow_eq_monomial, monomial_mul_monomial, mul_one]
  congr 2
  ext i
  fin_cases i <;> simp

set_option backward.isDefEq.respectTransparency true in
private theorem eval₂_eq_of_homogeneous_basis {k R : Type*} [Field k] [CommRing R] {n : ℕ}
    (f : k →+* R) (x : Fin 2 → R)
    (g : homogeneousSubmodule (Fin 2) k n →+ R)
    (hsmul : ∀ a P, g (a • P) = f a * g P)
    (hprod : ∀ (js : List (Fin 2)) (h : js.length = n),
      g ⟨(js.map (MvPolynomial.X (R := k))).prod, h ▸ listVariables_homogeneous js⟩ =
        (js.map x).prod)
    (P : homogeneousSubmodule (Fin 2) k n) :
    P.val.eval₂ f x = g P := by
  classical
  let f₀ := eval₂Hom f x
  have hunit (d : Fin 2 →₀ ℕ) (hd : d.degree = n) :
      f₀ (monomial d 1) = g ⟨monomial d 1, isHomogeneous_monomial 1 hd⟩ := by
    let js := monomialVariables d
    have hjs : js.length = n := (monomialVariables_length d).trans hd
    have hm : ((js.map (MvPolynomial.X (R := k))).prod) = monomial d 1 :=
      monomialVariables_prod d
    have hmap : f₀ ((js.map (MvPolynomial.X (R := k))).prod) = (js.map x).prod := by
      rw [map_list_prod, List.map_map]
      simp [f₀, Function.comp_def]
    have hEm : (⟨(js.map (MvPolynomial.X (R := k))).prod,
        hjs ▸ listVariables_homogeneous js⟩ : homogeneousSubmodule (Fin 2) k n) =
          ⟨monomial d 1, isHomogeneous_monomial 1 hd⟩ := Subtype.ext hm
    exact ((congrArg f₀ hm).symm.trans hmap).trans ((hprod js hjs).symm.trans (congrArg g hEm))
  have hmon (d : Fin 2 →₀ ℕ) (hd : d.degree = n) (a : k) :
      f₀ (monomial d a) = g ⟨monomial d a, isHomogeneous_monomial a hd⟩ := by
    have hp : monomial d a = C a * monomial d (1 : k) := by simp [C_mul_monomial]
    have hs : (⟨monomial d a, isHomogeneous_monomial a hd⟩ :
      homogeneousSubmodule (Fin 2) k n) =
      a • (⟨monomial d 1, isHomogeneous_monomial 1 hd⟩ :
        homogeneousSubmodule (Fin 2) k n) := by
      apply Subtype.ext
      change _ = a • _
      rw [smul_monomial, smul_eq_mul, mul_one]
    conv_lhs => rw [hp, map_mul]
    rw [show f₀ (C a) = f a from eval₂Hom_C _ _ _]
    rw [hunit d hd, hs, hsmul]
  let term (d : {d // d ∈ P.val.support}) : homogeneousSubmodule (Fin 2) k n :=
    ⟨monomial d.val (P.val.coeff d.val),
      isHomogeneous_monomial _ ((show d.val.degree = n from
        (P.property.degree_eq_sum_deg_support d.property).symm))⟩
  have hP : P = ∑ d ∈ P.val.support.attach, term d := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    change P.val = ∑ d ∈ P.val.support.attach, monomial d.val (P.val.coeff d.val)
    rw [Finset.sum_attach (f := fun d ↦ monomial d (P.val.coeff d)), ← P.val.as_sum]
  have hcoe : P.val = ∑ d ∈ P.val.support.attach, (term d).val :=
    (congrArg Subtype.val hP).trans
      (Submodule.coe_sum (p := homogeneousSubmodule (Fin 2) k n) term P.val.support.attach)
  change f₀ P.val = g P
  calc
    f₀ P.val = f₀ (∑ d ∈ P.val.support.attach, (term d).val) := congrArg f₀ hcoe
    _ = ∑ d ∈ P.val.support.attach, f₀ (term d).val :=
      map_sum f₀.toAddMonoidHom (fun d ↦ (term d).val) P.val.support.attach
    _ = ∑ d ∈ P.val.support.attach, g (term d) := by
      apply Finset.sum_congr rfl
      intro d _
      exact hmon d.val ((show d.val.degree = n from
        (P.property.degree_eq_sum_deg_support d.property).symm)) (P.val.coeff d.val)
    _ = g (∑ d ∈ P.val.support.attach, term d) :=
      (map_sum g term P.val.support.attach).symm
    _ = g P := congrArg g hP.symm

set_option backward.isDefEq.respectTransparency true

private theorem mapListFactors {α β γ δ : Type*}
    (s : α → β) (x : α → γ) (f : γ → δ) (g : β → δ)
    (h : ∀ j, f (x j) = g (s j)) (js : List α) :
    (js.map x).map f = (js.map s).map g := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left (fun j _ ↦ h j)

private theorem eval₂_eq_of_homogeneous_basis_comp {k R B : Type*}
    [Field k] [CommRing R] [AddCommMonoid B] {n : ℕ}
    (f : k →+* R) (x : Fin 2 → R) (E : homogeneousSubmodule (Fin 2) k n ≃+ B)
    (l : B →+ R) (hsmul : ∀ a P, l (E (a • P)) = f a * l (E P))
    (hprod : ∀ (js : List (Fin 2)) (h : js.length = n),
      l (E ⟨(js.map (MvPolynomial.X (R := k))).prod, h ▸ listVariables_homogeneous js⟩) =
        (js.map x).prod)
    (P : homogeneousSubmodule (Fin 2) k n) :
    P.val.eval₂ f x = l (E P) :=
  eval₂_eq_of_homogeneous_basis f x (l.comp E.toAddMonoidHom) hsmul hprod P

set_option maxHeartbeats 150000 in
private theorem layerGlobalValueAdd_list_product
    {k : Type u} [Field k] {n : ℕ} (hn : 0 < n)
    (multiply : liftProductType.{u}) (hJ : SchemeFoundations.DivisorSpecs.IsEffectiveCartier J)
    {L : (thickening J 1).Modules} (e₁ : LayerComparison J 1 L) (h₁ : FrameSystem J L e₁)
    (e : LayerComparison J n (tensorPower L n)) (he : IsPowerComparison J e₁ e)
    (E : homogeneousSubmodule (Fin 2) k n ≃+ Γ(tensorPower L n, ⊤))
    (s : Fin 2 → Γ(L, ⊤)) (x : Fin 2 → Γ(thickening J (n + 1), ⊤))
    (hx : ∀ j, (thickeningTransition J (by omega : 2 ≤ n + 1)).appTop (x j) =
      layerGlobalValue J e₁ (s j))
    (hE_prod : ∀ (js : List (Fin 2)) (h : js.length = n),
      E ⟨(js.map (MvPolynomial.X (R := k))).prod, h ▸ listVariables_homogeneous js⟩ =
        cast (congrArg (fun m ↦ (Γ(tensorPower L m, ⊤) : Type u))
          ((List.length_map (as := js) s).trans h)) (tensorList (js.map s)))
    (js : List (Fin 2)) (hjs : js.length = n) :
    layerGlobalValueAdd e
      (E ⟨(js.map (MvPolynomial.X (R := k))).prod, hjs ▸ listVariables_homogeneous js⟩) =
      (js.map x).prod := by
  have hxy : (js.map x).map (thickeningTransition J (by omega : 2 ≤ n + 1)).appTop =
      (js.map s).map (layerGlobalValue J e₁) :=
    mapListFactors s x _ _ hx js
  have hm := indexed_liftProduct multiply hJ e₁ h₁ hn e he (js.map s)
    ((List.length_map (as := js) s).trans hjs) (js.map x) hxy
  exact (layerGlobalValueAdd_apply e _).trans
    ((congrArg (layerGlobalValue J e) (hE_prod js hjs)).trans hm.symm)

set_option maxHeartbeats 150000 in
private theorem eval₂_eq_layerGlobalValue
    {k : Type u} [Field k] {n : ℕ} (hn : 0 < n)
    (multiply : liftProductType.{u}) (hJ : SchemeFoundations.DivisorSpecs.IsEffectiveCartier J)
    {L : (thickening J 1).Modules} (e₁ : LayerComparison J 1 L) (h₁ : FrameSystem J L e₁)
    (e : LayerComparison J n (tensorPower L n)) (he : IsPowerComparison J e₁ e)
    (E : homogeneousSubmodule (Fin 2) k n ≃+ Γ(tensorPower L n, ⊤))
    (s : Fin 2 → Γ(L, ⊤)) (x : Fin 2 → Γ(thickening J (n + 1), ⊤))
    (hx : ∀ j, (thickeningTransition J (by omega : 2 ≤ n + 1)).appTop (x j) =
      layerGlobalValue J e₁ (s j))
    (f : k →+* Γ(thickening J (n + 1), ⊤))
    (hE_smul : ∀ a P, E (a • P) = (firstInclusion J n).appTop (f a) • E P)
    (hE_prod : ∀ (js : List (Fin 2)) (h : js.length = n),
      E ⟨(js.map (MvPolynomial.X (R := k))).prod, h ▸ listVariables_homogeneous js⟩ =
        cast (congrArg (fun m ↦ (Γ(tensorPower L m, ⊤) : Type u))
          ((List.length_map (as := js) s).trans h)) (tensorList (js.map s)))
    (P : homogeneousSubmodule (Fin 2) k n) :
    P.val.eval₂ f x = layerGlobalValue J e (E P) := by
  refine (eval₂_eq_of_homogeneous_basis_comp f x E (layerGlobalValueAdd e) ?_ ?_ P).trans
    (layerGlobalValueAdd_apply e _)
  · intro a p
    exact (congrArg (layerGlobalValueAdd e) (hE_smul a p)).trans
      (layerGlobalValueAdd_smul e (f a) (E p))
  · exact layerGlobalValueAdd_list_product hn multiply hJ e₁ h₁ e he E s x hx hE_prod

private theorem homogeneousLayer_of_eval
    {k : Type u} [Field k] {n : ℕ}
    {M : (thickening J 1).Modules} (e : LayerComparison J n M)
    (E : homogeneousSubmodule (Fin 2) k n ≃+ Γ(M, ⊤))
    (f : MvPolynomial (Fin 2) k →+* Γ(thickening J (n + 1), ⊤))
    (heval : ∀ P : homogeneousSubmodule (Fin 2) k n, f P.val = layerGlobalValue J e (E P)) :
    (∀ b : Γ(thickening J (n + 1), ⊤),
      (thickeningTransition J (Nat.le_succ n)).appTop b = 0 →
        ∃ P : MvPolynomial (Fin 2) k, P.IsHomogeneous n ∧ f P = b) ∧
    (∀ (P : MvPolynomial (Fin 2) k), P.IsHomogeneous n → f P = 0 → P = 0) := by
  obtain ⟨hinj, hrange⟩ := layerGlobalValue_kernel e
  constructor
  · intro b hb
    have h : b ∈ Set.range (layerGlobalValue J e) := hrange.symm ▸ hb
    obtain ⟨s, hs⟩ := h
    let P := E.symm s
    refine ⟨P.val, P.property, (heval P).trans ?_⟩
    exact (congrArg (layerGlobalValue J e) (E.apply_symm_apply s)).trans hs
  · intro P hp hz
    let Q : homogeneousSubmodule (Fin 2) k n := ⟨P, hp⟩
    have he : layerGlobalValue J e (E Q) = layerGlobalValue J e (E 0) := by
      rw [← heval Q, ← heval 0]
      exact hz.trans (map_zero f).symm
    exact congrArg Subtype.val (E.injective (hinj he))

end MultiplicativeLayers



section ProjectivePowers

local notation "thickening" => Specs.SchemeFoundations.NilpotentCartierThickeningLayers.thickening
local notation "thickeningTransition" => Specs.SchemeFoundations.NilpotentCartierThickeningLayers.thickeningTransition
local notation "thickeningι" => Specs.SchemeFoundations.NilpotentCartierThickeningLayers.thickeningι


open SchemeFoundations.LineBundleSpecs (IsLineBundle tensor tensorPower unit)
open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison)
open Specs.SchemeFoundations.ProjectiveTwistSheaves
  (Model P modelTwist model_eq chart signedFrame frameOne)
open SchemeFoundations.LineBundleSpecs (homToSheaf sectionMap)
open Specs.SchemeFoundations.RelativeProjectiveSpace (projectiveSpace)
open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)

set_option backward.isDefEq.respectTransparency false in
private theorem modelTwist_isLineBundle {A : CommRingCat.{u}}
    (M : ProjectiveComparison A 1) (d : ℤ) : IsLineBundle (modelTwist M.p d) := by
  intro x
  have hx : x ∈ ⨆ i : Fin 2, chart M.G {i} := by rw [M.C.cover]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  let a := signedFrame (frameOne M.D i)
    ((homToSheaf _ _).app (.op (chart M.G {i})) (M.T.dualMap i)) d
  letI : IsIso (sectionMap a) := M.T.isFrame i d
  exact ⟨chart M.G {i}, hi, ⟨(asIso (sectionMap a)).symm⟩⟩

private def completionProjectiveMul {A : CommRingCat.{u}}
    (M : ProjectiveComparison A 1) (n : ℕ) :
    tensor (modelTwist M.p (n : ℤ)) (modelTwist M.p 1) ≅
      modelTwist M.p ((n + 1 : ℕ) : ℤ) :=
  M.T.mulIso (n : ℤ) 1 ≪≫ eqToIso (congrArg (modelTwist M.p) (Int.natCast_add n 1).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Tensor powers of the pulled back projective line twist, compatible with
multiplication by a section of degree one. -/
private def completionPullbackPowers {A : CommRingCat.{u}} {W : Scheme.{u}}
    (M : ProjectiveComparison A 1) (f : W ⟶ P M.p) {L : W.Modules}
    (e : (Scheme.Modules.pullback f).obj (modelTwist M.p 1) ≅ L) :
    (n : ℕ) → (Scheme.Modules.pullback f).obj (modelTwist M.p (n : ℤ)) ≅ tensorPower L n
  | 0 => SchemeFoundations.LineBundles.pullbackUnitIso f
  | n + 1 => by
    letI := SchemeFoundations.LineBundles.isIso_pullbackTensorHom f
      (modelTwist_isLineBundle M (n : ℤ)) (modelTwist_isLineBundle M 1)
    exact (Scheme.Modules.pullback f).mapIso (completionProjectiveMul M n).symm ≪≫
      asIso (SchemeFoundations.LineBundles.pullbackTensorHom f _ _) ≪≫
        SchemeFoundations.LineBundles.tensorIso (completionPullbackPowers M f e n) e

section PullbackSectionProduct

open SchemeFoundations.LineBundleSpecs (tensorSection)
open SchemeFoundations.LineBundles (pullbackSection pullbackTensorHom
  pullbackTensorHom_section tensorMap tensorMap_section tensorIso)
open private pullbackSection_map from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem completionPullbackPowers_succ_section {A : CommRingCat.{u}} {W : Scheme.{u}}
    (M : ProjectiveComparison A 1) (f : W ⟶ P M.p) {L : W.Modules}
    (e : (Scheme.Modules.pullback f).obj (modelTwist M.p 1) ≅ L)
    (n : ℕ) (U : (P M.p).Opens)
    (s : Γ(modelTwist M.p (n : ℤ), U)) (t : Γ(modelTwist M.p 1, U)) :
    (completionPullbackPowers M f e (n + 1)).hom.app (f ⁻¹ᵁ U)
      (pullbackSection f ((completionProjectiveMul M n).hom.app U
        (tensorSection _ _ U s t))) =
      tensorSection _ _ (f ⁻¹ᵁ U)
        ((completionPullbackPowers M f e n).hom.app (f ⁻¹ᵁ U) (pullbackSection f s))
        (e.hom.app (f ⁻¹ᵁ U) (pullbackSection f t)) := by
  simp only [completionPullbackPowers, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    asIso_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [pullbackSection_map]
  have hcancel :
      (completionProjectiveMul M n).inv.app U
        ((completionProjectiveMul M n).hom.app U (tensorSection _ _ U s t)) =
      tensorSection _ _ U s t := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id,
      Scheme.Modules.Hom.id_app]
    rfl
  rw [hcancel, pullbackTensorHom_section]
  exact tensorMap_section _ _ _ _ _

end PullbackSectionProduct

set_option backward.isDefEq.respectTransparency false in
private def pullbackIsoPushforwardInv {X Y : Scheme.{u}} (f : X ≅ Y) :
    Scheme.Modules.pullback f.hom ≅ Scheme.Modules.pushforward f.inv := by
  let μ {S T : Scheme.{u}} (g : S ⟶ T) (h : T ⟶ S) (eq : g ≫ h = 𝟙 S) :
      Scheme.Modules.pushforward g ⋙ Scheme.Modules.pushforward h ≅ 𝟭 S.Modules :=
    Scheme.Modules.pushforwardComp g h ≪≫ Scheme.Modules.pushforwardCongr eq ≪≫
      Scheme.Modules.pushforwardId S
  let E : Y.Modules ≌ X.Modules := CategoryTheory.Equivalence.mk
    (Scheme.Modules.pushforward f.inv) (Scheme.Modules.pushforward f.hom)
    (μ f.inv f.hom f.inv_hom_id).symm (μ f.hom f.inv f.hom_inv_id)
  exact (Scheme.Modules.pullbackPushforwardAdjunction f.hom).leftAdjointUniq E.toAdjunction

open private pushforwardCohomology from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SerreVanishingFiniteness

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem projectivePower_isZero_H1 {A : CommRingCat.{u}} {W : Scheme.{u}}
    (M : ProjectiveComparison A 1) (f : W ≅ P M.p) (p : W ⟶ Spec A)
    (hf : f.hom ≫ (Model M.p).hom = p) {L : W.Modules} (n : ℕ)
    (e : (Scheme.Modules.pullback f.hom).obj (modelTwist M.p (n : ℤ)) ≅ tensorPower L n) :
    IsZero ((baseCohomologyValue p ⊤ 1).obj (tensorPower L n)) := by
  let t := modelTwist M.p (n : ℤ)
  have htwist :
      IsZero ((baseCohomologyValue (Model M.p).hom ⊤ 1).obj t) := by
    have transport (P Q : Over (Spec A)) (h : P = Q) (N : Q.left.Modules)
        (hN : IsZero ((baseCohomologyValue P.hom ⊤ 1).obj
          (cast (congrArg (fun Y : Over (Spec A) ↦ Y.left.Modules) h.symm) N))) :
        IsZero ((baseCohomologyValue Q.hom ⊤ 1).obj N) := by
      subst Q
      exact hN
    refine transport _ _ (model_eq A 1 M.p) t ?_
    rw [← M.actual_twist]
    exact SchemeFoundations.ProjectiveLineTwistSectionProducts.projectiveLine_twist_isZero_H1
      A (n : ℤ) (by omega)
  letI : t.IsQuasicoherent := M.quasicoherent (n : ℤ)
  have hi : f.inv ≫ p = (Model M.p).hom := by
    rw [← hf, ← Category.assoc, f.inv_hom_id, Category.id_comp]
  let K := baseCohomologyValue p ⊤ 1
  have hp : IsZero (K.obj ((Scheme.Modules.pushforward f.inv).obj t)) := by
    apply IsZero.of_iso (Y := (baseCohomologyValue (f.inv ≫ p) ⊤ 1).obj t)
      (e := pushforwardCohomology f.inv p t 1)
    rw [hi]
    exact htwist
  exact hp.of_iso (K.mapIso (e.symm ≪≫ (pullbackIsoPushforwardInv f).app t))

private theorem thickeningTransition_zero_surjective {W : Scheme.{u}} (J : W.IdealSheafData) :
    Function.Surjective (thickeningTransition J (Nat.le_succ 0)).appTop := by
  have : IsEmpty (thickening J 0) := by
    change IsEmpty (J ^ 0).subscheme
    rw [pow_zero, Scheme.IdealSheafData.one_eq_top]
    infer_instance
  have ht : (⊤ : (thickening J 0).Opens) = ⊥ := by
    ext x
    exact isEmptyElim x
  have : Subsingleton Γ(thickening J 0, ⊤) := by
    rw [ht]
    infer_instance
  exact fun x ↦ ⟨0, Subsingleton.elim _ _⟩

set_option maxHeartbeats 1000000 in
private theorem adjacentRestrictionsSurjective {k : Type u} [Field k] {W : Scheme.{u}}
    [IsLocallyNoetherian W] (J : W.IdealSheafData) (p : W ⟶ Spec (.of k))
    (M : ProjectiveComparison (.of k) 1) (f : thickening J 1 ≅ P M.p)
    (hf : f.hom ≫ (Model M.p).hom = thickeningι J 1 ≫ p)
    {L : (thickening J 1).Modules} (hL : IsLineBundle L)
    (e : (Scheme.Modules.pullback f.hom).obj (modelTwist M.p 1) ≅ L)
    (comparison : ∀ n : ℕ, 0 < n →
      Specs.SchemeFoundations.NilpotentCartierThickeningLayers.LayerComparison J n (tensorPower L n))
    (surjectivity : Specs.SchemeFoundations.NilpotentCartierThickeningLayers.surjectiveOfPowerH1Type.{u})
    (n : ℕ) : Function.Surjective (thickeningTransition J (Nat.le_succ n)).appTop := by
  by_cases hn : 0 < n
  · exact surjectivity J p hL n (comparison n hn)
      (projectivePower_isZero_H1 M f _ hf n (completionPullbackPowers M f.hom e n))
  · obtain rfl : n = 0 := by omega
    exact thickeningTransition_zero_surjective J

end ProjectivePowers


section SectionTransport

open SchemeFoundations.LineBundles (pullbackSection pullbackUnitIso)
open private restrictPullbackSection_hom pullbackUnitIso_section
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

variable {W V : Scheme.{u}}

private def pullGlobalSection (f : W ⟶ V) {M : V.Modules} (s : Γ(M, ⊤)) :
    Γ((Scheme.Modules.pullback f).obj M, ⊤) :=
  pullbackSection f s

private def transportSection (f : W ⟶ V) {M : V.Modules} {N : W.Modules}
    (e : (Scheme.Modules.pullback f).obj M ≅ N) (s : Γ(M, ⊤)) : Γ(N, ⊤) :=
  e.hom.app ⊤ (pullGlobalSection f s)

private theorem pullGlobalSection_bijective (f : W ⟶ V) [IsIso f] (M : V.Modules) :
    Function.Bijective (pullGlobalSection (M := M) f) := by
  let U : V.Opens := ⊤
  have h : f ''ᵁ (f ⁻¹ᵁ U) = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.opensRange_of_isIso,
      top_inf_eq]
  have hb : Function.Bijective (pullbackSection (M := M) (U := U) f) := by
    rw [show (pullbackSection (M := M) (U := U) f) = fun s ↦
        ((Scheme.Modules.restrictFunctorIsoPullback f).hom.app M).app (f ⁻¹ᵁ U)
          (show Γ(M.restrict f, f ⁻¹ᵁ U) from
            M.presheaf.map (homOfLE (f.image_preimage_le U)).op s) from
      funext fun s ↦ (restrictPullbackSection_hom f M U s).symm]
    apply Function.Bijective.comp
    · exact ConcreteCategory.bijective_of_isIso _
    · have hi : IsIso (M.presheaf.map (homOfLE (f.image_preimage_le U)).op) := by
        rw [show homOfLE (f.image_preimage_le U) = eqToHom h from Subsingleton.elim ..]
        infer_instance
      exact ConcreteCategory.bijective_of_isIso _
  exact hb

private theorem transportSection_bijective (f : W ⟶ V) [IsIso f]
    {M : V.Modules} {N : W.Modules} (e : (Scheme.Modules.pullback f).obj M ≅ N) :
    Function.Bijective (transportSection f e) :=
  (ConcreteCategory.bijective_of_isIso _).comp (pullGlobalSection_bijective f M)

private theorem transportSection_add (f : W ⟶ V)
    {M : V.Modules} {N : W.Modules} (e : (Scheme.Modules.pullback f).obj M ≅ N)
    (s t : Γ(M, ⊤)) :
    transportSection f e (s + t) = transportSection f e s + transportSection f e t := by
  let g : Γ(M, ⊤) →+ Γ((Scheme.Modules.pullback f).obj M, ⊤) :=
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app ⊤).hom
  exact ((e.hom.app ⊤).hom.comp g).map_add s t

private theorem pullGlobalSection_smul (f : W ⟶ V)
    {M : V.Modules} (a : Γ(V, ⊤)) (s : Γ(M, ⊤)) :
    pullGlobalSection f (a • s) = f.appTop a • pullGlobalSection f s := by
  let U : V.Opens := ⊤
  have ha : pullbackSection f (a • s) = f.app U a • pullbackSection f s :=
    Scheme.Modules.Hom.app_smul ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M) a s
  exact ha

private theorem transportSection_smul (f : W ⟶ V)
    {M : V.Modules} {N : W.Modules} (e : (Scheme.Modules.pullback f).obj M ≅ N)
    (a : Γ(V, ⊤)) (s : Γ(M, ⊤)) :
    transportSection f e (a • s) = f.appTop a • transportSection f e s := by
  unfold transportSection
  rw [pullGlobalSection_smul]
  exact Scheme.Modules.Hom.app_smul e.hom _ _

private theorem pullGlobalSection_one (f : W ⟶ V) :
    transportSection f (pullbackUnitIso f) (1 : Γ(V, ⊤)) = (1 : Γ(W, ⊤)) := by
  unfold transportSection pullGlobalSection
  exact (pullbackUnitIso_section f ⊤ 1).trans (map_one f.appTop.hom)

end SectionTransport


section ProjectiveModel

open Specs.SchemeFoundations.ProjectiveTwistSheaves (Model P model_eq modelTwist twist)
open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison GlobalSections)
open Specs.SchemeFoundations.ProjectiveLineTwistSectionProducts
open LinearAlgebraicGroups.Specs.FlagCohomology (groundRingHomOpen_top)
open Specs.SchemeFoundations.RelativeProjectiveSpace (projectiveSpace)
open MvPolynomial

variable {k : Type u} [Field k] {W : Scheme.{u}}

private theorem globalBaseMap_comp {R : CommRingCat.{u}} {U V : Scheme.{u}}
    (f : U ⟶ V) (q : V ⟶ Spec R) :
    globalBaseMap (f ≫ q) = globalBaseMap q ≫ f.appTop := by
  rw [globalBaseMap_eq, globalBaseMap_eq, Scheme.Hom.comp_appTop, Category.assoc]

private def modelPullbackIso {R : CommRingCat.{u}}
    {U V : Over (Spec R)} (h : U = V) (f : W ⟶ U.left) (M : V.left.Modules) :
    (Scheme.Modules.pullback (f ≫ (eqToIso h).hom.left)).obj M ≅
      (Scheme.Modules.pullback f).obj (cast (congrArg (fun T : Over (Spec R) ↦ T.left.Modules)
        h.symm) M) := by
  subst V
  exact eqToIso (by simp)

private theorem modelGroundBijective
    (M : ProjectiveComparison (.of k) 1) (S : SectionComparison M) :
    Function.Bijective (globalBaseMap (Model M.p).hom) := by
  have hsc (a : k) :
      (S.homogeneous 0 (globalBaseMap (Model M.p).hom a)).val = C a := by
    have h := S.scalar a
    rw [groundRingHomOpen_top] at h
    rw [globalBaseMap_eq]
    exact h
  refine ⟨?_, ?_⟩
  · intro a b h
    apply C_injective (σ := Fin 2)
    rw [← hsc a, ← hsc b, h]
  · intro s
    let P := S.homogeneous 0 s
    have hP : P.val.IsHomogeneous 0 := P.property
    let a := P.val.coeff 0
    have ha : P.val = C a := totalDegree_eq_zero_iff_eq_C.mp
      (Nat.le_zero.mp hP.totalDegree_le)
    refine ⟨a, (S.homogeneous 0).injective (Subtype.ext ?_)⟩
    exact (hsc a).trans ha.symm

private theorem polynomialRestriction_eq_eval₂ {A : CommRingCat.{u}} [Algebra k A]
    (F : W ⟶ Spec A) (J : W.IdealSheafData) (t : Fin 2 → A) (n : ℕ)
    (Q : MvPolynomial (Fin 2) k) :
    polynomialRestriction F J t n Q =
      Q.eval₂ ((globalBaseMap (thickeningι J n ≫ F ≫
        Spec.map (CommRingCat.ofHom (algebraMap k A)))).hom)
        (fun j ↦ baseRestriction F J n (t j)) := by
  rw [show (globalBaseMap (thickeningι J n ≫ F ≫
      Spec.map (CommRingCat.ofHom (algebraMap k A)))).hom =
        (baseRestriction F J n).comp (algebraMap k A) from
      RingHom.ext (scalarRestriction_eq F J n (CommRingCat.ofHom (algebraMap k A)))]
  change baseRestriction F J n (aeval (R := k) t Q) = _
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  rfl

private theorem degreeZeroPolynomial_surjective_injective {A : CommRingCat.{u}} [Algebra k A]
    (F : W ⟶ Spec A) (J : W.IdealSheafData) (t : Fin 2 → A)
    (h : Function.Bijective (globalBaseMap (thickeningι J 1 ≫ F ≫
      Spec.map (CommRingCat.ofHom (algebraMap k A))))) :
    (∀ b, ∃ Q : MvPolynomial (Fin 2) k, Q.IsHomogeneous 0 ∧
      polynomialRestriction F J t 1 Q = b) ∧
    ∀ Q : MvPolynomial (Fin 2) k, Q.IsHomogeneous 0 →
      polynomialRestriction F J t 1 Q = 0 → Q = 0 := by
  constructor
  · intro b
    obtain ⟨a, ha⟩ := h.surjective b
    refine ⟨C a, isHomogeneous_C _ _, ?_⟩
    simpa only [polynomialRestriction_eq_eval₂, eval₂_C] using ha
  · intro Q hQ he
    let a := Q.coeff 0
    have ha : Q = C a := totalDegree_eq_zero_iff_eq_C.mp
      (Nat.le_zero.mp hQ.totalDegree_le)
    rw [ha] at he ⊢
    rw [polynomialRestriction_eq_eval₂, eval₂_C] at he
    have hz := h.injective (he.trans (map_zero (globalBaseMap
      (thickeningι J 1 ≫ F ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)))).hom).symm)
    simp only [hz, map_zero]

end ProjectiveModel


section ProjectiveCoordinates

open SchemeFoundations.LineBundleSpecs (tensor tensorPower tensorSection)
open Specs.SchemeFoundations.NilpotentCartierThickeningLayers (tensorList)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (Model P modelTwist)
open Specs.SchemeFoundations.ProjectiveTwistCohomology (ProjectiveComparison GlobalSections)
open Specs.SchemeFoundations.ProjectiveLineTwistSectionProducts
open MvPolynomial

variable {k : Type u} [Field k] {W : Scheme.{u}}
variable (M : ProjectiveComparison (.of k) 1) (S : SectionComparison M)
variable (f : W ⟶ P M.p) {L : W.Modules}
variable (e : (Scheme.Modules.pullback f).obj (modelTwist M.p 1) ≅ L)

/-- The transported standard coordinate sections of the conormal line. -/
private def conormalCoordinate (j : Fin 2) : Γ(L, ⊤) :=
  transportSection f e (coordinateSection M S j)

private def projectiveListSection : (js : List (Fin 2)) → GlobalSections M.p (js.length : ℤ)
  | [] => (1 : Γ(P M.p, ⊤))
  | j :: js => sectionProduct M (projectiveListSection js) (coordinateSection M S j)

private theorem projectiveListSection_polynomial (js : List (Fin 2)) :
    (S.homogeneous js.length (projectiveListSection M S js)).val =
      (js.map (MvPolynomial.X (R := k))).prod := by
  induction js with
  | nil =>
    have h := S.scalar (1 : k)
    have h₁ : LinearAlgebraicGroups.Specs.FlagCohomology.groundRingHomOpen (Model M.p) ⊤
        (1 : k) = (1 : Γ(P M.p, ⊤)) := map_one _
    have h₂ : (MvPolynomial.C (1 : k) : MvPolynomial (Fin 2) k) = 1 := map_one _
    rw [h₁, h₂] at h
    exact h
  | cons j js ih =>
    change (S.homogeneous (js.length + 1)
      (sectionProduct M (e := 1) (projectiveListSection M S js) (coordinateSection M S j))).val =
        MvPolynomial.X j * (js.map (MvPolynomial.X (R := k))).prod
    refine (S.multiply (d := js.length) (e := 1) _ _).trans ?_
    have hX : (S.homogeneous 1 (coordinateSection M S j)).val = MvPolynomial.X j :=
      congrArg Subtype.val ((S.homogeneous 1).apply_symm_apply _)
    rw [ih, hX, mul_comm]

private def tensorCoordinates (s : Fin 2 → Γ(L, ⊤)) :
    (js : List (Fin 2)) → Γ(tensorPower L js.length, ⊤)
  | [] => (1 : Γ(W, ⊤))
  | j :: js => tensorSection _ _ ⊤ (tensorCoordinates s js) (s j)

set_option backward.isDefEq.respectTransparency false in
private theorem tensorCoordinates_eq (s : Fin 2 → Γ(L, ⊤)) (js : List (Fin 2)) :
    tensorCoordinates s js = cast (congrArg (fun n ↦ (Γ(tensorPower L n, ⊤) : Type u))
      (List.length_map s (as := js))) (tensorList (js.map s)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [tensorCoordinates, ih]
    let T (a : ℕ) : Type u := Γ(tensorPower L a, ⊤)
    let step (a : ℕ) (z : T a) : T (a + 1) := tensorSection _ _ ⊤ z (s j)
    have transport {a b : ℕ} (h : a = b) (t : T a) :
        step b (cast (congrArg T h) t) =
          cast (congrArg T (congrArg (· + 1) h)) (step a t) := by
      cases h
      rfl
    exact transport (List.length_map s (as := js)) (tensorList (js.map s))

private theorem transportProjectiveListSection (js : List (Fin 2)) :
    transportSection f (completionPullbackPowers M f e js.length) (projectiveListSection M S js) =
      tensorCoordinates (conormalCoordinate M S f e) js := by
  induction js with
  | nil =>
    exact pullGlobalSection_one f
  | cons j js ih =>
    change transportSection f (completionPullbackPowers M f e (js.length + 1))
        (sectionProduct M (e := 1) (projectiveListSection M S js) (coordinateSection M S j)) =
      tensorSection _ _ ⊤ (tensorCoordinates (conormalCoordinate M S f e) js)
        (conormalCoordinate M S f e j)
    rw [← ih]
    exact completionPullbackPowers_succ_section M f e js.length ⊤ _ _

private def conormalPolynomialSections [IsIso f] (n : ℕ) :
    homogeneousSubmodule (Fin 2) k n ≃+ Γ(tensorPower L n, ⊤) :=
  ((S.homogeneous n).symm.toAddEquiv).trans
    (AddEquiv.ofBijective
      (AddMonoidHom.mk' (transportSection f (completionPullbackPowers M f e n))
        (transportSection_add f _))
      (transportSection_bijective f _))

private theorem conormalPolynomialSections_product [IsIso f]
    (js : List (Fin 2)) (n : ℕ) (h : js.length = n) :
    conormalPolynomialSections M S f e n
      ⟨(js.map (MvPolynomial.X (R := k))).prod, h ▸ listVariables_homogeneous js⟩ =
    cast (congrArg (fun m ↦ (Γ(tensorPower L m, ⊤) : Type u))
        ((List.length_map (conormalCoordinate M S f e) (as := js)).trans h))
      (tensorList (js.map (conormalCoordinate M S f e))) := by
  subst n
  change transportSection f (completionPullbackPowers M f e js.length) ((S.homogeneous _).symm _) = _
  rw [show (S.homogeneous js.length).symm
      ⟨(js.map (MvPolynomial.X (R := k))).prod, listVariables_homogeneous js⟩ =
      projectiveListSection M S js from
    (S.homogeneous js.length).symm_apply_eq.mpr
      (Subtype.ext (projectiveListSection_polynomial M S js).symm)]
  exact (transportProjectiveListSection M S f e js).trans (tensorCoordinates_eq _ js)

open LinearAlgebraicGroups.Specs.OrderedCechComparison (groundRingHom)

set_option backward.isDefEq.respectTransparency false in
private theorem conormalPolynomialSections_smul [IsIso f]
    (r : k →+* Γ(W, ⊤))
    (hr : ∀ a, f.appTop (groundRingHom (Over.mk (Model M.p).hom) a) = r a)
    (n : ℕ) (a : k) (Q : homogeneousSubmodule (Fin 2) k n) :
    conormalPolynomialSections M S f e n (a • Q) =
      r a • conormalPolynomialSections M S f e n Q := by
  change transportSection f (completionPullbackPowers M f e n) ((S.homogeneous n).symm (a • Q)) =
    r a • transportSection f (completionPullbackPowers M f e n) ((S.homogeneous n).symm Q)
  rw [LinearEquiv.map_smul]
  change transportSection f (completionPullbackPowers M f e n)
      (groundRingHom (Over.mk (Model M.p).hom) a •
        (show Γ(modelTwist M.p (n : ℤ), ⊤) from (S.homogeneous n).symm Q)) = _
  rw [transportSection_smul, hr]

private theorem conormalPolynomialSections_smul_over [IsIso f]
    (p : W ⟶ Spec (.of k)) (hf : f ≫ (Model M.p).hom = p)
    (n : ℕ) (a : k) (Q : homogeneousSubmodule (Fin 2) k n) :
    conormalPolynomialSections M S f e n (a • Q) =
      globalBaseMap p a • conormalPolynomialSections M S f e n Q := by
  refine conormalPolynomialSections_smul M S f e (globalBaseMap p).hom ?_ n a Q
  intro b
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ (Model M.p).hom.appTop ≫ f.appTop) b =
    globalBaseMap p b
  rw [← Scheme.Hom.comp_appTop, hf, globalBaseMap_eq]

end ProjectiveCoordinates


open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open SchemeFoundations.LineBundleSpecs (sectionMap restrictSection)
open private pullback_frame_bijective pullbackSection_restrict restrictModule_comp
  moduleHom_naturality from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine

set_option backward.isDefEq.respectTransparency false in
private theorem restrict_transported_section_bijective {Y Z : Scheme.{u}} (f : Y ⟶ Z)
    {M : Z.Modules} {N : Y.Modules} (e : (Scheme.Modules.pullback f).obj M ≅ N)
    {U : Z.Opens} {s : Γ(M, ⊤)}
    (hs : IsIso (sectionMap (restrictModule (V := U) le_top s)))
    {V : Y.Opens} (h : V ≤ f ⁻¹ᵁ U) :
    Function.Bijective (fun r : Γ(Y, V) ↦ r • restrictSection (V := V) (homOfLE le_top)
      (e.hom.app ⊤ (LineBundles.pullbackSection f s))) := by
  have hb := pullback_frame_bijective f (restrictModule (V := U) le_top s) hs h
  rw [pullbackSection_restrict] at hb
  simp only [restrictModule_comp] at hb
  let s' : Γ((Scheme.Modules.pullback f).obj M, ⊤) := LineBundles.pullbackSection f s
  have he := (ConcreteCategory.bijective_of_isIso (e.hom.app V)).comp hb
  change Function.Bijective (fun r : Γ(Y, V) ↦ e.hom.app V (r • restrictModule (V := V) le_top s')) at he
  simp only [Scheme.Modules.Hom.app_smul, ← moduleHom_naturality] at he
  exact he


section ConormalGeneration

local notation "thickening" => Specs.SchemeFoundations.NilpotentCartierThickeningLayers.thickening
local notation "thickeningTransition" => Specs.SchemeFoundations.NilpotentCartierThickeningLayers.thickeningTransition
local notation "thickeningι" => Specs.SchemeFoundations.NilpotentCartierThickeningLayers.thickeningι

open SchemeFoundations.LineBundleSpecs (restrictSection)
open Specs.SchemeFoundations.NilpotentCartierThickeningLayers
  (LayerComparison firstInclusion firstPush thickeningTransition_comp_ι
    thickeningLayerMap layerInclusion layerGlobalValue)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem ker_eq_span_of_affine_neighborhoods {Y X : Scheme.{u}}
    (j : Y ⟶ X) [QuasiCompact j] (x : Fin 2 → Γ(X, ⊤)) (hx : ∀ i, j.appTop (x i) = 0)
    (h : ∀ z : X, ∃ U : X.affineOpens, z ∈ U.1 ∧
      j.ker.ideal U ≤ Ideal.span (Set.range (fun i ↦ X.presheaf.map
        (homOfLE (show U.1 ≤ ⊤ from le_top)).op (x i)))) :
    j.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range x)) := by
  classical
  let D := Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range x))
  change j.ker = D
  have hD (U : X.affineOpens) : D.ideal U =
      Ideal.span (Set.range (fun i ↦ X.presheaf.map
        (homOfLE (show U.1 ≤ ⊤ from le_top)).op (x i))) := by
    change (Scheme.IdealSheafData.ofIdealTop _).ideal U = _
    rw [Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_span, ← Set.range_comp]
    rfl
  choose V hV using h
  let cover := X.openCoverOfIsOpenCover (fun z ↦ (V z).1)
    (show IsOpenCover (fun z ↦ (V z).1) from by
      apply top_unique
      intro z _
      exact Opens.mem_iSup.mpr ⟨z, (hV z).1⟩)
  let : ∀ z, IsAffine (cover.X z) := fun z ↦ (V z).2
  apply le_antisymm
  · apply ideal_le_of_affineCover _ _ cover
    intro z
    have hU : (⟨(cover.f z).opensRange, isAffineOpen_opensRange (cover.f z)⟩ : X.affineOpens) =
        V z := Subtype.ext (Scheme.Opens.opensRange_ι (V z).1)
    rw [hU, hD]
    exact (hV z).2
  · intro U
    rw [hD, j.ker_apply]
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change (j.app U.1) (X.presheaf.map (homOfLE (show U.1 ≤ ⊤ from le_top)).op (x i)) = 0
    have hz : j.app ⊤ (x i) = 0 := hx i
    rw [← ConcreteCategory.comp_apply, j.naturality (homOfLE (show U.1 ≤ ⊤ from le_top)).op,
      ConcreteCategory.comp_apply, hz, map_zero]

private abbrev structureRestriction {C B : Scheme.{u}} (j : C ⟶ B) :
    (SchemeFoundations.LineBundleSpecs.unit B : B.Modules) ⟶
      (Scheme.Modules.pushforward j).obj (SchemeFoundations.LineBundleSpecs.unit C) :=
  SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem kernelApp_mul_of_localFrame {C B : Scheme.{u}} (j : C ⟶ B)
    [IsClosedImmersion j] {L : C.Modules}
    (e : (Scheme.Modules.pushforward j).obj L ≅
      kernel (structureRestriction j))
    (V : B.affineOpens) (q : Γ(L, j ⁻¹ᵁ V.1))
    (hq : Function.Surjective (fun b : Γ(C, j ⁻¹ᵁ V.1) ↦ b • q))
    (a : Γ(B, V.1)) (ha : j.app V.1 a = 0) :
    ∃ r : Γ(B, V.1), a = r *
      (show Γ(B, V.1) from (e.hom ≫ kernel.ι (structureRestriction j)).app V.1 q) := by
  let τ := structureRestriction j
  let K := kernelSectionsEquiv τ V.1
  let a' : (SheafOfModules.evaluation B.ringCatSheaf (.op V.1) |>.map τ).hom.ker :=
    ⟨a, ha⟩
  let l := K.symm a'
  have hla : (kernel.ι τ).app V.1 l = a := by
    rw [← kernelSectionsEquiv_apply]
    exact congrArg Subtype.val (K.apply_symm_apply a')
  obtain ⟨b, hb⟩ := hq (e.inv.app V.1 l)
  obtain ⟨r, hr⟩ := j.app_surjective V.1 V.2 b
  refine ⟨r, ?_⟩
  have hrb : r • (show Γ((Scheme.Modules.pushforward j).obj L, V.1) from q) =
      e.inv.app V.1 l := by
    change j.app V.1 r • q = _
    rw [hr]
    exact hb
  have hh := (e.hom ≫ kernel.ι τ).app_smul (U := V.1) r q
  rw [hrb] at hh
  have hinv : e.hom.app V.1 (e.inv.app V.1 l) = l :=
    congrArg (fun f ↦ Scheme.Modules.Hom.app f V.1 l) e.inv_hom_id
  change (kernel.ι τ).app V.1 (e.hom.app V.1 (e.inv.app V.1 l)) = _ at hh
  rw [hinv, hla] at hh
  exact hh

private def structureKernelValue {C B : Scheme.{u}} (j : C ⟶ B) {L : C.Modules}
    (e : (Scheme.Modules.pushforward j).obj L ≅ kernel (structureRestriction j))
    (x : Γ(L, ⊤)) : Γ(B, ⊤) :=
  applyPushedSection j L (e.hom ≫ kernel.ι (structureRestriction j)) x

set_option backward.isDefEq.respectTransparency false in
private theorem structureKernelValue_restrict {C B : Scheme.{u}} (j : C ⟶ B) {L : C.Modules}
    (e : (Scheme.Modules.pushforward j).obj L ≅ kernel (structureRestriction j))
    (V : B.Opens) (x : Γ(L, ⊤)) :
    B.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op (structureKernelValue j e x) =
      (e.hom ≫ kernel.ι (structureRestriction j)).app V
        (restrictSection (homOfLE le_top) (M := L) (V := j ⁻¹ᵁ V) x) :=
  ((e.hom ≫ kernel.ι (structureRestriction j)).mapPresheaf.naturality_apply
    (homOfLE (show V ≤ ⊤ from le_top)).op x).symm

set_option backward.isDefEq.respectTransparency false in
private theorem structureKernelValue_appTop {C B : Scheme.{u}} (j : C ⟶ B) {L : C.Modules}
    (e : (Scheme.Modules.pushforward j).obj L ≅ kernel (structureRestriction j)) (x : Γ(L, ⊤)) :
    j.appTop (structureKernelValue j e x) = 0 := by
  change ((e.hom ≫ kernel.ι (structureRestriction j)) ≫ structureRestriction j).app ⊤ x = 0
  rw [Category.assoc, kernel.condition, comp_zero, Scheme.Modules.Hom.zero_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem structureRestriction_ker_eq_span_of_local_frames {C B : Scheme.{u}}
    (j : C ⟶ B) [IsClosedImmersion j] (hj : Function.Surjective j)
    {L : C.Modules} (e : (Scheme.Modules.pushforward j).obj L ≅ kernel (structureRestriction j))
    (x : Fin 2 → Γ(L, ⊤))
    (hx : ∀ z : C, ∃ U : C.Opens, z ∈ U ∧ ∃ i : Fin 2, ∀ (V : C.Opens) (h : V ≤ U),
      Function.Surjective (fun r : Γ(C, V) ↦
        r • restrictSection (V := V) (homOfLE (h.trans le_top)) (x i))) :
    j.ker = Scheme.IdealSheafData.ofIdealTop (Ideal.span
      (Set.range (fun i ↦ structureKernelValue j e (x i)))) := by
  classical
  apply ker_eq_span_of_affine_neighborhoods j _ (fun i ↦ structureKernelValue_appTop j e (x i))
  intro z
  obtain ⟨z', rfl⟩ := hj z
  obtain ⟨U, hz', i, hi⟩ := hx z'
  let U' : B.Opens :=
    ⟨(j '' (U : Set C)ᶜ)ᶜ, (j.isClosedEmbedding.isClosedMap _ U.2.isClosed_compl).isOpen_compl⟩
  have hz : j z' ∈ U' := by
    rintro ⟨w, hw, heq⟩
    exact hw (j.isClosedEmbedding.injective heq ▸ hz')
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, hVU⟩ := B.isBasis_affineOpens.exists_subset_of_mem_open hz U'.2
  have hV' : j ⁻¹ᵁ V ≤ U := by
    intro w hw
    by_contra hn
    exact hVU hw ⟨w, hn, rfl⟩
  refine ⟨⟨V, hV⟩, hzV, ?_⟩
  rw [j.ker_apply]
  intro a ha
  have ha' : j.app V a = 0 := ha
  let q := restrictSection (V := j ⁻¹ᵁ V) (homOfLE le_top) (x i)
  obtain ⟨r, hr⟩ := kernelApp_mul_of_localFrame j e ⟨V, hV⟩ q (hi _ hV') a ha'
  change a ∈ Ideal.span (Set.range (fun k ↦ B.presheaf.map
    (homOfLE (show V ≤ ⊤ from le_top)).op (structureKernelValue j e (x k))))
  have hmul := hr.trans (congrArg (r * ·) (structureKernelValue_restrict j e V (x i)).symm)
  rw [hmul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem firstTransition_surjective {W : Scheme.{u}} (J : W.IdealSheafData) :
    Function.Surjective (thickeningTransition J (by decide : 1 ≤ 2)) := by
  let a := thickeningι J 1
  let b := thickeningι J 2
  let j := thickeningTransition J (by decide : 1 ≤ 2)
  have hcomp : j ≫ b = a := thickeningTransition_comp_ι J _
  have hrange : Set.range a = Set.range b := by
    change Set.range (J ^ (1 : ℕ)).subschemeι = Set.range (J ^ (2 : ℕ)).subschemeι
    simp only [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_pow_succ]
  intro x
  obtain ⟨y, hy⟩ := hrange.ge ⟨x, rfl⟩
  use y
  apply b.isClosedEmbedding.injective
  change (j ≫ b) y = b x
  rw [hcomp]
  exact hy

private def firstRestrictionComparison {W : Scheme.{u}} (J : W.IdealSheafData)
    {L : (thickening J 1).Modules} (e : LayerComparison J 1 L) :
    (Scheme.Modules.pushforward (firstInclusion J 1)).obj L ≅
      kernel (structureRestriction (firstInclusion J 1)) :=
  e

private theorem firstRestrictionKernelValue {W : Scheme.{u}} (J : W.IdealSheafData)
    {L : (thickening J 1).Modules} (e : LayerComparison J 1 L) (x : Γ(L, ⊤)) :
    structureKernelValue (firstInclusion J 1) (firstRestrictionComparison J e) x =
      layerGlobalValue J (n := 1) (M := L) e x :=
  layerGlobalValueAdd_apply (J := J) (n := 1) (M := L) e x

private theorem ker_eq_span_of_equal_sections {B : Scheme.{u}} (I : B.IdealSheafData)
    {f g : Fin 2 → Γ(B, ⊤)}
    (hf : I = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range f)))
    (h : ∀ i, f i = g i) :
    I = Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range g)) :=
  hf.trans (congrArg (fun z : Fin 2 → Γ(B, ⊤) ↦
    Scheme.IdealSheafData.ofIdealTop (Ideal.span (Set.range z))) (funext h))

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 1200000 in
private theorem thickeningTransition_ker_eq_span_of_local_frames {W : Scheme.{u}}
    (J : W.IdealSheafData) {L : (thickening J 1).Modules} (e : LayerComparison J 1 L)
    (x : Fin 2 → Γ(L, ⊤))
    [IsClosedImmersion (thickeningTransition J (by decide : 1 ≤ 2))]
    (hx : ∀ z : thickening J 1, ∃ U : (thickening J 1).Opens,
      z ∈ U ∧ ∃ i : Fin 2, ∀ (V : (thickening J 1).Opens) (h : V ≤ U),
        Function.Surjective (fun r : Γ(thickening J 1, V) ↦
          r • restrictSection (V := V) (homOfLE (h.trans le_top)) (x i))) :
    (thickeningTransition J (by decide : 1 ≤ 2)).ker =
      Scheme.IdealSheafData.ofIdealTop (Ideal.span
        (Set.range (fun i ↦ layerGlobalValue J (n := 1) (M := L) e (x i)))) := by

  let : IsClosedImmersion (firstInclusion J 1) := inferInstanceAs
    (IsClosedImmersion (thickeningTransition J (by decide : 1 ≤ 2)))
  have h := structureRestriction_ker_eq_span_of_local_frames (L := L)
    (firstInclusion J 1) (firstTransition_surjective J) (firstRestrictionComparison J e) x hx
  exact ker_eq_span_of_equal_sections _ h (fun i ↦ firstRestrictionKernelValue J e (x i))

end ConormalGeneration


section ContractedCurve

local notation "thickening" => Specs.SchemeFoundations.NilpotentCartierThickeningLayers.thickening
local notation "thickeningTransition" => Specs.SchemeFoundations.NilpotentCartierThickeningLayers.thickeningTransition
local notation "thickeningι" => Specs.SchemeFoundations.NilpotentCartierThickeningLayers.thickeningι


open Specs.SchemeFoundations.NilpotentCartierThickeningLayers
  (higherLayersType liftProductType surjectiveOfPowerH1Type thickeningTransition_isClosedImmersionType
    generatesModuloSquare_of_generatesOnSecondType LayerComparison IsPowerComparison layerGlobalValue
    firstInclusion thickeningTransition_comp_ι)
open Specs.SchemeFoundations.ContractedCurveConormalComparison (contractedCurve_conormalTwistType)
open Specs.SchemeFoundations.ProjectiveTwistSheaves (Model P model_eq modelTwist chart)
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)
open SchemeFoundations.LineBundleSpecs (tensorPower)
open MvPolynomial

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The completion calculation for a specified contraction, conditional on the
conormal and nilpotent-thickening comparisons. -/
theorem completion_conditional
    (conormal : contractedCurve_conormalTwistType.{u})
    (higher : higherLayersType.{u})
    (multiply : liftProductType.{u})
    (surjectivity : surjectiveOfPowerH1Type.{u})
    (closedTransition : thickeningTransition_isClosedImmersionType.{u})
    (moduloSquare : generatesModuloSquare_of_generatesOnSecondType.{u}) :
    completionType.{u} := by
  classical
  intro k _ _ X E Y _ _ p _ hp hn i _ hi hm q g y hg hnormal hY hq hproper hstructure hy
  let : IsProper g := hproper
  let : IsIso (structureMap g) := hstructure
  let : IsProper q := ProjectiveMorphismCalculus.isProper_of_classicallyProjective q hq
  let : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian q
  let z := y (closedPoint k)
  let A := Y.presheaf.stalk z
  let m := maximalIdeal A
  let F := localProjection g z
  let J := curveIdeal i g z
  let W := localModel g z
  let : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian F
  let := stalkAlgebra q z
  let φ := Spec.map (CommRingCat.ofHom (algebraMap k A))
  let pW := F ≫ φ
  obtain ⟨M, ⟨S⟩⟩ := ProjectiveLineTwistSectionProducts.projectiveLine_sectionComparison (.of k)
  have hmodel := model_eq (CommRingCat.of k) 1 M.p
  obtain ⟨hPM, _⟩ := ProjectiveLineTwistSectionProducts.projectiveLine_coordinateDivisor M S
  let : IsIntegral (P M.p) := hPM
  obtain ⟨iP⟩ := hi
  let iM : E ≅ P M.p := (Over.forget (Spec (.of k))).mapIso (iP ≪≫ eqToIso hmodel)
  let : IsReduced E := isReduced_of_isOpenImmersion iM.hom
  obtain ⟨hJ, _, _, _, L, e₁, hL, hframes, _, _, j, ⟨c⟩⟩ :=
    conormal p hp hn i ⟨iP⟩ hm q g y hg hnormal hY hq hproper hstructure hy
  let f : thickening J 1 ≅ P M.p :=
    (Over.forget (Spec (.of k))).mapIso (j ≪≫ eqToIso hmodel)
  let C : (Scheme.Modules.pullback f.hom).obj (modelTwist M.p 1) ≅ L :=
    modelPullbackIso hmodel j.hom.left (modelTwist M.p 1) ≪≫
      ((Scheme.Modules.pullback j.hom.left).mapIso
        (eqToIso (M.actual_twist 1)).symm ≪≫ c.symm)
  have hf : f.hom ≫ (Model M.p).hom = thickeningι J 1 ≫ pW := by
    change (j ≪≫ eqToIso hmodel).hom.left ≫ (Model M.p).hom =
      thickeningι J 1 ≫ F ≫ φ
    rw [localProjection_over_base p q g z hg]
    exact (Over.w (j ≪≫ eqToIso hmodel).hom).trans (Category.assoc _ _ _)
  have hfBase : globalBaseMap (thickeningι J 1 ≫ pW) =
      globalBaseMap (Model M.p).hom ≫ f.hom.appTop := by
    rw [← hf, globalBaseMap_comp]
  have hscalar : Function.Bijective (globalBaseMap (thickeningι J 1 ≫ pW)) := by
    rw [hfBase]
    exact (ConcreteCategory.bijective_of_isIso f.hom.appTop).comp (modelGroundBijective M S)
  let : Nontrivial Γ(thickening J 1, ⊤) := hscalar.injective.nontrivial
  choose comparison hcomparison using higher J hJ L hL e₁ hframes
  have hs : ∀ n, Function.Surjective (thickeningTransition J (Nat.le_succ n)).appTop :=
    adjacentRestrictionsSurjective J pW M f hf hL C comparison surjectivity
  obtain ⟨e, he⟩ := contractedCurve_completionEquiv i q g y hy
  let s : Fin 2 → Γ(L, ⊤) := conormalCoordinate M S f.hom C
  have hdegreeOne (j : Fin 2) :
      (thickeningTransition J (by decide : 1 ≤ 2)).appTop (layerGlobalValue J e₁ (s j)) = 0 := by
    change layerGlobalValue J e₁ (s j) ∈
      {b | (thickeningTransition J (by decide : 1 ≤ 2)).appTop b = 0}
    rw [← (layerGlobalValue_kernel e₁).2]
    exact ⟨s j, rfl⟩
  obtain ⟨t, ht, hts⟩ := liftSecondLayerToMaximalIdeal F J e he hs
    (fun j ↦ layerGlobalValue J e₁ (s j)) hdegreeOne
  have hpos (n : ℕ) (hn : 0 < n) (Q : homogeneousSubmodule (Fin 2) k n) :
      polynomialRestriction F J t (n + 1) Q.val =
        layerGlobalValue J (comparison n hn) (conormalPolynomialSections M S f.hom C n Q) := by
    rw [polynomialRestriction_eq_eval₂]
    apply eval₂_eq_layerGlobalValue hn multiply hJ e₁ hframes _ (hcomparison n hn) _ s
    · intro j
      exact ((baseRestrictionFamily F J (t j)).property 2 (n + 1) (by omega)).trans (hts j)
    · intro a Q
      rw [show (firstInclusion J n).appTop
          (globalBaseMap (thickeningι J (n + 1) ≫ pW) a) =
            globalBaseMap (thickeningι J 1 ≫ pW) a from by
          rw [← CommRingCat.comp_apply, ← globalBaseMap_comp, ← Category.assoc,
            thickeningTransition_comp_ι]]
      exact conormalPolynomialSections_smul_over M S f.hom C _ hf n a Q
    · exact fun js h ↦ conormalPolynomialSections_product M S f.hom C js n h
  have hzero := degreeZeroPolynomial_surjective_injective F J t hscalar
  have hlayers (n : ℕ) :
      (∀ b, (thickeningTransition J (Nat.le_succ n)).appTop b = 0 →
        ∃ Q : MvPolynomial (Fin 2) k, Q.IsHomogeneous n ∧
          polynomialRestriction F J t (n + 1) Q = b) ∧
      (∀ Q : MvPolynomial (Fin 2) k, Q.IsHomogeneous n →
        polynomialRestriction F J t (n + 1) Q = 0 → Q = 0) := by
    rcases n with _ | n
    · exact ⟨fun b _ ↦ hzero.1 b, hzero.2⟩
    have hn : 0 < n + 1 := Nat.succ_pos _
    exact homogeneousLayer_of_eval (comparison (n + 1) hn)
      (conormalPolynomialSections M S f.hom C _) _ (hpos _ hn)
  let : IsClosedImmersion (thickeningTransition J (by decide : 1 ≤ 2)) :=
    closedTransition J (by decide)
  have hker := thickeningTransition_ker_eq_span_of_local_frames J e₁ s (by
    intro x
    have hx : f.hom x ∈ (⨆ j, chart M.G {j}) := by rw [M.C.cover]; trivial
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
    refine ⟨f.hom ⁻¹ᵁ chart M.G {j}, hj, j, fun V h ↦ ?_⟩
    exact (restrict_transported_section_bijective f.hom C
      (ProjectiveLineTwistSectionProducts.projectiveLine_coordinateFrames M S j) h).surjective)
  let D := Ideal.span (Set.range (fun j ↦ (globalBaseMap F).hom (t j)))
  have hmap : D.map (thickeningι J 2).appTop.hom =
      Ideal.span (Set.range (fun j ↦ layerGlobalValue J e₁ (s j))) := by
    rw [Ideal.map_span, ← Set.range_comp]
    have hh : (thickeningι J 2).appTop.hom ∘
        (fun j ↦ (globalBaseMap F).hom (t j)) = fun j ↦ layerGlobalValue J e₁ (s j) := by
      funext j
      rw [Function.comp_apply, ← hts j]
      exact (congrArg (fun f : A ⟶ _ ↦ f (t j)) (globalBaseMap_comp (thickeningι J 2) F)).symm
    rw [hh]
  have hD : D ≤ m.map (globalBaseMap F).hom :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact Ideal.mem_map_of_mem _ (ht j))
  have hgen := (moduloSquare J D (hker.trans (congrArg
    (fun I ↦ Scheme.IdealSheafData.ofIdealTop I) hmap.symm))).trans
    (sup_le_sup_right (show Scheme.IdealSheafData.ofIdealTop D ≤ extendedIdeal F m by
      intro U
      simp only [extendedIdeal, Scheme.IdealSheafData.ofIdealTop_ideal]
      exact Ideal.map_mono hD) _)
  exact contractCompletion_of_homogeneousLayers i q g y hy
    (rationalPoint_stalkDimension q y hy.over hY) e he t ht
    (fun n ↦ (hlayers n).1) (fun n ↦ (hlayers n).2) hgen

/-- Existence of a contraction with the completed local description, conditional on
existence of the preceding contraction and the same layer comparisons. -/
theorem existsCompletedContraction_conditional
    (contract : contractionType.{u})
    (conormal : contractedCurve_conormalTwistType.{u})
    (higher : higherLayersType.{u})
    (multiply : liftProductType.{u})
    (surjectivity : surjectiveOfPowerH1Type.{u})
    (closedTransition : thickeningTransition_isClosedImmersionType.{u})
    (moduloSquare : generatesModuloSquare_of_generatesOnSecondType.{u}) :
    existsCompletedContractionType.{u} :=
  existsCompletedContraction_of_completion contract
    (completion_conditional conormal higher multiply surjectivity closedTransition moduloSquare)

end ContractedCurve


end ConditionalCompletion

end SchemeFoundations.CompletionAtContractedCurve

universe v8_closure_4fd2e98072ab5b78_u0
theorem _root_.«SchemeFoundations».«CompletionAtContractedCurve».«completion» : _root_.«Specs».«SchemeFoundations».«CompletionAtContractedCurve».«completionType».{v8_closure_4fd2e98072ab5b78_u0} :=
  @_root_.«SchemeFoundations».«CompletionAtContractedCurve».«completion_conditional».{v8_closure_4fd2e98072ab5b78_u0} (@_root_.«SchemeFoundations».«ContractedCurveConormalComparison».«contractedCurve_conormalTwist».{v8_closure_4fd2e98072ab5b78_u0}) (@_root_.«SchemeFoundations».«NilpotentCartierThickeningLayers».«higherLayers».{v8_closure_4fd2e98072ab5b78_u0}) (@_root_.«SchemeFoundations».«NilpotentCartierThickeningLayers».«liftProduct».{v8_closure_4fd2e98072ab5b78_u0}) (@_root_.«SchemeFoundations».«NilpotentCartierThickeningLayers».«surjectiveOfPowerH1».{v8_closure_4fd2e98072ab5b78_u0}) (@_root_.«SchemeFoundations».«NilpotentCartierThickeningLayers».«thickeningTransition_isClosedImmersion».{v8_closure_4fd2e98072ab5b78_u0}) (@_root_.«SchemeFoundations».«NilpotentCartierThickeningLayers».«generatesModuloSquare_of_generatesOnSecond».{v8_closure_4fd2e98072ab5b78_u0})
theorem _root_.«SchemeFoundations».«CompletionAtContractedCurve».«existsCompletedContraction» : _root_.«Specs».«SchemeFoundations».«CompletionAtContractedCurve».«existsCompletedContractionType».{v8_closure_4fd2e98072ab5b78_u0} :=
  @_root_.«SchemeFoundations».«CompletionAtContractedCurve».«existsCompletedContraction_conditional».{v8_closure_4fd2e98072ab5b78_u0} (@_root_.«SchemeFoundations».«ContractingLinearSystem».«contraction».{v8_closure_4fd2e98072ab5b78_u0}) (@_root_.«SchemeFoundations».«ContractedCurveConormalComparison».«contractedCurve_conormalTwist».{v8_closure_4fd2e98072ab5b78_u0}) (@_root_.«SchemeFoundations».«NilpotentCartierThickeningLayers».«higherLayers».{v8_closure_4fd2e98072ab5b78_u0}) (@_root_.«SchemeFoundations».«NilpotentCartierThickeningLayers».«liftProduct».{v8_closure_4fd2e98072ab5b78_u0}) (@_root_.«SchemeFoundations».«NilpotentCartierThickeningLayers».«surjectiveOfPowerH1».{v8_closure_4fd2e98072ab5b78_u0}) (@_root_.«SchemeFoundations».«NilpotentCartierThickeningLayers».«thickeningTransition_isClosedImmersion».{v8_closure_4fd2e98072ab5b78_u0}) (@_root_.«SchemeFoundations».«NilpotentCartierThickeningLayers».«generatesModuloSquare_of_generatesOnSecond».{v8_closure_4fd2e98072ab5b78_u0})
