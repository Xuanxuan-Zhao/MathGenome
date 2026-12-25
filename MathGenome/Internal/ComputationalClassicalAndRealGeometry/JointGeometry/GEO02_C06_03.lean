import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_SignMatrix
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_03
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.BigOperators.Fin

namespace JointGeometry.GEO02_C06_03

open Polynomial
open Specs.JointGeometry.GEO02_IndexDefs
open Specs.JointGeometry.GEO02_C06_02 (intervalRoots intervalQuery)
open Specs.GEO02.EffectiveIndex
open Specs.JointGeometry.GEO02_C06_03 hiding countCode
open SignMatrix (ExponentVector SignVector signValue)
open scoped Classical

open private monomial_exact scalar_one mul_correct pow_exact
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_01_Effective

def countCode : CountCodeType := @Specs.JointGeometry.GEO02_C06_03.countCode

private theorem signValue_encodeSign (t : SignType) :
    signValue (encodeSign t) = (t : ℤ) := by
  cases t <;> rfl

private theorem sign_eval_queryPolynomial {s : ℕ} (Q : Fin s → ℝ[X]) (e : ExponentVector s)
    (r : ℝ) :
    (SignType.sign ((queryPolynomial Q e).eval r) : ℤ) =
      ∏ i, signValue (signPattern Q r i) ^ (e i : ℕ) := by
  let f : ℝ[X] →* ℤ :=
    (SignType.castHom : SignType →*₀ ℤ).toMonoidHom.comp
      (signHom.toMonoidHom.comp (evalRingHom r).toMonoidHom)
  change f (∏ i, Q i ^ (e i : ℕ)) = _
  simp only [map_prod, map_pow, signPattern, signValue_encodeSign]
  rfl

theorem queryMoments : QueryMoments := by
  intro s P Q a b e
  let w : SignVector s → ℤ := fun σ => ∏ i, signValue (σ i) ^ (e i : ℕ)
  unfold tarskiQuery
  simp_rw [sign_eval_queryPolynomial]
  change ∑ r ∈ interiorRoots P a b, w (signPattern Q r) =
    ∑ σ, (patternCount (interiorRoots P a b) Q σ : ℤ) * w σ
  rw [← Finset.sum_fiberwise' (interiorRoots P a b) (signPattern Q) w]
  simp [patternCount, Finset.sum_const]

theorem openRecovery : OpenRecovery := by
  intro s P Q a b _ _ σ
  simp_rw [queryMoments P Q a b]
  exact SignMatrix.recover_integerWeights s
    (fun τ => (patternCount (interiorRoots P a b) Q τ : ℤ)) σ

private theorem endpointCount_eq_sum {s : ℕ} (P : ℝ[X]) (Q : Fin s → ℝ[X]) (t : EReal)
    (included : Bool) (σ : SignVector s) (hP : P ≠ 0) :
    endpointCount P Q t included σ =
      ∑ r ∈ P.roots.toFinset,
        if (included = true ∧ (r : EReal) = t) ∧ signPattern Q r = σ then 1 else 0 := by
  cases included with
  | false => simp [endpointCount]
  | true =>
    refine EReal.rec ?_ (fun x => ?_) ?_ t
    · simp [endpointCount]
    · change (if P.eval x = 0 ∧ signPattern Q x = σ then 1 else 0) =
        ∑ r ∈ P.roots.toFinset,
          if (true = true ∧ (r : EReal) = (x : EReal)) ∧ signPattern Q r = σ then 1 else 0
      simp only [eq_self, true_and, EReal.coe_eq_coe_iff, ite_and, Finset.sum_ite_eq',
        Multiset.mem_toFinset, mem_roots hP, Polynomial.IsRoot]
    · simp [endpointCount]

theorem endpointCounts : EndpointCounts := by
  intro s P Q a b left right hP hab σ
  rw [endpointCount_eq_sum P Q a left σ hP, endpointCount_eq_sum P Q b right σ hP]
  simp only [patternCount, Finset.card_eq_sum_ones, intervalRoots, interiorRoots,
    Finset.filter_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases ha : a = (r : EReal)
  · subst a
    simp [hab, hab.ne]
  by_cases hb : (r : EReal) = b
  · subst b
    simp [hab, hab.ne.symm]
  simp [ha, Ne.symm ha, hb]

theorem intervalRecovery : IntervalRecovery := by
  intro s P Q a b left right hP hab σ
  rw [openRecovery P Q a b hP hab, endpointCounts P Q a b left right hP hab]
  simp only [Nat.cast_add]

private theorem queryPolynomialCode_exact {F : Type*} [Field F] (E : EffectiveField F)
    (order : StorageOrder 1) {s : ℕ} (Q : Fin s → CodedPolynomial E)
    (hQ : ∀ i, Valid E order (Q i)) (e : ExponentVector s) :
    Valid E order (queryPolynomialCode E order Q e) ∧
      polynomial E (queryPolynomialCode E order Q e) =
        ∏ i, (polynomial E (Q i)) ^ (e i : ℕ) := by
  induction s with
  | zero =>
    have h := monomial_exact (E := E) (order := order) 0 (oneCode E)
    exact ⟨h.1, by simp [queryPolynomialCode, h.2, scalar_one]⟩
  | succ s ih =>
    have ht := ih (fun i => Q i.succ) (fun i => hQ i.succ) (fun i => e i.succ)
    have hh := pow_exact (hQ 0) (e 0 : ℕ)
    have h := mul_correct hh.1 ht.1
    exact ⟨h.1, by rw [queryPolynomialCode, h.2, hh.2, ht.2, Fin.prod_univ_succ]⟩

private theorem endpointCountCode_exact (K : Subfield ℝ) (E : EffectiveField K)
    (O : EffectiveOrder E.toEffectiveRing) (order : StorageOrder 1) {s : ℕ}
    (P : CodedPolynomial E) (Q : Fin s → CodedPolynomial E)
    (t : Endpoint E) (included : Bool) (σ : SignVector s) :
    endpointCountCode E O order P Q t included σ =
      endpointCount (realPolynomial E P) (fun i => realPolynomial E (Q i))
        (realEndpoint E t) included σ := by
  cases included with
  | false => simp [endpointCountCode, endpointCount]
  | true =>
    cases t with
    | bot => rfl
    | top => rfl
    | finite c =>
      simp [endpointCountCode, endpointCount, realEndpoint,
        GEO02.EffectiveIndex.pointSignExact K E O order, sign_eq_zero_iff]
      rfl

theorem effectiveCount : EffectiveCount := by
  intro K E O order s P Q a b left right hP hQ hP0 hab σ
  have hrealP : realPolynomial E P ≠ 0 :=
    (Polynomial.map_ne_zero_iff K.subtype_injective).mpr hP0
  have hqueries (e : ExponentVector s) :
      Specs.JointGeometry.GEO02_C06_02.queryCode E O order
          (queryPolynomialCode E order Q e) P a b false false =
        tarskiQuery (queryPolynomial (fun i => realPolynomial E (Q i)) e)
          (realPolynomial E P) (realEndpoint E a) (realEndpoint E b) := by
    have h := queryPolynomialCode_exact E order Q hQ e
    have hreal : realPolynomial E (queryPolynomialCode E order Q e) =
        queryPolynomial (fun i => realPolynomial E (Q i)) e := by
      unfold realPolynomial queryPolynomial
      rw [h.2]
      exact (map_prod (Polynomial.mapRingHom K.subtype) _ _).trans
        (Finset.prod_congr rfl fun i _ => map_pow (Polynomial.mapRingHom K.subtype) _ _)
    rw [GEO02_C06_02.effectiveQuery K E O order _ P a b false false h.1 hP hP0 hab, hreal]
    simp [intervalQuery, intervalRoots, tarskiQuery, interiorRoots]
  unfold Specs.JointGeometry.GEO02_C06_03.countCode
  simp_rw [hqueries]
  rw [endpointCountCode_exact, endpointCountCode_exact]
  exact intervalRecovery _ _ _ _ left right hrealP hab σ

end JointGeometry.GEO02_C06_03
