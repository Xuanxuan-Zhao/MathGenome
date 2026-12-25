import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_02_Residue
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_02
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO02_C06_02

open Polynomial
open Specs.JointGeometry.GEO02_IndexDefs
open Specs.JointGeometry.GEO02_C06_02 hiding queryCode
open Specs.GEO02.EffectiveIndex
open Specs.GEO02.Arithmetic (mulCode)
open Specs.GEO02.UnitDivision (mulEntries)
open scoped Classical

open private add_value mul_value from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01
open private nil_spec from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_03
open private polynomial_nil polynomial_cons monomial_exact scalar_one add_correct mul_correct
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C06_01_Effective

def queryCode : QueryCodeType := @Specs.JointGeometry.GEO02_C06_02.queryCode

theorem sturmTarski : SturmTarski := by
  intro P Q a b hP _
  unfold tarskiQuery cauchyIndex
  refine Finset.sum_congr rfl fun r hr => ?_
  have hroot : P.eval r = 0 :=
    (mem_roots hP).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hr).1)
  rw [GEO02_C06_02_Residue.localIndex_mul_derivative P Q r hP, ite_eq_left hroot]

theorem variationFormula : VariationFormula := by
  intro P Q a b hP hab
  exact (sturmTarski P Q a b hP hab).trans
    (GEO02_C06_01.cauchyIndexFormula _ _ a b hP hab)

private theorem endpointContribution_eq_sum (P Q : ℝ[X]) (t : EReal)
    (included : Bool) (hP : P ≠ 0) :
    endpointContribution Q P t included =
      ∑ r ∈ P.roots.toFinset,
        if included = true ∧ (r : EReal) = t then (SignType.sign (Q.eval r) : ℤ) else 0 := by
  cases included with
  | false => simp [endpointContribution]
  | true =>
    refine EReal.rec ?_ (fun x => ?_) ?_ t
    · simp [endpointContribution]
    · simp [endpointContribution, Finset.sum_ite_eq', mem_roots hP]
    · simp [endpointContribution]

theorem endpointFormula : EndpointFormula := by
  intro P Q a b left right hP hab
  rw [endpointContribution_eq_sum P Q a left hP, endpointContribution_eq_sum P Q b right hP]
  unfold intervalQuery intervalRoots tarskiQuery interiorRoots
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases ha : a = (r : EReal)
  · subst a
    simp [hab, hab.ne]
  by_cases hb : (r : EReal) = b
  · subst b
    simp [hab, hab.ne.symm]
  simp [ha, Ne.symm ha, hb]

theorem openRootCount : OpenRootCount := by
  intro P a b _ _
  simp [tarskiQuery]

theorem intervalRootCount : IntervalRootCount := by
  intro P a b left right _ _
  simp [intervalQuery]

private theorem scalar_natCode {F : Type*} [Field F] (E : EffectiveField F) (n : ℕ) :
    scalar E (natCode E n) = (n : F) := by
  induction n with
  | zero => simp [natCode, scalar, zeroCode, ScalarCoding.value, E.zero_correct]
  | succ n ih =>
    rw [natCode, Nat.cast_succ, ← ih, ← scalar_one (E := E)]
    exact add_value _ _

theorem derivativeExact : DerivativeExact := by
  intro F _ E order P
  induction P with
  | nil =>
    exact ⟨(nil_spec (E := E.toEffectiveRing) (order := order)).1, by
      simp [derivativeCode, polynomial_nil]⟩
  | cons e p ih =>
    let n := e.1 0
    let c := mulCode E.toEffectiveRing (natCode E n) e.2
    have hm := monomial_exact (E := E) (order := order) (n - 1) c
    have ha := add_correct hm.1 ih.1
    have hc : scalar E c = (n : F) * scalar E e.2 := by
      rw [← scalar_natCode E n]
      exact mul_value _ _
    refine ⟨ha.1, ?_⟩
    change polynomial E (Specs.GEO02.UnitDivision.addEntries E.toEffectiveRing order
      (monomialCode E (n - 1) c) (derivativeCode E order p)) = _
    rw [ha.2, hm.2, hc, ih.2, polynomial_cons, derivative_add, derivative_monomial]
    rw [mul_comm (n : F)]

private theorem endpointContributionCode_exact {K : Subfield ℝ} (E : EffectiveField K)
    (O : EffectiveOrder E.toEffectiveRing) (order : StorageOrder 1) (Q P : CodedPolynomial E)
    (t : Endpoint E) (included : Bool) :
    endpointContributionCode E O order Q P t included =
      endpointContribution (realPolynomial E Q) (realPolynomial E P) (realEndpoint E t) included := by
  cases included with
  | false => simp [endpointContributionCode, endpointContribution]
  | true =>
    cases t with
    | bot => rfl
    | top => rfl
    | finite c =>
      simp [endpointContributionCode, endpointContribution, realEndpoint,
        GEO02.EffectiveIndex.pointSignExact K E O order, sign_eq_zero_iff]

theorem effectiveQuery : EffectiveQuery := by
  intro K E O order Q P a b left right hQ hP hP0 hab
  let A := mulEntries E.toEffectiveRing order Q (derivativeCode E order P)
  have hd := derivativeExact E order P
  have hA := mul_correct hQ hd.1
  have hrealA : realPolynomial E A = realPolynomial E Q * (realPolynomial E P).derivative := by
    unfold realPolynomial
    rw [hA.2, hd.2, Polynomial.map_mul, derivative_map]
  have hrealP : realPolynomial E P ≠ 0 :=
    (Polynomial.map_ne_zero_iff K.subtype_injective).mpr hP0
  change variation E O order true a (chain E order A P) -
      variation E O order false b (chain E order A P) +
      endpointContributionCode E O order Q P a left +
      endpointContributionCode E O order Q P b right = _
  rw [← GEO02_C06_01.effectiveIndexFormula K E O order A P a b hA.1 hP hP0 hab, hrealA,
    ← sturmTarski _ _ _ _ hrealP hab,
    endpointContributionCode_exact, endpointContributionCode_exact,
    endpointFormula _ _ _ _ _ _ hrealP hab]

theorem effectiveRootCount : EffectiveRootCount := by
  intro K E O order P a b left right hP hP0 hab
  have hQ := monomial_exact (E := E) (order := order) 0 (oneCode E)
  have hrealQ : realPolynomial E (monomialCode E 0 (oneCode E)) = 1 := by
    simp [realPolynomial, hQ.2, scalar_one]
  have hrealP : realPolynomial E P ≠ 0 :=
    (Polynomial.map_ne_zero_iff K.subtype_injective).mpr hP0
  rw [effectiveQuery K E O order _ P a b left right hQ.1 hP hP0 hab, hrealQ]
  exact intervalRootCount _ _ _ _ _ hrealP hab

end JointGeometry.GEO02_C06_02
