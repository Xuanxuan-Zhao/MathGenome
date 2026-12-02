import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.PrimeTypes
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.TraceTransport
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.TraceQuotient
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.MinimalClassification
import Mathlib.Algebra.Group.Subgroup.Map
import Batteries.Tactic.OpenPrivate

/-! The polynomial type of a prime congruence interval. -/

universe s t r u v w

namespace TopicsUA.Tame

open UniversalAlgebra

open private transport_trans transport_cancel from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Tame.MinimalTwoElementClones

section Transport

variable {S : Signature.{s}} {T : Signature.{t}} {R : Signature.{r}}
  {A : Type u} {B : Type v} {D : Type w}
  {M : Algebra S A} {L : Algebra T B} {K : Algebra R D}

private theorem polynomiallyEquivalent_symm {e : A ≃ B} (h : PolynomiallyEquivalent M L e) :
    PolynomiallyEquivalent L M e.symm := by
  apply (polynomiallyEquivalent_iff_polynomial _ _ _).mpr
  intro n f
  have hc : transportOperation e (transportOperation e.symm f) = f := by
    simpa only [Equiv.symm_symm] using transport_cancel e.symm f
  rw [(polynomiallyEquivalent_iff_polynomial _ _ _).mp h n, hc]

private theorem polynomiallyEquivalent_trans {e : A ≃ B} {d : B ≃ D}
    (h : PolynomiallyEquivalent M L e) (j : PolynomiallyEquivalent L K d) :
    PolynomiallyEquivalent M K (e.trans d) := by
  apply (polynomiallyEquivalent_iff_polynomial _ _ _).mpr
  intro n f
  rw [transport_trans, ← (polynomiallyEquivalent_iff_polynomial _ _ _).mp j n,
    ← (polynomiallyEquivalent_iff_polynomial _ _ _).mp h n]

private theorem equivalent_to_model {e : A ≃ B} (h : PolynomiallyEquivalent M L e) :
    (∃ d : A ≃ D, PolynomiallyEquivalent M K d) ↔
      (∃ d : B ≃ D, PolynomiallyEquivalent L K d) :=
  ⟨fun ⟨d, hd⟩ => ⟨e.symm.trans d, polynomiallyEquivalent_trans
    (polynomiallyEquivalent_symm h) hd⟩,
   fun ⟨d, hd⟩ => ⟨e.trans d, polynomiallyEquivalent_trans h hd⟩⟩

private theorem permutationOperation_transport (e : A ≃ B) (G : Subgroup (Equiv.Perm A))
    {n : Nat} (f : (Fin n → A) → A) :
    IsPermutationOperation G f ↔
      IsPermutationOperation (G.map e.permCongrHom.toMonoidHom) (transportOperation e f) := by
  constructor
  · rintro (⟨a, ha⟩ | ⟨i, g, hg, hfg⟩)
    · exact Or.inl ⟨e a, fun y => congrArg e (ha (fun j => e.symm (y j)))⟩
    · exact Or.inr ⟨i, e.permCongr g, ⟨g, hg, rfl⟩,
        fun y => congrArg e (hfg (fun j => e.symm (y j)))⟩
  · rintro (⟨b, hb⟩ | ⟨i, g, ⟨p, hp, rfl⟩, hfg⟩)
    · refine Or.inl ⟨e.symm b, fun x => e.injective ?_⟩
      simpa only [transportOperation, LocalPolynomialsSpec.transportOperationValue,
        Equiv.symm_apply_apply, Equiv.apply_symm_apply] using hb (fun j => e (x j))
    · refine Or.inr ⟨i, p, hp, fun x => e.injective ?_⟩
      simpa only [transportOperation, LocalPolynomialsSpec.transportOperationValue,
        MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
        Equiv.symm_apply_apply] using hfg (fun j => e (x j))

private theorem type1_of_equivalent {e : A ≃ B} (h : PolynomiallyEquivalent M L e)
    (hM : HasPolynomialType1 M) : HasPolynomialType1 L := by
  obtain ⟨hfin, hnt, G, hG⟩ := (hasPolynomialType1_iff M).mp hM
  apply (hasPolynomialType1_iff L).mpr
  refine ⟨Finite.of_injective e.symm e.symm.injective, (Equiv.nontrivial_congr e).mp hnt,
    G.map e.permCongrHom.toMonoidHom, fun n f => ?_⟩
  have hc : transportOperation e (transportOperation e.symm f) = f := by
    simpa only [Equiv.symm_symm] using transport_cancel e.symm f
  rw [(polynomiallyEquivalent_iff_polynomial _ _ _).mp (polynomiallyEquivalent_symm h) n,
    hG, permutationOperation_transport e, hc]

end Transport

private theorem type2_of_equivalent
    {S : Signature.{s}} {T : Signature.{t}} {A B : Type u}
    {M : Algebra S A} {L : Algebra T B} {e : A ≃ B}
    (h : PolynomiallyEquivalent M L e) (hM : HasPolynomialType2 M) :
    HasPolynomialType2 L := by
  obtain ⟨hfin, hnt, F, hF, hFfin, V, hV, hmod, d, hd⟩ := hM
  exact ⟨Finite.of_injective e.symm e.symm.injective, (Equiv.nontrivial_congr e).mp hnt,
    F, hF, hFfin, V, hV, hmod, e.symm.trans d,
    polynomiallyEquivalent_trans (polynomiallyEquivalent_symm h) hd⟩

private theorem polynomialType_iff_of_equivalent
    {S : Signature.{s}} {T : Signature.{t}} {A B : Type u}
    {M : Algebra S A} {L : Algebra T B} {e : A ≃ B}
    (h : PolynomiallyEquivalent M L e) (i : Fin 5) :
    ![HasPolynomialType1 M, HasPolynomialType2 M, HasPolynomialType3 M,
      HasPolynomialType4 M, HasPolynomialType5 M] i ↔
    ![HasPolynomialType1 L, HasPolynomialType2 L, HasPolynomialType3 L,
      HasPolynomialType4 L, HasPolynomialType5 L] i := by
  fin_cases i
  · exact ⟨type1_of_equivalent h, type1_of_equivalent (polynomiallyEquivalent_symm h)⟩
  · exact ⟨type2_of_equivalent h, type2_of_equivalent (polynomiallyEquivalent_symm h)⟩
  · exact equivalent_to_model h
  · exact equivalent_to_model h
  · exact equivalent_to_model h

section Trace

variable {S : Signature.{s}} {A : Type u} {M : Algebra S A}
  {α β : Congruence M} {U V N P : Set A}

private theorem quotient_transport_polynomial
    {e : N ≃ P} {E : TraceQuotient α N ≃ TraceQuotient α P}
    (he : PolynomiallyEquivalent (inducedAlgebra M N) (inducedAlgebra M P) e)
    (hE : ∀ x : N, E ((traceCongruence α N).quotientMap x) =
      (traceCongruence α P).quotientMap (e x))
    {n : Nat} {f : (Fin n → TraceQuotient α N) → TraceQuotient α N}
    (hf : IsPolynomial (traceQuotientAlgebra α N) f) :
    IsPolynomial (traceQuotientAlgebra α P) (transportOperation E f) := by
  obtain ⟨g, hg, hcomm⟩ := (trace_quotient_polynomial_iff α N f).mp hf
  have hlocal : IsLocalPolynomial M P (transportOperation e g) :=
    (induced_polynomial_iff M P _).mp
      ((polynomiallyEquivalent_iff_polynomial _ _ _).mp he n g
        |>.mp ((induced_polynomial_iff M N g).mpr hg))
  refine (trace_quotient_polynomial_iff α P _).mpr
    ⟨transportOperation e g, hlocal, fun y => ?_⟩
  change (traceCongruence α P).quotientMap (e (g (fun i => e.symm (y i)))) =
    E (f (fun i => E.symm ((traceCongruence α P).quotientMap (y i))))
  have hin (x : P) : E.symm ((traceCongruence α P).quotientMap x) =
      (traceCongruence α N).quotientMap (e.symm x) := by
    apply E.injective
    rw [Equiv.apply_symm_apply, hE, Equiv.apply_symm_apply]
  simp only [hin, ← hcomm, hE]

/-- Any two trace quotients of the same prime interval have equivalent polynomial clones. -/
theorem IsTrace.exists_quotient_polynomial_equivalence [Finite A] [Nonempty A]
    (h : IsPrimeInterval α β) (hU : IsMinimalSet α β U) (hV : IsMinimalSet α β V)
    (hN : IsTrace α β U N) (hP : IsTrace α β V P) :
    ∃ E : TraceQuotient α N ≃ TraceQuotient α P,
      PolynomiallyEquivalent (traceQuotientAlgebra α N) (traceQuotientAlgebra α P) E := by
  obtain ⟨e, _, _, _, he, hα⟩ := hN.exists_polynomial_transport h hU hV hP
  let E : TraceQuotient α N ≃ TraceQuotient α P :=
    Quotient.congr e (fun x y => (hα α x y).symm)
  have hE (x : N) : E ((traceCongruence α N).quotientMap x) =
      (traceCongruence α P).quotientMap (e x) := rfl
  have hE' (y : P) : E.symm ((traceCongruence α P).quotientMap y) =
      (traceCongruence α N).quotientMap (e.symm y) := by
    apply E.injective
    rw [Equiv.apply_symm_apply, hE, Equiv.apply_symm_apply]
  refine ⟨E, (polynomiallyEquivalent_iff_polynomial _ _ _).mpr fun n f => ⟨?_, ?_⟩⟩
  · exact quotient_transport_polynomial he hE
  · intro hf
    simpa only [transport_cancel] using
      quotient_transport_polynomial (polynomiallyEquivalent_symm he) hE' hf

/-- An index is realized by a trace quotient of the interval, with types 1 through 5
represented by indices 0 through 4. -/
def HasPrimeType (α β : Congruence M) (i : Fin 5) : Prop :=
  PrimeTypesSpec.hasPrimeTypeValue α β i

end Trace

section PrimeIntervalType

variable {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A]
  {M : Algebra S A} {α β : Congruence M} {U N : Set A}

/-- The common fivefold type of the trace quotients of a prime interval. -/
noncomputable def primeIntervalType (h : IsPrimeInterval α β) : Fin 5 :=
  PrimeTypesSpec.primeIntervalTypeValue h

theorem hasPrimeType_iff_trace {i : Fin 5}
    (h : IsPrimeInterval α β) (hU : IsMinimalSet α β U) (hN : IsTrace α β U N) :
    HasPrimeType α β i ↔ PrimeTypesSpec.traceQuotientHasType α N i := by
  constructor
  · rintro ⟨V, P, hV, hP, hi⟩
    obtain ⟨_, hE⟩ := IsTrace.exists_quotient_polynomial_equivalence h hV hU hP hN
    exact (polynomialType_iff_of_equivalent hE i).mp hi
  · exact fun hi => ⟨U, N, hU, hN, hi⟩

theorem existsUnique_primeType (h : IsPrimeInterval α β) :
    ∃! i, HasPrimeType α β i := by
  obtain ⟨U, hU⟩ := exists_minimalSet h
  obtain ⟨N, hN⟩ := hU.exists_trace
  have hfinite : Finite (TraceQuotient α N) :=
    Finite.of_surjective (traceCongruence α N).quotientMap
      (traceCongruence α N).quotientMap_surjective
  have hQ : IsMinimalPolynomialAlgebra (traceQuotientAlgebra α N) :=
    ⟨hfinite, hN.trace_quotient_nontrivial, hN.trace_quotient_unary_polynomial_bijective h hU⟩
  obtain ⟨i, hi, hu⟩ := classify_finite_minimal_algebra _ hQ
  exact ⟨i, (hasPrimeType_iff_trace h hU hN).mpr hi,
    fun j hj => hu j ((hasPrimeType_iff_trace h hU hN).mp hj)⟩

theorem primeIntervalType_eq_iff
    (h : IsPrimeInterval α β) (i : Fin 5) :
    primeIntervalType h = i ↔ HasPrimeType α β i := by
  obtain ⟨j, hj, hu⟩ := existsUnique_primeType h
  have hc : HasPrimeType α β (primeIntervalType h) :=
    Classical.epsilon_spec (show ∃ i, HasPrimeType α β i from ⟨j, hj⟩)
  exact ⟨fun he => he ▸ hc, fun hi => (hu _ hc).trans (hu _ hi).symm⟩

end PrimeIntervalType

end TopicsUA.Tame
