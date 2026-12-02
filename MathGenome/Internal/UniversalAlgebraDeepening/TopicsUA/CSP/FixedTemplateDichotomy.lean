import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.FixedTemplateDichotomy
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.PolynomialTimeWnuCSP
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.NoTaylorHardness
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.PrimeCyclicTerms
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TemplateNormalization
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeComposition

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.PolynomialTimeWnuCSP
namespace TopicsUA.CSP.FixedTemplateDichotomy

open TimeModelSpec (SymbolEnumeration)

/-- The fixed-template dichotomy follows from the polynomial-time WNU theorem. -/
theorem dichotomy_conditional.{u, v}
    (wnuPolynomialTime : PolynomialTimeWnuCSPSpec.PolynomialTime.{u, v}) :
    FixedTemplateDichotomySpec.Dichotomy.{u, v} := by
  intro L D
  obtain ⟨f, hmin, hcore, _, r, hretract, _, hpoly, hreductions⟩ :=
    Template.exists_core_pin_normalization D
  let C := Specs.inducedTemplate D (Set.range f.val) (Set.range_nonempty f.val)
  refine ⟨f, hmin, hcore, ⟨r, hretract⟩, fun e => ⟨?_, ?_⟩⟩
  · intro hTaylor
    obtain ⟨p, hpBound, hp⟩ := Nat.exists_infinite_primes (max 3 (Nat.card C.Carrier + 1))
    have hpArity : 3 ≤ p := (le_max_left _ _).trans hpBound
    have hpCard : Nat.card C.Carrier < p :=
      Nat.lt_of_succ_le ((le_max_right _ _).trans hpBound)
    obtain ⟨c, hcPoly, hc⟩ := C.exists_cyclicPolymorphism_of_prime_arity hp hpCard hTaylor
    -- The pinned WNU also preserves the original relations on the induced core.
    have hcCore : Specs.isPolymorphism C c := ((hpoly c).mp hcPoly).1
    have hCoreP := wnuPolynomialTime C c hpArity hc.isWNU hcCore.2 e
    let ePin : SymbolEnumeration (PinStructureSpec.pinSignature C) := Fintype.equivFin _
    obtain ⟨_, pinsToCore, originalToPins, _⟩ := hreductions e ePin
    exact ManyOneReduction.inP originalToPins (ManyOneReduction.inP pinsToCore hCoreP)
  · intro hNoTaylor
    exact Template.npComplete_of_noTaylor D e (Set.range f.val) (Set.range_nonempty f.val)
      hcore ⟨r, hretract⟩ hNoTaylor

end TopicsUA.CSP.FixedTemplateDichotomy

universe v8_closure_330aa95b0a763bb7_u0 v8_closure_330aa95b0a763bb7_u1
theorem _root_.«TopicsUA».«CSP».«FixedTemplateDichotomy».«dichotomy» : _root_.«TopicsUA».«CSP».«FixedTemplateDichotomySpec».«Dichotomy».{v8_closure_330aa95b0a763bb7_u0, v8_closure_330aa95b0a763bb7_u1} :=
  @_root_.«TopicsUA».«CSP».«FixedTemplateDichotomy».«dichotomy_conditional».{v8_closure_330aa95b0a763bb7_u0, v8_closure_330aa95b0a763bb7_u1} (@_root_.«TopicsUA».«CSP».«PolynomialTimeWnuCSP».«polynomialTime».{v8_closure_330aa95b0a763bb7_u0, v8_closure_330aa95b0a763bb7_u1})
