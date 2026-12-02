import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightedArityExistence
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightedPresentableArityTheorem
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityNerve

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedArityExistence
/-! Assembly of the existence and nerve statements for weighted presentable arities. -/

namespace TopicsUA.WeightedPresentableArityTheorem

open CategoryTheory
open scoped MonoidalClosed
open WeightedArityNerveSpec WeightedPresentableArityTheoremSpec

universe w v i u

/-- The full arity theorem follows from arity existence and the nerve theorem
for a given small generating choice. -/
theorem weightedPresentableArityTheorem_conditional :
    WeightedArityExistenceSpec.ArityExistence.{w, v, i, u} →
      WeightedPresentableArityTheorem.{w, v, i, u} := by
  intro arityExistence V _ _ _ K _ Φ hsmall hsat hax hB1
  obtain ⟨hK, A, eA, incl, hff, hco, hpres, hp, hgen⟩ :=
    arityExistence Φ hsmall hsat hax hB1
  refine ⟨hK, ⟨A, eA, incl, ⟨hff, hco, hpres, hp, ?_⟩⟩, ?_⟩
  · intro x
    obtain ⟨J, eJ, W, H, hW, c, hc⟩ := hgen x
    exact ⟨J, eJ, W, H, hW, c, hc⟩
  · intro A' _ incl' hA'
    let ops : WeightClassSpec.Operations V A'ᵒᵖ := NaturalHom.pointwiseOperations
    exact ⟨ops, WeightedArityNerve.weightedNerve Φ ops incl' hsmall hsat hax hK hA'⟩

end TopicsUA.WeightedPresentableArityTheorem

universe v8_closure_ff7ca9837e6d196a_u0 v8_closure_ff7ca9837e6d196a_u1 v8_closure_ff7ca9837e6d196a_u2 v8_closure_ff7ca9837e6d196a_u3
theorem _root_.«TopicsUA».«WeightedPresentableArityTheorem».«weightedPresentableArityTheorem» : _root_.«TopicsUA».«WeightedPresentableArityTheoremSpec».«WeightedPresentableArityTheorem».{v8_closure_ff7ca9837e6d196a_u0, v8_closure_ff7ca9837e6d196a_u1, v8_closure_ff7ca9837e6d196a_u2, v8_closure_ff7ca9837e6d196a_u3} :=
  @_root_.«TopicsUA».«WeightedPresentableArityTheorem».«weightedPresentableArityTheorem_conditional».{v8_closure_ff7ca9837e6d196a_u0, v8_closure_ff7ca9837e6d196a_u1, v8_closure_ff7ca9837e6d196a_u2, v8_closure_ff7ca9837e6d196a_u3} (@_root_.«TopicsUA».«WeightedArityExistence».«arityExistence».{v8_closure_ff7ca9837e6d196a_u0, v8_closure_ff7ca9837e6d196a_u1, v8_closure_ff7ca9837e6d196a_u2, v8_closure_ff7ca9837e6d196a_u3})
