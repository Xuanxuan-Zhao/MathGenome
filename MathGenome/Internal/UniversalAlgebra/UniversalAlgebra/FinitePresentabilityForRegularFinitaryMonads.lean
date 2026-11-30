import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FinitePresentabilityForRegularFinitaryMonads
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.CoequalizersOfFreeFinitelyPresentableAlgebras
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FinitelyGeneratedMonadAlgebras
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.FinitelyPresentableMonadQuotientDescent

namespace UniversalAlgebra

open CategoryTheory CategoryTheory.Limits

universe w v u

/-- The three equivalent descriptions of finitely presentable algebras for
a regular finitary monad on a locally finitely presentable category. -/
theorem finitePresentabilityForRegularFinitaryMonads :
    Specs.UniversalAlgebra.finitePresentabilityForRegularFinitaryMonads.{w, v, u} := by
  intro C _ _ _ T _ hT B
  have quotientOfFinitelyPresentable (hB : IsFinitelyPresentable.{w} B) :
      IsQuotientOfFreeByFinitelyGeneratedCongruence.{w} B := by
    obtain ⟨P, hP, q, _, R, r, s, kernel, R₀, m, hm, hgen, h, ⟨restricted⟩⟩ :=
      exists_finitelyGenerated_kernelPair_subalgebra.{w, v, u} T hT B
    -- A coequalizer map coequalizes its own kernel pair universally.
    have full := kernel.toCoequalizer (Cofork.IsColimit.regularEpi restricted)
    exact ⟨P, hP, q, R, r, s, kernel, ⟨full⟩, R₀, m, hm, hgen, h, ⟨restricted⟩⟩
  have coequalizerOfQuotient (hB : IsQuotientOfFreeByFinitelyGeneratedCongruence.{w} B) :
      IsCoequalizerOfFreeFinitelyPresentableAlgebras.{w} B := by
    obtain ⟨P, hP, q, R, r, s, _, _, R₀, m, _, hgen, h, ⟨restricted⟩⟩ := hB
    obtain ⟨Q, hQ, e, he⟩ :=
      (isFinitelyGenerated_iff_exists_regularEpi_from_freeObj.{w, v, u} T hT R₀).mp hgen
    let : IsRegularEpi e.f := he
    let : Epi e := Monad.algebra_epi_of_epi T e
    have condition : (e ≫ m ≫ r) ≫ q = (e ≫ m ≫ s) ≫ q := by
      simpa only [Category.assoc] using congrArg (fun f => e ≫ f) h
    exact ⟨P, Q, hP, hQ, e ≫ m ≫ r, e ≫ m ≫ s, q, condition,
      ⟨isCoequalizerEpiComp restricted e⟩⟩
  have finitelyPresentableOfCoequalizer (hB : IsCoequalizerOfFreeFinitelyPresentableAlgebras.{w} B) :
      IsFinitelyPresentable.{w} B := by
    obtain ⟨P, Q, hP, hQ, r, s, q, h, ⟨coeq⟩⟩ := hB
    exact isFinitelyPresentable_of_isCoequalizer_freeObj.{w, v, u} T hT (Cofork.ofπ q h) coeq
  exact ⟨⟨quotientOfFinitelyPresentable, finitelyPresentableOfCoequalizer ∘ coequalizerOfQuotient⟩,
    ⟨coequalizerOfQuotient, quotientOfFinitelyPresentable ∘ finitelyPresentableOfCoequalizer⟩⟩

end UniversalAlgebra
