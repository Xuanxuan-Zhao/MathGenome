import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.FiniteModuleCategory
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ExactRelationGroupProperties
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ModuleGZero

/-! The Grothendieck group of finite right modules and the map from projective K-theory. -/

open CategoryTheory CategoryTheory.Limits

universe u v

namespace KTheoryFoundations

noncomputable section

namespace FiniteProjective

/-- The inclusion of finite projective right modules into the category of finite right modules. -/
abbrev toFiniteModule (R : Type u) [Ring R] :
    FiniteProjective.{u, v} R ⥤ FiniteModuleCategory.{u, v} R :=
  Specs.A07.fromProjectivesValue R

/-- The inclusion preserves the conflations of the inherited projective exact structure. -/
theorem toFiniteModule_isExact (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    [HasFiniteBiproducts (FiniteProjective.{u, v} R)]
    (A : ExactStructure (FiniteProjective.{u, v} R))
    (hAmbient : ∀ S : ShortComplex (FiniteProjective.{u, v} R),
      A.IsConflation S → (S.map (inclusion R)).ShortExact) :
    A.IsExactFunctor (FiniteModuleCategory.exactStructure R) (toFiniteModule R) := by
  refine ⟨inferInstance, fun {S} hS => (FiniteModuleCategory.isConflation_iff R _).mpr ?_⟩
  exact hAmbient S hS

end FiniteProjective

/-- The Grothendieck group of finitely generated right modules over a right Noetherian ring. -/
abbrev GZero (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ] : Type u :=
  ExactKZero.{u} (FiniteModuleCategory.exactStructure.{u, v} R)

namespace GZero

/-- The class of a finite right module. -/
def of {R : Type u} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (M : FiniteModuleCategory.{u, v} R) : GZero.{u, v} R :=
  ExactKZero.ofObj (FiniteModuleCategory.exactStructure R) M

variable (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ]

private theorem inducedMap_isComparison
    [HasFiniteBiproducts (FiniteProjective.{u, max u v} R)]
    (A : ExactStructure (FiniteProjective.{u, max u v} R))
    (hF : A.IsExactFunctor (FiniteModuleCategory.exactStructure R) (FiniteProjective.toFiniteModule R))
    (e : ExactKZero.{u} A ≃+ KZero R)
    (he : ∀ P, e (ExactKZero.ofObj A P) = KZero.of P) :
    Specs.A07.IsComparison.{u, v} R
      ((ExactKZero.map A (FiniteModuleCategory.exactStructure R)
        (FiniteProjective.toFiniteModule R) hF).comp e.symm.toAddMonoidHom) := by
  intro P
  change ExactKZero.map A _ _ hF (e.symm (KZero.of P)) = _
  rw [← he P, AddEquiv.symm_apply_apply, ExactKZero.map_ofObj]
  rfl

private theorem exists_comparison : ∃ f, Specs.A07.IsComparison.{u, v} R f := by
  obtain ⟨h, A, hA, e, he⟩ := FiniteProjective.exists_exactStructure_addEquiv.{v, u} R
  let hF := FiniteProjective.toFiniteModule_isExact R A (fun S => (hA S).2.mp)
  exact ⟨(ExactKZero.map A (FiniteModuleCategory.exactStructure R)
      (FiniteProjective.toFiniteModule R) hF).comp e.symm.toAddMonoidHom,
    inducedMap_isComparison R A hF e he⟩

/-- The homomorphism from K₀(R) induced by the inclusion of finite projective modules. -/
def comparison : KZero R →+ GZero.{u, max u v} R :=
  (exists_comparison.{u, v} R).choose

/-- The comparison sends a projective class to its class among finite modules. -/
@[simp]
theorem comparison_of (P : FiniteProjective.{u, max u v} R) :
    comparison.{u, v} R (KZero.of P) = of ((FiniteProjective.toFiniteModule R).obj P) :=
  (exists_comparison.{u, v} R).choose_spec P

/-- With any class-preserving split comparison, the map is the one induced by the exact
inclusion of finite projectives. -/
theorem comparison_eq_inducedMap
    [HasFiniteBiproducts (FiniteProjective.{u, max u v} R)]
    (A : ExactStructure (FiniteProjective.{u, max u v} R))
    (hF : A.IsExactFunctor (FiniteModuleCategory.exactStructure R) (FiniteProjective.toFiniteModule R))
    (e : ExactKZero.{u} A ≃+ KZero R)
    (he : ∀ P, e (ExactKZero.ofObj A P) = KZero.of P) :
    comparison.{u, v} R =
      (ExactKZero.map A (FiniteModuleCategory.exactStructure R)
        (FiniteProjective.toFiniteModule R) hF).comp e.symm.toAddMonoidHom :=
  Specs.A07.comparison_ext R (comparison_of R) (inducedMap_isComparison R A hF e he)

end GZero
end
end KTheoryFoundations
