import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.SymbolInjectivity
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.SymbolSurjectivity
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.Matsumoto

/-! The natural additive equivalence in Matsumoto's theorem. -/

universe u v

namespace KTheoryFoundations.Milnor

/-- The degree-two symbol map as an equivalence with the stable Steinberg kernel. -/
noncomputable def matsumotoEquiv (F : Type u) [Field F] : MilnorK F 2 ≃+ Additive (K₂ F) :=
  AddEquiv.ofBijective (symbolMap F) ⟨symbolMap_injective F, symbolMap_surjective F⟩

@[simp]
theorem matsumotoEquiv_toAddMonoidHom (F : Type u) [Field F] :
    (matsumotoEquiv F).toAddMonoidHom = symbolMap F :=
  rfl

/-- The equivalence carries a Milnor symbol to the designated Steinberg symbol. -/
theorem matsumoto_comparison : Specs.Matsumoto.Comparison.{u} := by
  intro F _
  refine ⟨matsumotoEquiv F, matsumotoEquiv_toAddMonoidHom F, ?_⟩
  intro a b
  have h :
      matsumotoEquiv F (MilnorAlgebra.symbol F ![a, b]) =
        Additive.ofMul (RootLifts.symbol a b) :=
    symbolMap_symbol F ![a, b]
  rw [h]
  exact ⟨RootLifts.symbol_coe a b, RootLifts.symbol_defect a b⟩

/-- The equivalences commute with the maps induced by unital field homomorphisms. -/
theorem matsumoto_comparison_natural : Specs.Matsumoto.ComparisonNatural.{u, v} := by
  intro F G _ _ f
  exact ⟨matsumotoEquiv F, matsumotoEquiv G, matsumotoEquiv_toAddMonoidHom F,
    matsumotoEquiv_toAddMonoidHom G, symbolMap_natural f⟩

end KTheoryFoundations.Milnor
