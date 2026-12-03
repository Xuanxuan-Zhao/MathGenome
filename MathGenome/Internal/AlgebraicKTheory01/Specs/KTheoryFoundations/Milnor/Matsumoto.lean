import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.SymbolHomomorphism

/-! Matsumoto's comparison with the stable Steinberg kernel (E03). -/

universe u v

namespace KTheoryFoundations.Specs.Matsumoto

open _root_.Specs.KTheoryFoundations.Milnor (group symbol mapDegree)
open SteinbergPresentation (Steinberg K₂ k₂Map)
open SymbolHomomorphism (symbolMap)

/-- The designated symbol map is an additive equivalence, with both formulas on symbols. -/
def Comparison : Prop :=
  ∀ (F : Type u) [Field F], ∃ e : group F 2 ≃+ Additive (K₂ F),
    e.toAddMonoidHom = symbolMap F ∧
    ∀ a b : Fˣ,
      ((e (symbol F ![a, b])).toMul : Steinberg F) = RootLifts.symbolWord a b ∧
      ((e (symbol F ![a, b])).toMul : Steinberg F) =
        RootLifts.h (i := 0) (j := 1) (by decide) a *
        RootLifts.h (i := 0) (j := 1) (by decide) b *
        (RootLifts.h (i := 0) (j := 1) (by decide) (a * b))⁻¹

/-- The comparison equivalences commute with the induced maps for every field homomorphism. -/
def ComparisonNatural : Prop :=
  ∀ {F : Type u} {G : Type v} [Field F] [Field G] (f : F →+* G),
    ∃ (eF : group F 2 ≃+ Additive (K₂ F)) (eG : group G 2 ≃+ Additive (K₂ G)),
      eF.toAddMonoidHom = symbolMap F ∧ eG.toAddMonoidHom = symbolMap G ∧
      (k₂Map f).toAdditive.comp eF.toAddMonoidHom =
        eG.toAddMonoidHom.comp (mapDegree f 2).toAddMonoidHom

end KTheoryFoundations.Specs.Matsumoto
