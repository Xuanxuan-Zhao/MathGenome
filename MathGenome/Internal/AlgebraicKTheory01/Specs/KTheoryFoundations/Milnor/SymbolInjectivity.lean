import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.SymbolHomomorphism

/-! The kernel comparison in Matsumoto's theorem admits an additive retraction. -/

universe u

namespace KTheoryFoundations.Specs.SymbolInjectivity

open _root_.Specs.KTheoryFoundations.Milnor (group)
open SteinbergPresentation (K₂)
open SymbolHomomorphism (symbolMap)

/-- The comparison has an additive left inverse over every field. -/
def SymbolMapHasRetraction : Prop :=
  ∀ (F : Type u) [Field F],
    ∃ r : Additive (K₂ F) →+ group F 2, r.comp (symbolMap F) = AddMonoidHom.id _

/-- The degree-two comparison from Milnor symbols to the stable Steinberg kernel is injective. -/
def SymbolMapInjective : Prop :=
  ∀ (F : Type u) [Field F], Function.Injective (symbolMap F)

end KTheoryFoundations.Specs.SymbolInjectivity
