import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.SymbolHomomorphism

/-! Generation of the stable Steinberg kernel over a field by its Steinberg symbols. -/

universe u

namespace KTheoryFoundations.Specs.SymbolSurjectivity

open SteinbergPresentation (Steinberg K₂)
open RootLifts (symbol)

def KernelGeneratedBySymbols : Prop :=
  ∀ (F : Type u) [Field F],
    Subgroup.closure {z : Steinberg F | ∃ a b : Fˣ, z = (symbol a b : Steinberg F)} = K₂ F

def SymbolMapSurjective : Prop :=
  ∀ (F : Type u) [Field F], Function.Surjective (SymbolHomomorphism.symbolMap F)

end KTheoryFoundations.Specs.SymbolSurjectivity
