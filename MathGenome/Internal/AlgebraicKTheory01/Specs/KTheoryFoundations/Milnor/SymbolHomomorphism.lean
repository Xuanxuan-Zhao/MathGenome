import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.Presentation
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.RootLifts

/-! The homomorphism in Matsumoto's comparison, characterized by its action on symbols. -/

noncomputable section

universe u v

namespace KTheoryFoundations.Specs.SymbolHomomorphism

open _root_.Specs.KTheoryFoundations.Milnor (group symbol mapDegree)
open SteinbergPresentation (K₂ k₂Map)

def IsSymbolMap (F : Type u) [Field F] (g : group F 2 →+ Additive (K₂ F)) : Prop :=
  ∀ a : Fin 2 → Fˣ, g (symbol F a) = Additive.ofMul (RootLifts.symbol (a 0) (a 1))

abbrev SymbolMapType := ∀ (F : Type u) [Field F], group F 2 →+ Additive (K₂ F)

/-- The homomorphism determined by the prescribed values on degree-two symbols. -/
def symbolMap (F : Type u) [Field F] : group F 2 →+ Additive (K₂ F) :=
  Classical.epsilon (IsSymbolMap F)

def ExistsUniqueSymbolMap : Prop :=
  ∀ (F : Type u) [Field F], ∃! g, IsSymbolMap F g

def SymbolMapSymbol : Prop :=
  ∀ (F : Type u) [Field F] (a : Fin 2 → Fˣ),
    symbolMap F (symbol F a) = Additive.ofMul (RootLifts.symbol (a 0) (a 1))

def MapRootSymbol : Prop :=
  ∀ {F : Type u} {G : Type v} [Field F] [Field G] (f : F →+* G) (a b : Fˣ),
    k₂Map f (RootLifts.symbol a b) =
      RootLifts.symbol (Units.map f.toMonoidHom a) (Units.map f.toMonoidHom b)

def SymbolMapNatural : Prop :=
  ∀ {F : Type u} {G : Type v} [Field F] [Field G] (f : F →+* G),
    (k₂Map f).toAdditive.comp (symbolMap F) =
      (symbolMap G).comp (mapDegree f 2).toAddMonoidHom

end KTheoryFoundations.Specs.SymbolHomomorphism
