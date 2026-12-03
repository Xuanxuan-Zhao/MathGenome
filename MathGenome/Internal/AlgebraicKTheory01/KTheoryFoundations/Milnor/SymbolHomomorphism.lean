import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.Presentation
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Milnor.RootLifts
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.SymbolHomomorphism

/-! The natural homomorphism from degree-two Milnor K-theory to the stable Steinberg kernel. -/

noncomputable section

universe u v

namespace KTheoryFoundations.Milnor

variable {F : Type u} {G : Type v} [Field F] [Field G]

namespace RootLifts

private theorem map_x (f : F →+* G) {i j : ℕ} (hij : i ≠ j) (t : F) :
    Steinberg.map f (x hij t) = x hij (f t) :=
  Steinberg.map_generator f ⟨i, j, hij, t⟩

private theorem map_w (f : F →+* G) {i j : ℕ} (hij : i ≠ j) (a : Fˣ) :
    Steinberg.map f (w hij a) = w hij (Units.map f.toMonoidHom a) := by
  simp only [Specs.RootLifts.w, map_mul, map_x, Units.coe_map, Units.coe_map_inv, map_neg]
  rfl

private theorem map_h (f : F →+* G) {i j : ℕ} (hij : i ≠ j) (a : Fˣ) :
    Steinberg.map f (h hij a) = h hij (Units.map f.toMonoidHom a) := by
  have hneg : Units.map f.toMonoidHom (-1 : Fˣ) = -1 := Units.map_neg_one f
  simp only [Specs.RootLifts.h, map_mul, map_w, hneg]

/-- The induced map on the kernel carries Steinberg symbols to Steinberg symbols. -/
theorem map_symbol (f : F →+* G) (a b : Fˣ) :
    K₂.map f (symbol a b) =
      symbol (Units.map f.toMonoidHom a) (Units.map f.toMonoidHom b) := by
  apply Subtype.ext
  simp only [K₂.map_coe, symbol_coe, map_commutatorElement, map_h]

end RootLifts

open scoped IsMulCommutative

local instance : IsMulCommutative (K₂ F) :=
  ALG02GroupTheory.Extensions.StableSteinberg.k₂_abelian F

open _root_.Specs.KTheoryFoundations.Milnor.Presentation
  (MultiplicativeInSlots VanishesOnSteinberg)

variable (F)

/-- The map induced by the commutator of the two designated diagonal lifts. -/
abbrev symbolMap : MilnorK F 2 →+ Additive (K₂ F) :=
  Specs.SymbolHomomorphism.symbolMap F

private def kernelSymbol (a : Fin 2 → Fˣ) : Additive (K₂ F) :=
  Additive.ofMul (RootLifts.symbol (a 0) (a 1))

private theorem kernelSymbol_multiplicative :
    MultiplicativeInSlots F (kernelSymbol F) := by
  intro a i x y
  have hi : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases hi i with rfl | rfl
  · apply Additive.toMul.injective
    simp only [kernelSymbol, Function.update_self,
      Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
    exact RootLifts.symbol_mul_left x y (a 1)
  · apply Additive.toMul.injective
    simp only [kernelSymbol, Function.update_self,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    exact RootLifts.symbol_mul_right (a 0) x y

private theorem kernelSymbol_steinberg : VanishesOnSteinberg F (kernelSymbol F) := by
  intro r s h a l t
  have hr : r = 0 := by omega
  have hs : s = 0 := by omega
  subst r
  subst s
  change Additive.ofMul (RootLifts.symbol (MilnorAlgebra.leftUnit a)
    (MilnorAlgebra.rightUnit a)) = 0
  exact congrArg Additive.ofMul (RootLifts.symbol_steinberg _ _ (add_sub_cancel _ _))

/-- The degree-two presentation gives the unique additive map with these symbol values. -/
theorem existsUnique_symbolMap :
    ∃! g : MilnorK F 2 →+ Additive (K₂ F), Specs.SymbolHomomorphism.IsSymbolMap F g :=
  MilnorAlgebra.existsUnique_symbol_lift F 2 (Additive (K₂ F)) (kernelSymbol F)
    (kernelSymbol_multiplicative F) (kernelSymbol_steinberg F)

@[simp]
theorem symbolMap_symbol (a : Fin 2 → Fˣ) :
    symbolMap F (MilnorAlgebra.symbol F a) = Additive.ofMul (RootLifts.symbol (a 0) (a 1)) :=
  Classical.epsilon_spec (existsUnique_symbolMap F).exists a

variable {F}

/-- The comparison commutes with the canonical maps induced by field homomorphisms. -/
theorem symbolMap_natural (f : F →+* G) :
    (K₂.map f).toAdditive.comp (symbolMap F) =
      (symbolMap G).comp (MilnorAlgebra.mapDegree f 2).toAddMonoidHom := by
  apply MilnorAlgebra.addHom_ext_symbols F
  intro a
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    MilnorAlgebra.mapDegree_symbol, symbolMap_symbol]
  exact congrArg Additive.ofMul (RootLifts.map_symbol f (a 0) (a 1))

end KTheoryFoundations.Milnor
