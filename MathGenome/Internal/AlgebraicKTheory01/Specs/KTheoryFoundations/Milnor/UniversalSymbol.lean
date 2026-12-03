import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.Algebra
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Equiv.Fin.Basic

namespace Specs.KTheoryFoundations.Milnor.UniversalSymbol

universe u v

/-- The degree-two Milnor symbol of an ordered pair of units. -/
def pairSymbol (F : Type u) [Field F] (p : Fˣ × Fˣ) : group F 2 :=
  symbol F ((finTwoArrowEquiv Fˣ).symm p)

/-- The Steinberg relations for a map from pairs of units to an additive group. -/
structure IsSteinbergSymbol (F : Type u) [Field F] {A : Type v} [AddCommGroup A]
    (s : Fˣ × Fˣ → A) : Prop where
  map_mul_left (a b c : Fˣ) : s (a * b, c) = s (a, c) + s (b, c)
  map_mul_right (a b c : Fˣ) : s (a, b * c) = s (a, b) + s (a, c)
  map_steinberg (a : SteinbergIndex F) : s (leftUnit a, rightUnit a) = 0

/-- The sign symbol is one when both real units are negative and zero otherwise. -/
noncomputable def realSignSymbol (p : ℝˣ × ℝˣ) : ZMod 2 :=
  (if (p.1 : ℝ) < 0 then 1 else 0) * (if (p.2 : ℝ) < 0 then 1 else 0)

def pairSymbolType :=
  ∀ (F : Type u) [Field F], Fˣ × Fˣ → group F 2

set_option linter.checkUnivs false in
def isSteinbergSymbolType :=
  ∀ (F : Type u) [Field F] {A : Type v} [AddCommGroup A], (Fˣ × Fˣ → A) → Prop

abbrev steinbergSymbolPredicate : isSteinbergSymbolType.{u, v} := @IsSteinbergSymbol

def realSignSymbolType := ℝˣ × ℝˣ → ZMod 2

def universalSteinbergSymbol : Prop :=
  ∀ (F : Type u) [Field F] (A : Type v) [AddCommGroup A],
    ∃ e : (group F 2 →+ A) ≃ {s : Fˣ × Fˣ → A // IsSteinbergSymbol F s},
      ∀ (g : group F 2 →+ A) (p : Fˣ × Fˣ), (e g).val p = g (pairSymbol F p)

def realSignSymbolIsSteinberg : Prop := IsSteinbergSymbol ℝ realSignSymbol

def realSignLift : Prop :=
  ∃ g : group ℝ 2 →+ ZMod 2,
    (∀ p : ℝˣ × ℝˣ, g (pairSymbol ℝ p) = realSignSymbol p) ∧
    g (pairSymbol ℝ (-1, -1)) = 1

def realNegativePairOrder : Prop := addOrderOf (pairSymbol ℝ (-1, -1)) = 2

end Specs.KTheoryFoundations.Milnor.UniversalSymbol
