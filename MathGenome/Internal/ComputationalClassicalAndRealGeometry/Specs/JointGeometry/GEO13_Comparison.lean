import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OMin
import Mathlib.Topology.Constructions

namespace Specs.JointGeometry.GEO13_Comparison

open Set GEO13_OMin

universe u v w

/-- The common hypotheses of the two comparison assertions. -/
def ComparisonHypotheses {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [IsRealClosed F] (E : Expansion.{u,v,w} F) {m : ℕ} {A : Set (Fin m → F)}
    (f g : A → F) : Prop :=
  letI : TopologicalSpace F := Preorder.topology F
  Definable E A ∧ IsClosed A ∧ A.Nonempty ∧
    (∃ B : F, ∀ x ∈ A, ∀ i : Fin m, |x i| ≤ B) ∧
    DefinableMap E (fun x : A => fun _ : Fin 1 => f x) ∧
    DefinableMap E (fun x : A => fun _ : Fin 1 => g x) ∧
    Continuous f ∧ Continuous g ∧ ∀ x, f x = 0 → g x = 0

/-- The lower comparison is the attained minimum on each superlevel set of `|g|`.
The function's graph is specified on the entire interval of positive thresholds,
which is empty when `g` vanishes identically. -/
def lowerComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    ∀ (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {m : ℕ} {A : Set (Fin m → F)} {f g : A → F},
      ComparisonHypotheses E f g →
      ∃ b : A, (∀ x : A, |g x| ≤ |g b|) ∧
        ∃ a : F → F,
          Definable E {z : Fin 2 → F | z 0 ∈ Ioc 0 |g b| ∧ a (z 0) = z 1} ∧
          MonotoneOn a (Ioc 0 |g b|) ∧
          (∀ r ∈ Ioc 0 |g b|, 0 < a r ∧
            IsLeast {y : F | ∃ x : A, r ≤ |g x| ∧ y = |f x|} (a r)) ∧
          ∀ x : A, g x ≠ 0 → a |g x| ≤ |f x|

/-- Polynomial boundedness gives a single positive power and constant valid all over `A`. -/
def powerComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    ∀ (E : Expansion.{u,v,w} F), IsOMinimal E → IsPolynomiallyBounded E →
    ∀ {m : ℕ} {A : Set (Fin m → F)} {f g : A → F},
      ComparisonHypotheses E f g →
      ∃ (N : ℕ) (C : F), 1 ≤ N ∧ 0 < C ∧ ∀ x : A, |g x| ^ N ≤ C * |f x|

end Specs.JointGeometry.GEO13_Comparison
