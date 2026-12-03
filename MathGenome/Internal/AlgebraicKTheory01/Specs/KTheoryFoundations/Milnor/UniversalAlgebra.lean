import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.Algebra

/-! The universal property for unital maps from the graded Milnor ring. -/

namespace Specs.KTheoryFoundations.Milnor.UniversalAlgebra

universe u v

/-- A degree-one additive map satisfying Steinberg extends uniquely as a graded ring map. -/
def existsUniqueGradedRingHom : Prop :=
  ∀ (F : Type u) [Field F] (A : Type v) [Ring A]
    (B : ℕ → Submodule ℤ A) [GradedAlgebra B]
    (f : Additive Fˣ →+ B 1),
    (∀ a : SteinbergIndex F,
      (f (Additive.ofMul (leftUnit a)) : A) * (f (Additive.ofMul (rightUnit a)) : A) = 0) →
    ∃! g : algebra F →+* A,
      (∀ (n : ℕ) (x : group F n), g (x : algebra F) ∈ B n) ∧
      (∀ a : Additive Fˣ, g (generator F a : algebra F) = (f a : A))

/-- A unital extension sends symbols to ordered products and integers to integer casts. -/
def ringHomApplySymbolAndIntCast : Prop :=
  ∀ (F : Type u) [Field F] (A : Type v) [Ring A]
    (B : ℕ → Submodule ℤ A) (f : Additive Fˣ →+ B 1) (g : algebra F →+* A),
    (∀ a : Additive Fˣ, g (generator F a : algebra F) = (f a : A)) →
    (∀ (n : ℕ) (a : Fin n → Fˣ),
      g (symbol F a : algebra F) = (List.ofFn fun i => (f (Additive.ofMul (a i)) : A)).prod) ∧
    (∀ z : ℤ, g (z : algebra F) = (z : A))

/-- A graded ring map restricts to a degree-one additive map satisfying Steinberg. -/
def existsUniqueGradedRingHomRestriction : Prop :=
  ∀ (F : Type u) [Field F] (A : Type v) [Ring A]
    (B : ℕ → Submodule ℤ A) [GradedAlgebra B] (g : algebra F →+* A),
    (∀ (n : ℕ) (x : group F n), g (x : algebra F) ∈ B n) →
    ∃! f : Additive Fˣ →+ B 1,
      (∀ a : Additive Fˣ, g (generator F a : algebra F) = (f a : A)) ∧
      (∀ a : SteinbergIndex F,
        (f (Additive.ofMul (leftUnit a)) : A) * (f (Additive.ofMul (rightUnit a)) : A) = 0)

end Specs.KTheoryFoundations.Milnor.UniversalAlgebra
