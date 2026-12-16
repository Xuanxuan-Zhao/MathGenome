import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Sel

open MeasureTheory
open LocalUniformity

namespace ShiftLimits.LocalTests.Spec

noncomputable section

/-- The rational coefficient tests form a countable family independent of the window. -/
def rationalPolynomialsCountable.{a,b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d),
    Countable {g : M.AdaptedPolynomial // SelSpec.RationalPolynomial B g}

/-- Equation (uf) with explicit polynomial evaluation and the integer points of
    the half-open real window. -/
def localUniformityFormula.{a,b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {k : ℕ} {M : FilteredNilmanifold N k}
    (F : M.Quotient → ℂ) (f : ArithmeticSequence) (X H : ℝ),
    0 < H → H ≤ X →
    AtomSpec.localUniformity F f X H =
      ∫ x in Set.Icc X (2 * X), ⨆ g : M.AdaptedPolynomial,
        ‖∑ n ∈ Finset.Ioc ⌊x⌋ ⌊x + H⌋, f n.toNat *
          F (QuotientGroup.mk (N.exp (∑ i : Fin (k + 1),
            (n : ℝ) ^ (i : ℕ) • g.coefficient i)))‖

/-- A fresh rational polynomial may be used at every real centre. -/
def rationalCorrelation.{a,b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ) (f : ArithmeticSequence),
    AtomSpec.IsFixedObservable B F → ∀ x H : ℝ,
    AtomSpec.localCorrelation F f x H =
      ⨆ g : {g : M.AdaptedPolynomial // SelSpec.RationalPolynomial B g},
        ‖∑ n ∈ (ShortInterval.mk x H).integers,
          zeroExtend f n * AtomSpec.nilsequence F g.val n‖

def correlationMeasurable.{a,b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {k : ℕ} {M : FilteredNilmanifold N k}
    (F : M.Quotient → ℂ) (f : ArithmeticSequence) (H : ℝ),
    Measurable fun x => AtomSpec.localCorrelation F f x H

def correlationIntegrable.{a,b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {k : ℕ} {M : FilteredNilmanifold N k}
    (F : M.Quotient → ℂ) (f : ArithmeticSequence),
    (∀ y, ‖F y‖ ≤ 1) → ∀ X H : ℝ, 0 < H → H ≤ X →
    IntegrableOn (fun x => AtomSpec.localCorrelation F f x H) (Set.Icc X (2 * X))

end

end ShiftLimits.LocalTests.Spec
