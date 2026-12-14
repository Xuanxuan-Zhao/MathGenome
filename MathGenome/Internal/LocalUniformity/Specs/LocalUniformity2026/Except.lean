import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LocalOrthogonality

open Filter MeasureTheory Set
open scoped Topology

namespace LocalUniformity.ExceptSpec

noncomputable section

universe u v

variable {N : NilpotentLieGroup.{u,v}} {k : ℕ} {M : FilteredNilmanifold N k}

/-- The normalized pointwise supremum on a window of positive real length. -/
def normalizedCorrelation (F : M.Quotient → ℂ) (f : ArithmeticSequence) (x H : ℝ) : ℝ :=
  AtomSpec.localCorrelation F f x H / H

set_option linter.checkUnivs false in
def normalizedCorrelationType.{a,b} := type_of% @normalizedCorrelation.{a,b}

def exceptionalCentres (F : M.Quotient → ℂ) (f : ArithmeticSequence) (X H ε : ℝ) : Set ℝ :=
  Icc X (2 * X) ∩ {x | ε < normalizedCorrelation F f x H}

def exceptionalProportion (F : M.Quotient → ℂ) (f : ArithmeticSequence) (X H ε : ℝ) : ℝ :=
  volume.real (exceptionalCentres F f X H ε) / X

def normalizedMean (F : M.Quotient → ℂ) (f : ArithmeticSequence) (X H : ℝ) : ℝ :=
  AtomSpec.localUniformity F f X H / (X * H)

/-- Only tail conditions matter for the two limits. In particular one may use
the raw function `(log X)^a`, including its auxiliary values at small `X`. -/
def IsCutoff (L : ℝ → ℝ) : Prop :=
  Tendsto L atTop atTop ∧ ∀ᶠ X in atTop, L X ≤ X

def UniformlyZero (L : ℝ → ℝ) (a : ℝ → ℝ → ℝ) : Prop :=
  Tendsto (fun X => sSup (a X '' Icc (L X) X)) atTop (𝓝 0)

def ExceptionalVanishes (F : M.Quotient → ℂ) (f : ArithmeticSequence) (L : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    UniformlyZero L (fun X H => exceptionalProportion F f X H ε)

def pointwiseBoundStatement.{a,b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {k : ℕ} {M : FilteredNilmanifold N k}
    (F : M.Quotient → ℂ) (f : ArithmeticSequence) (C : ℝ),
    (∀ z, ‖F z‖ ≤ 1) → 0 ≤ C → (∀ n : ℕ, 0 < n → ‖f n‖ ≤ C) →
    ∀ x H : ℝ, 0 < H →
      0 ≤ normalizedCorrelation F f x H ∧
        normalizedCorrelation F f x H ≤ C * (1 + 1 / H)

def measureBoundsStatement.{a,b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {k : ℕ} {M : FilteredNilmanifold N k}
    (F : M.Quotient → ℂ) (f : ArithmeticSequence) (C : ℝ),
    (∀ z, ‖F z‖ ≤ 1) → 0 ≤ C → (∀ n : ℕ, 0 < n → ‖f n‖ ≤ C) →
    ∀ X H ε : ℝ, 0 < H → H ≤ X → 0 < ε →
      MeasurableSet (exceptionalCentres F f X H ε) ∧
      exceptionalProportion F f X H ε ≤ AtomSpec.localUniformity F f X H / (ε * X * H) ∧
      normalizedMean F f X H ≤ ε + C * (1 + 1 / H) * exceptionalProportion F f X H ε

def meanIffExceptionalStatement.{a,b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {k : ℕ} {M : FilteredNilmanifold N k}
    (F : M.Quotient → ℂ) (f : ArithmeticSequence) (C : ℝ),
    (∀ z, ‖F z‖ ≤ 1) → 0 ≤ C → (∀ n : ℕ, 0 < n → ‖f n‖ ≤ C) →
    ∀ L, IsCutoff L →
      (UniformlyZero L (normalizedMean F f) ↔ ExceptionalVanishes F f L)

def exceptionalStatement.{a,b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F → ∀ L, IsCutoff L →
      ExceptionalVanishes F liouville L ∧ ExceptionalVanishes F moebius L

def periodicExceptionalStatement.{a,b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ wLiouville wMoebius : ArithmeticSequence, BoundedPeriodic wLiouville → BoundedPeriodic wMoebius →
    ∀ L, IsCutoff L →
      ExceptionalVanishes F (fun n => liouville n * wLiouville n) L ∧
      ExceptionalVanishes F (fun n => moebius n * wMoebius n) L

def logPowerCutoffStatement : Prop :=
  ∀ a : ℝ, 0 < a → IsCutoff (fun X => Real.log X ^ a)

/-- Eventual domination by any positive log power suffices, including
cutoffs that grow more slowly than every positive log power. -/
def slowerCutoffStatement : Prop :=
  ∀ (L : ℝ → ℝ) (a : ℝ), 0 < a → Tendsto L atTop atTop →
    (∀ᶠ X in atTop, L X ≤ Real.log X ^ a) → IsCutoff L

def alternatingCutoffStatement : Prop := by
  classical
  exact ∀ (A : Set ℝ) (L₁ L₂ : ℝ → ℝ), IsCutoff L₁ → IsCutoff L₂ → IsCutoff (A.piecewise L₁ L₂)

end

end LocalUniformity.ExceptSpec
