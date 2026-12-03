import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveKZero
import MathGenome.Internal.AlgebraCore.Specs.P103.Ch10.ProjectiveResolutions
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Finite resolutions and their Euler classes in the projective Grothendieck group. -/

open scoped BigOperators
open CategoryTheory

universe u v

namespace KTheoryFoundations.Specs

open P103.Specs.Ch10.ProjectiveResolutions (Resolution)

variable (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module Rᵐᵒᵖ M]

/-- An exact augmented projective resolution with finitely generated terms.
The length is the number of degrees retained, with all subsequent terms zero. -/
structure FiniteProjectiveResolution where
  resolution : Resolution Rᵐᵒᵖ M
  projective : resolution.IsProjective
  finite : ∀ n, Module.Finite Rᵐᵒᵖ (resolution.complex.X n)
  length : ℕ
  zero_above : ∀ n, length ≤ n → Subsingleton (resolution.complex.X n)

variable {R M}

namespace FiniteProjectiveResolution

/-- The finite projective module in degree `n` of a resolution. -/
def term (P : FiniteProjectiveResolution R M) (n : ℕ) : FiniteProjective.{u,max u v} R :=
  ⟨P.resolution.complex.X n, P.finite n, P.projective n⟩

/-- The alternating sum of the projective classes in the resolution. -/
noncomputable def euler (P : FiniteProjectiveResolution R M) : KZero R :=
  ∑ n ∈ Finset.range P.length, ((-1 : ℤ) ^ n) • KZero.of (P.term n)

end FiniteProjectiveResolution

set_option linter.checkUnivs false in
def FiniteProjectiveResolutionType :=
  ∀ (R : Type u) [Ring R] (M : Type v) [AddCommGroup M] [Module Rᵐᵒᵖ M],
    Type (max u v + 1)

abbrev finiteProjectiveResolutionValue (R : Type u) [Ring R] (M : Type v)
    [AddCommGroup M] [Module Rᵐᵒᵖ M] := FiniteProjectiveResolution R M

set_option linter.checkUnivs false in
def FiniteProjectiveResolutionTermType :=
  ∀ {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M],
    FiniteProjectiveResolution R M → ℕ → FiniteProjective.{u,max u v} R

set_option linter.checkUnivs false in
def FiniteProjectiveResolutionEulerType :=
  ∀ {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M],
    FiniteProjectiveResolution R M → KZero R

/-- The identity on the resolved module lifts to a chain map of the given resolutions. -/
def FiniteProjectiveResolutionExistsComparison : Prop :=
  ∀ {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (P Q : FiniteProjectiveResolution R M),
    ∃ f : P.resolution.complex ⟶ Q.resolution.complex,
      Q.resolution.ε.comp (f.f 0).hom = P.resolution.ε

/-- Adding further zero terms leaves the Euler sum unchanged. -/
def FiniteProjectiveResolutionEulerEqSumOfLe : Prop :=
  ∀ {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (P : FiniteProjectiveResolution R M) (n : ℕ), P.length ≤ n →
      P.euler = ∑ j ∈ Finset.range n, ((-1 : ℤ) ^ j) • KZero.of (P.term j)

/-- The Euler classes agree for any two finite projective resolutions of the same module. -/
def FiniteProjectiveResolutionEulerEq : Prop :=
  ∀ {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (P Q : FiniteProjectiveResolution R M), P.euler = Q.euler

end KTheoryFoundations.Specs
