import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPoly
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Grids

open scoped BigOperators

namespace LocalUniformity.InvVerticalSpec

noncomputable section

universe u v

open InvPolySpec InvSizeSpec

variable {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {X : FilteredNilmanifold N k}

/-- The actual chain quotient distance from the adapted integral coordinates. -/
def ObservableBounds (B : AdaptedIntegralBasis X d) (S L : ℝ) (F : X.Quotient → ℂ) : Prop :=
  (∀ x, ‖F x‖ ≤ S) ∧ ∀ x y, ‖F x - F y‖ ≤ L * B.quotientDistance x y

/-- Structure constants and central basis entries are measured in the same ambient basis. -/
def CentralBasisBounds (B : AdaptedIntegralBasis X d) {T : Submodule ℝ N.Algebra}
    {e : ℕ} (a : Module.Basis (Fin e) ℝ T) (A : ℝ) (C : ℕ) : Prop :=
  ControlledCount A C d ∧ B.structureConstantsHeightAtMost (Q A C) ∧
  ∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) (Q A C)

/-- This parametrizes every logarithmic period, including the dimension-zero case. -/
def IsPeriodBasis {T : Submodule ℝ N.Algebra} {e : ℕ} (a : Module.Basis (Fin e) ℝ T) : Prop :=
  ∀ Z : T, N.exp (Z : N.Algebra) ∈ X.lattice ↔
    ∀ i, ∃ m : ℤ, a.repr Z i = (m : ℝ)

/-- Heights in the indicated real basis, without choosing a generator of a central line. -/
def FrequencyHeight {T : Submodule ℝ N.Algebra} {e : ℕ} (a : Module.Basis (Fin e) ℝ T)
    (H : ℝ) (η : T →ₗ[ℝ] ℝ) : Prop :=
  ∀ i, RationalEntryHeightAtMost (η (a i)) H

def periodBasisStatement : Prop :=
  ∀ s k C : ℕ, ∃ D : ℕ, ∀ (A : ℝ) (N : NilpotentLieGroup.{u,v})
    (d e : ℕ) (X : FilteredNilmanifold N k) (B : AdaptedIntegralBasis X d)
    (T : Submodule ℝ N.Algebra) (a : Module.Basis (Fin e) ℝ T),
    2 ≤ A → N.lowerCentral (s + 1) = ⊥ →
    IsRationalCentralSpace X T → CentralBasisBounds B a A C →
    ∃ b : Module.Basis (Fin e) ℝ T, IsPeriodBasis (X := X) b ∧
      (∀ i j, RationalEntryHeightAtMost (a.repr (b i) j) (Q A D)) ∧
      (∀ i j, RationalEntryHeightAtMost (b.repr (a i) j) (Q A D)) ∧
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (b i : N.Algebra) j) (Q A D))

/-- Components of the uniform approximation retain every central character of the input.
In particular a nonzero component has the same real functional on the intersection. -/
def Expansion {T : Submodule ℝ N.Algebra} {e : ℕ} (a : Module.Basis (Fin e) ℝ T)
    (B : AdaptedIntegralBasis X d) (F : X.Quotient → ℂ)
    (A : ℝ) (C P D : ℕ) (m : ℕ) (η : Fin m → T →ₗ[ℝ] ℝ)
    (G : Fin m → X.Quotient → ℂ) : Prop :=
  (m : ℝ) ≤ Q A D ∧
  (∀ x, ‖F x - ∑ i, G i x‖ ≤ precision A P) ∧
  (∀ i, HasVerticalFrequency X (η i) (G i) ∧
    FrequencyHeight a (Q A D) (η i) ∧ ObservableBounds B (Q A C) (Q A C) (G i)) ∧
  ∀ (U : Submodule ℝ N.Algebra) (ξ : U →ₗ[ℝ] ℝ), HasVerticalFrequency X ξ F →
    ∀ i, HasVerticalFrequency X ξ (G i) ∧
      ((∃ x, G i x ≠ 0) → ∀ (Z : T) (W : U), (Z : N.Algebra) = (W : N.Algebra) →
        η i Z = ξ W)

def expansionStatement : Prop :=
  ∀ s k C P : ℕ, ∃ D : ℕ, ∀ (A : ℝ) (N : NilpotentLieGroup.{u,v})
    (d e : ℕ) (X : FilteredNilmanifold N k) (B : AdaptedIntegralBasis X d)
    (T : Submodule ℝ N.Algebra) (a : Module.Basis (Fin e) ℝ T) (F : X.Quotient → ℂ),
    2 ≤ A → N.lowerCentral (s + 1) = ⊥ →
    IsRationalCentralSpace X T → CentralBasisBounds B a A C →
    ObservableBounds B (Q A C) (Q A C) F →
    ∃ (m : ℕ) (η : Fin m → T →ₗ[ℝ] ℝ) (G : Fin m → X.Quotient → ℂ),
      Expansion a B F A C P D m η G

def weightedMean {Y : Type v} {n : ℕ} (x : Fin n → Y) (w : Fin n → ℂ)
    (F : Y → ℂ) : ℂ :=
  (∑ i, w i * F (x i)) / (n : ℂ)

/-- Weights may be arbitrary bounded complex weights. Taking all weights one gives the mean
on any finite list of points. The approximation also achieves the requested precision. -/
def retentionStatement : Prop :=
  ∀ s k C P E : ℕ, ∃ D : ℕ, ∀ (A : ℝ) (N : NilpotentLieGroup.{u,v})
    (d e : ℕ) (X : FilteredNilmanifold N k) (B : AdaptedIntegralBasis X d)
    (T : Submodule ℝ N.Algebra) (a : Module.Basis (Fin e) ℝ T) (F : X.Quotient → ℂ),
    2 ≤ A → N.lowerCentral (s + 1) = ⊥ →
    IsRationalCentralSpace X T → CentralBasisBounds B a A C →
    ObservableBounds B (Q A C) (Q A C) F →
    ∃ (m : ℕ) (η : Fin m → T →ₗ[ℝ] ℝ) (G : Fin m → X.Quotient → ℂ),
      Expansion a B F A C P D m η G ∧
      ∀ (n : ℕ) (x : Fin n → X.Quotient) (w : Fin n → ℂ),
        (∀ i, ‖w i‖ ≤ Q A E) → LargeMean A E (weightedMean x w F) →
        ∃ i, LargeMean A D (weightedMean x w (G i))

/-- A linear lift of the surviving central directions records the identification of
real functionals. For a restriction it is the inclusion on the surviving subspace.
For descent it is a section on the image of the original central space. -/
def EquivariantLift {P : NilpotentLieGroup.{u,v}} {l : ℕ} {Y : FilteredNilmanifold P l}
    {T : Submodule ℝ N.Algebra} {U : Submodule ℝ P.Algebra} (J : U →ₗ[ℝ] T)
    (F : X.Quotient → ℂ) (G : Y.Quotient → ℂ) : Prop :=
  ∀ (z : U) (y : Y.Quotient), ∃ x : X.Quotient,
    G y = F x ∧ G (P.exp (z : P.Algebra) • y) = F (N.exp (J z : N.Algebra) • x)

/-- Character transport for restriction or descent, followed by integrality on the
actual target lattice. The lift only needs bounds on its coefficients in the
indicated bases. -/
def transportStatement : Prop :=
  ∀ s l C : ℕ, ∃ D : ℕ, ∀ (A : ℝ)
    (N P : NilpotentLieGroup.{u,v}) (k d e f : ℕ)
    (X : FilteredNilmanifold N k) (Y : FilteredNilmanifold P l)
    (B : AdaptedIntegralBasis Y d)
    (T : Submodule ℝ N.Algebra) (U : Submodule ℝ P.Algebra)
    (a : Module.Basis (Fin e) ℝ T) (b : Module.Basis (Fin f) ℝ U)
    (J : U →ₗ[ℝ] T) (η : T →ₗ[ℝ] ℝ) (F : X.Quotient → ℂ) (G : Y.Quotient → ℂ),
    2 ≤ A → P.lowerCentral (s + 1) = ⊥ →
    IsRationalCentralSpace Y U → CentralBasisBounds B b A C →
    ControlledCount A C e → FrequencyHeight a (Q A C) η →
    (∀ i j, |a.repr (J (b i)) j| ≤ Q A C) →
    HasVerticalFrequency X η F → EquivariantLift (Y := Y) J F G → (∃ y, G y ≠ 0) →
    HasVerticalFrequency Y (η.comp J) G ∧ FrequencyHeight b (Q A D) (η.comp J)

end

end LocalUniformity.InvVerticalSpec
