import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Vertical

open Filter MeasureTheory

namespace LocalUniformity.RefinementSpec

open StateSpec FiberSpec InvSizeSpec

universe u v

private def liftImageLabel {T : TranslatedGrids} {S : Finset ↑T.labels}
    (p : ↑(S.image Subtype.val)) : ↑T.labels :=
  ⟨p.val, by
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp p.property
    exact hq ▸ q.property⟩

/-- The same translated grids on a subset of the old labels. -/
def restrictGrids (T : TranslatedGrids) (S : Finset ↑T.labels) : TranslatedGrids where
  labels := S.image Subtype.val
  P := T.P
  V := T.V
  N := T.N
  r p := T.r (liftImageLabel p)
  positiveP := T.positiveP
  positiveV := T.positiveV
  prime p := T.prime (liftImageLabel p)
  band p := T.band (liftImageLabel p)
  residue p := T.residue (liftImageLabel p)

/-- The inclusion of a retained label into the original family. -/
def originalLabel {T : TranslatedGrids} {S : Finset ↑T.labels}
    (p : ↑(restrictGrids T S).labels) : ↑T.labels :=
  liftImageLabel p

/-- Dimension of a connected rational subgroup, in exponential coordinates. -/
noncomputable def subgroupDimension {H : NilpotentLieGroup.{u,v}} (K : Subgroup H.G) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (H.exp ⁻¹' (K : Set H.G)))

/-- One collection of the source data for the unweighted residual test in (6.4). -/
structure Input (k l : ℕ) where
  G : NilpotentLieGroup.{u,v}
  G' : NilpotentLieGroup.{u,v}
  d : ℕ
  f : ℕ
  X : FilteredNilmanifold G k
  X' : FilteredNilmanifold G' l
  B : AdaptedIntegralBasis X d
  B' : AdaptedIntegralBasis X' f
  F : X.Quotient → ℂ
  Φ : X'.Quotient → ℂ
  g' : X'.AdaptedPolynomial
  T : TranslatedGrids
  a : ↑T.labels → IntegerSequence
  Q₀ : ℕ
  A : Family T B F a Q₀
  L : Cover A
  μ : @Measure (Fibre L) (borel _)
  band : Finset ℕ
  ν : ℕ → ℝ

/-- Bounds for the state, its chosen lattice cover, the test and the residual pairing. -/
def Input.HasLargeResidual {k l : ℕ} (I : Input.{u,v} k l) (τ : ℝ) (a₀ : ℕ) : Prop :=
  (∃ M : ℕ, 1 ≤ M ∧ I.Q₀ ≤ M ∧ (M : ℝ) ≤ Q τ a₀ ∧
    ChartSpec.RationalBasis I.B.basis M ∧ ChartSpec.RationalBasis I.B'.basis M ∧
    (∀ x y, ‖I.F x - I.F y‖ ≤ (M : ℝ) * I.B.quotientDistance x y) ∧
    (∀ x y, ‖I.Φ x - I.Φ y‖ ≤ (M : ℝ) * I.B'.quotientDistance x y)) ∧
  ControlledCount τ a₀ I.d ∧ ControlledCount τ a₀ I.f ∧
  (∀ x, ‖I.F x‖ ≤ 1) ∧ (∀ x, ‖I.Φ x‖ ≤ 1) ∧
  |(I.T.N : ℝ) - I.T.V| ≤ 1 ∧
  I.T.labels ⊆ I.band ∧ QuantSpec.PrimeBandLaw I.T.P I.band I.ν ∧
  I.T.P / Q τ a₀ ≤ (I.band.card : ℝ) ∧
  (I.L.period : ℝ) ≤ Q τ a₀ ∧
  (∃ outer inner : ℕ, (outer : ℝ) ≤ Q τ a₀ ∧ (inner : ℝ) ≤ Q τ a₀ ∧
    GridsSpec.HasLogarithmicGrids I.B.basis I.L.star outer inner) ∧
  FibreProbability (Intersection I.L) I.A.K I.μ ∧
  precision τ a₀ ≤ ‖VerticalSpec.residualPairing I.A I.L I.μ I.ν I.Φ I.g'‖

/-- A state for the original atoms on the retained grids, with smaller unobserved
subgroup and a uniform bound for all the data of the new state. -/
def Input.HasRefinement {k l : ℕ} (I : Input.{u,v} k l) (τ : ℝ) (c : ℕ) : Prop :=
  ∃ (S : Finset ↑I.T.labels) (R : ℕ)
    (A' : Family (restrictGrids I.T S) I.B I.F (fun p => I.a (originalLabel p)) R),
    I.T.P / Q τ c ≤ (S.card : ℝ) ∧ (R : ℝ) ≤ Q τ c ∧
    subgroupDimension A'.K < subgroupDimension I.A.K

/-- Lemma 6.1 in the growth regime of the translated local interval.
The new state represents the same atoms on the retained labels. -/
def refinementStatement : Prop :=
  ∀ (k l a₀ j : ℕ), 1 ≤ j →
    ∀ (c d : ℝ), 0 < c → c ≤ d →
      ∃ C : ℕ, ∀ {ι : Type} (𝓕 : Filter ι) (t h : ι → ℝ) (I : ι → Input.{u,v} k l),
        QuantSpec.GrowthRegime 𝓕 t h (fun x => (I x).T.P) →
        (∀ᶠ x in 𝓕, c * (h x * (I x).T.P ^ j) ≤ (I x).T.V ∧
          (I x).T.V ≤ d * (h x * (I x).T.P ^ j)) →
        (∀ᶠ x in 𝓕, (I x).HasLargeResidual (t x) a₀) →
        ∀ᶠ x in 𝓕, (I x).HasRefinement (t x) C

end LocalUniformity.RefinementSpec
