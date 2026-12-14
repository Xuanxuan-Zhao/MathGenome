import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Fiber
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvSize
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Quant

open MeasureTheory

namespace LocalUniformity.VerticalSpec

universe u v
noncomputable section

open StateSpec FiberSpec InvSizeSpec

/-- The translated local integer window from (6.4). -/
def gridSamples (T : TranslatedGrids) (p : ↑T.labels) : Finset ℤ := by
  classical
  exact (Finset.Icc 0 (T.N : ℤ)).filter (gridWindow T p)

/-- The residual pairing in (6.4), without the previous-band arithmetic weight.
The prime law is the law of the full band, and the sum is restricted to the
labels on which the family is defined. -/
def residualPairing {G G' : NilpotentLieGroup.{u,v}} {k l d Q₀ : ℕ}
    {X : FilteredNilmanifold G k} {X' : FilteredNilmanifold G' l}
    {T : TranslatedGrids} {B : AdaptedIntegralBasis X d}
    {F : X.Quotient → ℂ} {a : ↑T.labels → IntegerSequence}
    (A : Family T B F a Q₀) (L : Cover A)
    (μ : @Measure (Fibre L) (borel _)) (ν : ℕ → ℝ)
    (Φ : X'.Quotient → ℂ) (g' : X'.AdaptedPolynomial) : ℂ :=
  ∑ p : ↑T.labels, ((ν p.val * (p.val : ℝ) / T.V : ℝ) : ℂ) *
    ∑ m ∈ gridSamples T p, (a p m - averagedAtom A L.star L.plus L.samples μ p m) *
      conjugate (Φ (QuotientGroup.mk
        (FilteredLieGroup.AdaptedPolynomial.eval g' (gridSubstitution T p m))))

/-- A basis in the two product coordinates for the exponential preimage of
the given subgroup, with a bound on the height of each entry. -/
def ProductSubgroupHeight {H G' : NilpotentLieGroup.{u,v}} {e f : ℕ}
    (b : Module.Basis (Fin e) ℝ H.Algebra)
    (b' : Module.Basis (Fin f) ℝ G'.Algebra)
    (U : Subgroup (H.G × G'.G)) (R : ℝ) : Prop :=
  ∃ (W : Submodule ℝ (H.Algebra × G'.Algebra)) (j : ℕ)
      (w : Module.Basis (Fin j) ℝ W),
    (W : Set (H.Algebra × G'.Algebra)) =
      (fun z : H.Algebra × G'.Algebra => (H.exp z.1, G'.exp z.2)) ⁻¹'
        (U : Set (H.G × G'.G)) ∧
    (∀ i a, RationalEntryHeightAtMost (b.repr (w i : H.Algebra × G'.Algebra).1 a) R) ∧
    (∀ i a, RationalEntryHeightAtMost (b'.repr (w i : H.Algebra × G'.Algebra).2 a) R)

/-- The vertical part of refinement. The basis in the first factor uses the
actual intersection lattice and the state's own filtration. The displayed
intersections specify the induced filtration on the common middle subgroup. -/
def factorizationStatement : Prop :=
  ∀ k l a₀ : ℕ, ∃ c b : ℕ, ∀ τ : ℝ, 2 ≤ τ →
    ∀ {G G' : NilpotentLieGroup.{u,v}} {d f M Q₀ : ℕ}
      {X : FilteredNilmanifold G k} {X' : FilteredNilmanifold G' l}
      {T : TranslatedGrids} (B : AdaptedIntegralBasis X d) (B' : AdaptedIntegralBasis X' f)
      (F : X.Quotient → ℂ) (Φ : X'.Quotient → ℂ) (g' : X'.AdaptedPolynomial)
      (a : ↑T.labels → IntegerSequence),
    1 ≤ M → Q₀ ≤ M → ControlledCount τ a₀ d → ControlledCount τ a₀ f →
    (M : ℝ) ≤ Q τ a₀ →
    ChartSpec.RationalBasis B.basis M → ChartSpec.RationalBasis B'.basis M →
    (∀ x, ‖F x‖ ≤ 1) → (∀ x y, ‖F x - F y‖ ≤ (M : ℝ) * B.quotientDistance x y) →
    (∀ x, ‖Φ x‖ ≤ 1) → (∀ x y, ‖Φ x - Φ y‖ ≤ (M : ℝ) * B'.quotientDistance x y) →
    |(T.N : ℝ) - T.V| ≤ 1 → Q τ b ≤ T.P → τ ^ b ≤ Real.log (T.V / T.P) →
    ∀ (band : Finset ℕ) (ν : ℕ → ℝ), T.labels ⊆ band →
    QuantSpec.PrimeBandLaw T.P band ν → T.P / Q τ a₀ ≤ (band.card : ℝ) →
    ∀ (A : Family T B F a Q₀) (L : Cover A),
    (L.period : ℝ) ≤ Q τ a₀ →
    (∃ outer inner : ℕ, (outer : ℝ) ≤ Q τ a₀ ∧ (inner : ℝ) ≤ Q τ a₀ ∧
      GridsSpec.HasLogarithmicGrids B.basis L.star outer inner) →
    ∀ (μ : @Measure (Fibre L) (borel _)), FibreProbability (Intersection L) A.K μ →
    precision τ a₀ ≤ ‖residualPairing A L μ ν Φ g'‖ →
    ∃ (S : Finset ↑T.labels) (Z : FilteredNilmanifold A.model.H k)
      (e : ℕ) (D : AdaptedIntegralBasis Z e)
      (U : Subgroup (A.model.H.G × G'.G)),
      T.P / Q τ c ≤ (S.card : ℝ) ∧ e ≤ d ∧
      Z.lattice = Intersection L ∧ Z.toFilteredLieGroup = A.model.Y.toFilteredLieGroup ∧
      ∃ J : A.model.H.Algebra →ₗ[ℝ] G.Algebra,
        Function.Injective J ∧ (∀ x, G.exp (J x) = A.model.incl (A.model.H.exp x)) ∧
        (∀ i j, RationalEntryHeightAtMost (B.basis.repr (J (D.basis i)) j) (Q τ c)) ∧
        D.structureConstantsHeightAtMost (Q τ c) ∧
        ¬ A.K.prod (⊥ : Subgroup G'.G) ≤ U ∧
        (∀ i : ℕ, let Uᵢ := U ⊓ (Z.layer i).prod (X'.layer i)
          IsRationalSubgroup (Z.lattice.prod X'.lattice) Uᵢ ∧
            ProductSubgroupHeight D.basis B'.basis Uᵢ (Q τ c)) ∧
        ∀ p ∈ S, ∃ (ε₁ u₁ ρ₁ : ℝ → A.model.H.G) (ε₂ u₂ ρ₂ : ℝ → G'.G),
          D.smoothOn ε₁ ⟨0, T.V / T.P⟩ (Q τ c) ∧
          B'.smoothOn ε₂ ⟨0, T.V / T.P⟩ (Q τ c) ∧
          D.denominatorAtMost ρ₁ (Q τ c) ∧ B'.denominatorAtMost ρ₂ (Q τ c) ∧
          Z.IsAdapted u₁ ∧ X'.IsAdapted u₂ ∧
          (∀ m, (u₁ m, u₂ m) ∈ U) ∧
          ∀ m : ℝ,
            (FilteredLieGroup.AdaptedPolynomial.eval (A.h p) m,
              FilteredLieGroup.AdaptedPolynomial.eval g' (gridSubstitution T p m)) =
              (ε₁ m, ε₂ m) * (u₁ m, u₂ m) * (ρ₁ m, ρ₂ m)

end
end LocalUniformity.VerticalSpec
