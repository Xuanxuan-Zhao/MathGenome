import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvTagModelAlgebra

open scoped BigOperators

namespace LocalUniformity.InvTagModelDescentSpec

open InvRankDataSpec.Filtration InvTagModelAlgebraSpec InvTagModelSpec
open GradedSpec InvTagsSpec InvMultidegreeDataSpec InvSizeSpec InvExtensionSpec

noncomputable section

universe u v a b c d w

def quotientMap {H : Type a} {G : Type b} [Group H] [Group G]
    {Γ : Subgroup H} {Λ : Subgroup G} (f : H →* G) (hf : Γ ≤ Λ.comap f) :
    (H ⧸ Γ) → (G ⧸ Λ) :=
  Quotient.map' f (fun x y h => by
    apply QuotientGroup.leftRel_apply.mpr
    simpa only [map_mul, map_inv] using (Subgroup.mem_comap.mp (hf (QuotientGroup.leftRel_apply.mp h))))

def quotientMapType := type_of% @quotientMap

def liftPairedTrajectoryStatement : Prop :=
  ∀ {t : ℕ}
    {N₁ : NilpotentLieGroup.{a,b}} {N₂ : NilpotentLieGroup.{c,d}} {J : NilpotentLieGroup.{u,v}}
    (X₁ : FilteredNilmanifold N₁ t) (X₂ : FilteredNilmanifold N₂ t)
    (Y : FilteredNilmanifold J t)
    (u : X₁.AdaptedPolynomial) (v : X₂.AdaptedPolynomial)
    (φ : J.Algebra →ₗ⁅ℝ⁆ (N₁.Algebra × N₂.Algebra))
    (f₁ : J.G →* N₁.G) (f₂ : J.G →* N₂.G)
    (h₁ : ∀ z, f₁ (J.exp z) = N₁.exp (φ z).1)
    (h₂ : ∀ z, f₂ (J.exp z) = N₂.exp (φ z).2)
    (hu : u.eval X₁ 0 = 1) (hv : v.eval X₂ 0 = 1)
    (hcoeff : ∀ i : Fin (t + 1), 0 < i.val →
      ∃ z ∈ lieLayerSpace Y.toFilteredLieGroup i, φ z = (u.coefficient i, v.coefficient i)),
    ∃ p : Y.AdaptedPolynomial, ∀ n : ℝ,
      f₁ (p.eval Y n) = u.eval X₁ n ∧ f₂ (p.eval Y n) = v.eval X₂ n

def controlledObservable_pullbackStatement : Prop :=
  ∀ (t c : ℕ),
    ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
      ∀ {P : NilpotentLieGroup.{u,v}} {N : NilpotentLieGroup.{a,b}} {d e : ℕ}
        {X : FilteredNilmanifold N t} {Y : FilteredNilmanifold P t}
        (B : AdaptedIntegralBasis X d) (E : AdaptedIntegralBasis Y e)
        (f : P.G →* N.G) (L : P.Algebra →ₗ[ℝ] N.Algebra)
        (hf : Y.lattice ≤ X.lattice.comap f),
        (∀ z, f (P.exp z) = N.exp (L z)) →
        N.lowerCentral (t+1) = ⊥ →
        ControlledCount A c d → ControlledCount A c e →
        B.structureConstantsHeightAtMost (Q A c) →
        (∀ j k, RationalEntryHeightAtMost (B.basis.repr (L (E.basis j)) k) (Q A c)) →
        ∀ {V : Type w} [NormedAddCommGroup V] (F : X.Quotient → V),
          ControlledObservable B A c F → ControlledObservable E A C (F ∘ quotientMap f hf)

def pairedObservable_invariantStatement : Prop :=
  ∀ {t l : ℕ}
    {N₁ : NilpotentLieGroup.{a,b}} {N₂ : NilpotentLieGroup.{c,d}} {J : NilpotentLieGroup.{u,v}}
    (X₁ : FilteredNilmanifold N₁ t) (X₂ : FilteredNilmanifold N₂ t)
    (Y : FilteredNilmanifold J t)
    {m : ℕ} (F : X₁.Quotient → ℂ) (Θ : X₂.Quotient → EuclideanSpace ℂ (Fin m))
    {T₁ : Submodule ℝ N₁.Algebra} {T₂ : Submodule ℝ N₂.Algebra}
    (η₁ : T₁ →ₗ[ℝ] ℝ) (η₂ : T₂ →ₗ[ℝ] ℝ)
    (hF : InvPolySpec.HasVerticalFrequency X₁ η₁ F)
    (hΘ : InvMultidegreeDataSpec.HasVectorVerticalFrequency η₂ Θ)
    (f₁ : J.G →* N₁.G) (f₂ : J.G →* N₂.G)
    (h₁ : Y.lattice ≤ X₁.lattice.comap f₁) (h₂ : Y.lattice ≤ X₂.lattice.comap f₂)
    (hz : ∀ z ∈ lastBracketSpace Y.toFilteredLieGroup l,
      ∃ (z₁ : T₁) (z₂ : T₂),
        f₁ (J.exp z) = N₁.exp z₁ ∧ f₂ (J.exp z) = N₂.exp z₂ ∧ η₁ z₁ = η₂ z₂)
    (j : Fin m),
    let f := fun x : Y.Quotient => F (quotientMap f₁ h₁ x) * conjugate (Θ (quotientMap f₂ h₂ x) j)
    ∀ z ∈ lastBracketSpace Y.toFilteredLieGroup l, ∀ x : Y.Quotient, f (J.exp z • x) = f x

def descendInvariantStatement : Prop :=
  ∀ (t c : ℕ), ∃ C : ℕ, ∀ (A : ℝ), 2 ≤ A →
    ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ) (X : FilteredNilmanifold N t)
      (B : AdaptedIntegralBasis X d) (l : ℕ) (p : X.AdaptedPolynomial) (f : X.Quotient → ℂ),
      0 < l → ControlledCount A c d → B.structureConstantsHeightAtMost (Q A c) →
      ControlledObservable B A c f →
      (∀ z ∈ lastBracketSpace X.toFilteredLieGroup l, ∀ x : X.Quotient,
        f (N.exp z • x) = f x) →
      ∃ R : InvRankDataSpec.Nilsequence.{u,v} t, R.IsControlled A C ∧
        RankAtMost R.manifold.toFilteredLieGroup (l - 1) ∧
        ∀ n : ℝ, R.observable (QuotientGroup.mk (R.trajectory.eval R.manifold n)) =
          f (QuotientGroup.mk (p.eval X n))

/-- Multiplication by the conjugate of a single component preserves controlledness
uniformly in the size of the vector and the choice of component. -/
def controlledObservable_mul_conj_coordinateStatement : Prop :=
  ∀ c : ℕ, ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ {J : NilpotentLieGroup.{u,v}} {t e m : ℕ} {Y : FilteredNilmanifold J t}
      (B : AdaptedIntegralBasis Y e) (F : Y.Quotient → ℂ)
      (Θ : Y.Quotient → EuclideanSpace ℂ (Fin m)),
      ControlledObservable B A c F → ControlledObservable B A c Θ →
      ∀ j : Fin m, ControlledObservable B A C (fun x => F x * conjugate (Θ x j))

/-- Given a controlled realization of the weighted paired algebra, lift the
two trajectories, pull back their tests and divide by the last bracket space.
The exact generated layers give both access to the paired coefficients and
the upper bound on the image of the top bracket space. -/
def rankReduction_fromPairedModelStatement : Prop :=
  ∀ t c : ℕ, ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ} (X : FilteredNilmanifold N t)
      (B₁ : AdaptedIntegralBasis X d)
      {D : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases D} {q : ℕ}
      (G : GridModel b q (squareZeroSupport : Set _))
      (hD : UsesOriginalLayers X.toFilteredLieGroup D)
      (s : ∀ i : Fin (t + 1), CoefficientSpace X.toFilteredLieGroup i →ₗ[ℝ]
        lieLayerSpace X.toFilteredLieGroup i)
      (W L P : ∀ i, Submodule ℝ (CoefficientSpace X.toFilteredLieGroup i))
      (l : ℕ) (η : lastBracketSpace X.toFilteredLieGroup l →ₗ[ℝ] ℝ)
      (ηplus : N.Algebra →ₗ[ℝ] ℝ)
      (ξ : lieLayerSpace G.space.toFilteredLieGroup t →ₗ[ℝ] ℝ),
      0 < l → RankAtMost X.toFilteredLieGroup l →
      (∀ z : lastBracketSpace X.toFilteredLieGroup l, ηplus (z : N.Algebra) = η z) →
      (∀ z : lieLayerSpace G.space.toFilteredLieGroup t,
        ξ z = ηplus (evaluate D (gridModelCoordinates G (z : G.group.Algebra)))) →
      (∀ i, L i ≤ W i) → (∀ i, P i ≤ W i) →
      PetalCondition X.toFilteredLieGroup η W L P →
      ControlledModel B₁ A c → ControlledModel G.basis A c →
      ∀ {J : NilpotentLieGroup.{u,v}} {e : ℕ} (Y : FilteredNilmanifold J t)
        (B : AdaptedIntegralBasis Y e)
        (φ : J.Algebra →ₗ⁅ℝ⁆ (N.Algebra × G.group.Algebra))
        (f₁ : J.G →* N.G) (f₂ : J.G →* G.group.G)
        (h₁ : Y.lattice ≤ X.lattice.comap f₁) (h₂ : Y.lattice ≤ G.space.lattice.comap f₂),
        ControlledModel B A c → Function.Injective φ →
        (∀ z, f₁ (J.exp z) = N.exp (φ z).1) →
        (∀ z, f₂ (J.exp z) = G.group.exp (φ z).2) →
        (∀ i, 0 < i → (lieLayerSpace Y.toFilteredLieGroup i).map φ.toLinearMap =
          generatedBracketSpan (pairedGenerators G hD s W L P) 1 i) →
        (∀ j k, RationalEntryHeightAtMost (B₁.basis.repr (φ (B.basis j)).1 k) (Q A c)) →
        (∀ j k, RationalEntryHeightAtMost (G.basis.basis.repr (φ (B.basis j)).2 k) (Q A c)) →
        ∀ (u₀ : X.AdaptedPolynomial) (v₀ : G.space.AdaptedPolynomial)
          {m : ℕ} (F : X.Quotient → ℂ) (Θ : G.space.Quotient → EuclideanSpace ℂ (Fin m)),
          u₀.eval X 0 = 1 → v₀.eval G.space 0 = 1 →
          (∀ i : Fin (t + 1), 0 < i.val →
            (u₀.coefficient i, v₀.coefficient i) ∈
              generatedBracketSpan (pairedGenerators G hD s W L P) 1 i) →
          InvPolySpec.HasVerticalFrequency X η F → HasVectorVerticalFrequency ξ Θ →
          ControlledObservable B₁ A c F → ControlledVectorObservable G.basis A c Θ →
          ∀ j : Fin m, ∃ R : InvRankDataSpec.Nilsequence.{u,v} t, R.IsControlled A C ∧
            RankAtMost R.manifold.toFilteredLieGroup (l - 1) ∧
            ∀ n : ℝ, R.observable (QuotientGroup.mk (R.trajectory.eval R.manifold n)) =
              F (QuotientGroup.mk (u₀.eval X n)) *
                conjugate (Θ (QuotientGroup.mk (v₀.eval G.space n)) j)

end

end LocalUniformity.InvTagModelDescentSpec
