import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvRankData
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Grids

open scoped BigOperators

namespace LocalUniformity.InvRankAlgebraSpec

noncomputable section

universe u v

open InvRankDataSpec.Filtration

variable {G : NilpotentLieGroup.{u,v}} {t : ℕ}

/-- A bracket word with a positive filtration weight and a vector at each leaf. -/
abbrev WeightedWord (G : NilpotentLieGroup) :=
  LieAlgebrasAndRepresentations.NilpotentBCH.Word (ℕ × G.Algebra)

def WeightedWord.weight (w : WeightedWord G) : ℕ :=
  match w with
  | .letter a => a.1
  | .bracket p q => WeightedWord.weight p + WeightedWord.weight q

def WeightedWord.Admissible (F : FilteredLieGroup G t) (w : WeightedWord G) : Prop :=
  match w with
  | .letter a => 0 < a.1 ∧ a.2 ∈ lieLayerSpace F a.1
  | .bracket p q => WeightedWord.Admissible F p ∧ WeightedWord.Admissible F q

def layerStatement : Prop :=
  ∀ (G : NilpotentLieGroup.{u,v}) (t : ℕ) (F : FilteredLieGroup G t) (i : ℕ),
    (lieLayerSpace F i : Set G.Algebra) = F.lieLayer i

def lastSpacesStatement : Prop :=
  ∀ (G : NilpotentLieGroup.{u,v}) (t : ℕ) (F : FilteredLieGroup G t),
    lastBracketSpace F 1 = lieLayerSpace F t ∧
    lastBracketSpace F (t + 1) = ⊥ ∧
    ∀ l, 0 < l → lastBracketSpace F (l + 1) ≤ lastBracketSpace F l ∧
      lastBracketSpace F l ≤ lieLayerSpace F t ∧
      ∀ Z ∈ lastBracketSpace F l, ∀ X : G.Algebra, ⁅Z, X⁆ = 0

/-- The span allowing every binary bracketing agrees with the left-nested span. -/
def allBracketingsStatement : Prop :=
  ∀ (G : NilpotentLieGroup.{u,v}) (t : ℕ) (F : FilteredLieGroup G t) (l : ℕ),
    Submodule.span ℝ {Z : G.Algebra | ∃ w : WeightedWord G,
      w.Admissible F ∧ w.length = l ∧ w.weight = t ∧
      Z = w.eval (k := ℝ) Prod.snd} = lastBracketSpace F l

def bracketDescentStatement : Prop :=
  ∀ (G : NilpotentLieGroup.{u,v}) (t : ℕ) (F : FilteredLieGroup G t)
    (l : ℕ), 0 < l → RankAtMost F l →
    ∀ (w : Fin l → ℕ), (∀ j, 0 < w j) → ∑ j, w j = t →
    ∃ b : (∀ j, CoefficientSpace F (w j)) → G.Algebra,
      ∀ X : ∀ j, lieLayerSpace F (w j),
        b (fun j => coefficientProjection F (w j) (X j)) =
          (InvPolySpec.leftNestedBracket G l (fun j => (X j : G.Algebra)) : G.Algebra)

def coefficientProductStatement : Prop :=
  ∀ (G : NilpotentLieGroup.{u,v}) (t : ℕ) (F : FilteredLieGroup G t)
    (p q : F.AdaptedPolynomial),
    ∃ r : F.AdaptedPolynomial,
      (∀ n : ℝ, r.eval n = p.eval n * q.eval n) ∧
      ∀ i, projectedCoefficient r i = projectedCoefficient p i + projectedCoefficient q i

def coefficientShiftStatement : Prop :=
  ∀ (G : NilpotentLieGroup.{u,v}) (t : ℕ) (F : FilteredLieGroup G t)
    (p : F.AdaptedPolynomial) (x : ℝ),
    ∃ r : F.AdaptedPolynomial,
      (∀ n : ℝ, r.eval n = p.eval (n + x)) ∧
      ∀ i, projectedCoefficient r i = projectedCoefficient p i

/-- The bound has fixed depth in the model budget of Appendix A. -/
def rationalBracketSpacesStatement : Prop :=
  ∀ t : ℕ, ∃ C : ℕ, ∀ (G : NilpotentLieGroup.{u,v}) (d M : ℕ)
    (X : FilteredNilmanifold G t) (B : AdaptedIntegralBasis X d),
    1 ≤ M → B.structureConstantsHeightAtMost M →
    (∀ l, ∃ U : Subgroup G.G, B.subgroupHeightAtMost U (GridsSpec.budget d M C) ∧
       (U : Set G.G) = G.exp '' (lastBracketSpace X.toFilteredLieGroup l : Set G.Algebra)) ∧
    (∀ i, ∃ (e : ℕ) (a : Module.Basis (Fin e) ℝ (weightBracketSpace X.toFilteredLieGroup i)),
      ∀ j h, RationalEntryHeightAtMost (B.basis.repr (a j : G.Algebra) h)
        (GridsSpec.budget d M C))

def quotientStatement : Prop :=
  ∀ t : ℕ, ∃ C : ℕ, ∀ (G : NilpotentLieGroup.{u,v}) (d M : ℕ)
    (X : FilteredNilmanifold G t) (B : AdaptedIntegralBasis X d) (l : ℕ),
    1 ≤ M → B.structureConstantsHeightAtMost M → 0 < l →
    ∃ (P : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold P t)
      (e : ℕ) (E : AdaptedIntegralBasis Y e) (π : G.G →* P.G)
      (L : G.Algebra →ₗ⁅ℝ⁆ P.Algebra),
      e ≤ d ∧ E.structureConstantsHeightAtMost (GridsSpec.budget d M C) ∧
      Continuous π ∧ IsOpenMap π ∧ Function.Surjective π ∧
      (π.ker : Set G.G) = G.exp '' (lastBracketSpace X.toFilteredLieGroup l : Set G.Algebra) ∧
      (∀ Z, π (G.exp Z) = P.exp (L Z)) ∧
      X.lattice.map π = Y.lattice ∧ (∀ i, (X.layer i).map π = Y.layer i) ∧
      RankAtMost Y.toFilteredLieGroup (l - 1) ∧
      (∀ p : X.AdaptedPolynomial, ∃ q : Y.AdaptedPolynomial,
        ∀ n : ℝ, q.eval Y n = π (p.eval X n)) ∧
      ∀ f : X.Quotient → ℂ, B.LipschitzObservable f →
        (∀ Z ∈ lastBracketSpace X.toFilteredLieGroup l, ∀ x : X.Quotient,
          f (G.exp Z • x) = f x) →
        ∃ g : Y.Quotient → ℂ, E.LipschitzObservable g ∧
          (∀ a : G.G, g (QuotientGroup.mk (π a)) = f (QuotientGroup.mk a)) ∧
          (⨆ y, ‖g y‖) = (⨆ x, ‖f x‖) ∧
          E.lipschitzNorm g ≤ (GridsSpec.budget d M C : ℝ) * B.lipschitzNorm f

end

end LocalUniformity.InvRankAlgebraSpec
