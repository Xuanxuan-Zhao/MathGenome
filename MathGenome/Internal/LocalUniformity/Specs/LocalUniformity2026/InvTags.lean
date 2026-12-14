import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Graded
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvRankAlgebra
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvUnit
import Mathlib.Algebra.Order.Floor.Ring

open scoped BigOperators

namespace LocalUniformity.InvTagsSpec

open Classical GradedSpec InvMultidegreeDataSpec InvSizeSpec InvRankDataSpec.Filtration
open InvExtensionSpec InvUnitSpec

noncomputable section

universe u v

/-- The two components of degree i have indices (i,0) and (i-1,1).
Adding indices multiplies the tags, with every product of two second tags omitted. -/
def squareZeroSupport : LowerSet (Fin 2 → ℕ) where
  carrier := {a | a 1 ≤ 1}
  lower' := fun _ _ hab hb => (hab 1).trans hb

def UsesOriginalLayers {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    (F : FilteredLieGroup N t) (L : Filtration N (totalDegreeSet 2 t)) : Prop :=
  ∀ α ∈ (totalDegreeSet 2 t).indices, L.layer α = lieLayerSpace F (InvPolySpec.totalDegree α)

def tagDegree {t : ℕ} (a : Tag (totalDegreeSet 2 t)) : Fin (t + 1) :=
  ⟨InvPolySpec.totalDegree (index a),
    Nat.lt_succ_of_le ((totalDegreeSet 2 t).totalDegree_le _ a.property.1)⟩

/-- A basis vector of one retained component, extended by zero at every other tag. -/
def componentBasisVector {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    {L : Filtration N (totalDegreeSet 2 t)} (b : ComponentBases L)
    (a : Tag (totalDegreeSet 2 t)) (ha : index a ∈ squareZeroSupport)
    (i : Fin (b.dim a)) : supported L (squareZeroSupport : Set _) := by
  classical
  refine ⟨Pi.single a (b.basis a i), ?_⟩
  change project L (squareZeroSupport : Set _)ᶜ (Pi.single a (b.basis a i)) = 0
  funext a'
  by_cases h : a' = a
  · subst a'
    simp [project, ha]
  · by_cases ha' : index a' ∈ squareZeroSupport
    · simp [project, ha']
    · simp [project, ha', Pi.single_eq_of_ne h]

/-- Heights of the tagged component vectors in the realized model's integral basis. -/
def ControlledComponentCoordinates {N : NilpotentLieGroup.{u,v}} {t : ℕ}
    {L : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases L} {q : ℕ}
    (G : GridModel b q (squareZeroSupport : Set _)) (A : ℝ) (C : ℕ) : Prop :=
  ∀ (a : Tag (totalDegreeSet 2 t)) (ha : index a ∈ squareZeroSupport)
    (i : Fin (b.dim a)) (j : Fin G.dim),
    RationalEntryHeightAtMost
      (G.basis.basis.repr (G.coordinates (componentBasisVector b a ha i)) j) (Q A C)

/-- A rational real linear section of each coefficient projection, expressed in
a rational coordinate basis of the quotient and the ambient integral basis. -/
structure CoefficientLifts {N : NilpotentLieGroup.{u,v}} {t d : ℕ}
    {M : FilteredNilmanifold N t} (B : AdaptedIntegralBasis M d) (A : ℝ) (c : ℕ) where
  lift : ∀ i : Fin (t + 1), CoefficientSpace M.toFilteredLieGroup i →ₗ[ℝ]
    lieLayerSpace M.toFilteredLieGroup i
  rightInverse : ∀ i, Function.RightInverse (lift i) (coefficientProjection M.toFilteredLieGroup i)
  rational : ∀ i : Fin (t + 1), 0 < i.val → ∃ (e : ℕ)
    (a : Module.Basis (Fin e) ℝ (CoefficientSpace M.toFilteredLieGroup i)),
      ControlledCount A c e ∧ ∀ j k,
      RationalEntryHeightAtMost (B.basis.repr (lift i (a j) : N.Algebra) k) (Q A c)

def modelStatement : Prop :=
  ∀ t c : ℕ, ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ) (M : FilteredNilmanifold N t)
      (B : AdaptedIntegralBasis M d) (l : ℕ)
      (η : lastBracketSpace M.toFilteredLieGroup l →ₗ[ℝ] ℝ),
      0 < t → 0 < l → RankAtMost M.toFilteredLieGroup l → ControlledModel B A c →
      InvPolySpec.IntegralFrequency M η →
      (∃ (e : ℕ) (a : Module.Basis (Fin e) ℝ (lastBracketSpace M.toFilteredLieGroup l)),
        ControlledCentralBasis B A c a ∧ ∀ j, |η (a j)| ≤ Q A c) →
      ∃ (ηplus : N.Algebra →ₗ[ℝ] ℝ)
        (L : Filtration N (totalDegreeSet 2 t)) (b : ComponentBases L) (q : ℕ)
        (G : GridModel b q (squareZeroSupport : Set _))
        (ξ : lieLayerSpace G.space.toFilteredLieGroup t →ₗ[ℝ] ℝ)
        (m : ℕ) (Θ : G.space.Quotient → EuclideanSpace ℂ (Fin m)),
        (∀ Z : lastBracketSpace M.toFilteredLieGroup l, ηplus (Z : N.Algebra) = η Z) ∧
        (∀ j, RationalEntryHeightAtMost (ηplus (B.basis j)) (Q A C)) ∧
        UsesOriginalLayers M.toFilteredLieGroup L ∧ IsControlledBasis b B A C ∧
        0 < q ∧ (q : ℝ) ≤ Q A C ∧ ControlledModel G.basis A C ∧
        (∀ Z : lieLayerSpace G.space.toFilteredLieGroup t, ξ Z = ηplus (GradedSpec.evaluate L (G.coordinates.symm (Z : G.group.Algebra)))) ∧
        InvPolySpec.IntegralFrequency G.space ξ ∧
        ControlledVectorObservable G.basis A C Θ ∧ IsUnitVectorObservable Θ ∧
        HasVectorVerticalFrequency ξ Θ

/-- The same model construction also controls the component basis in the coordinates
used to bound its observable and the rational subgroups of its powers. -/
def modelWithCoordinateBoundsStatement : Prop :=
  ∀ t c : ℕ, ∃ C : ℕ, ∀ A : ℝ, 2 ≤ A →
    ∀ (N : NilpotentLieGroup.{u,v}) (d : ℕ) (M : FilteredNilmanifold N t)
      (B : AdaptedIntegralBasis M d) (l : ℕ)
      (η : lastBracketSpace M.toFilteredLieGroup l →ₗ[ℝ] ℝ),
      0 < t → 0 < l → RankAtMost M.toFilteredLieGroup l → ControlledModel B A c →
      InvPolySpec.IntegralFrequency M η →
      (∃ (e : ℕ) (a : Module.Basis (Fin e) ℝ (lastBracketSpace M.toFilteredLieGroup l)),
        ControlledCentralBasis B A c a ∧ ∀ j, |η (a j)| ≤ Q A c) →
      ∃ (ηplus : N.Algebra →ₗ[ℝ] ℝ)
        (L : Filtration N (totalDegreeSet 2 t)) (b : ComponentBases L) (q : ℕ)
        (G : GridModel b q (squareZeroSupport : Set _))
        (ξ : lieLayerSpace G.space.toFilteredLieGroup t →ₗ[ℝ] ℝ)
        (m : ℕ) (Θ : G.space.Quotient → EuclideanSpace ℂ (Fin m)),
        (∀ Z : lastBracketSpace M.toFilteredLieGroup l, ηplus (Z : N.Algebra) = η Z) ∧
        (∀ j, RationalEntryHeightAtMost (ηplus (B.basis j)) (Q A C)) ∧
        UsesOriginalLayers M.toFilteredLieGroup L ∧ IsControlledBasis b B A C ∧
        0 < q ∧ (q : ℝ) ≤ Q A C ∧ ControlledModel G.basis A C ∧
        (∀ Z : lieLayerSpace G.space.toFilteredLieGroup t, ξ Z = ηplus (GradedSpec.evaluate L (G.coordinates.symm (Z : G.group.Algebra)))) ∧
        InvPolySpec.IntegralFrequency G.space ξ ∧
        ControlledVectorObservable G.basis A C Θ ∧ IsUnitVectorObservable Θ ∧
        HasVectorVerticalFrequency ξ Θ ∧ ControlledComponentCoordinates G A C

/-- The adapted polynomial uses the displayed lifts and real fractional parts,
with the same group and lattice for every choice of coefficients and shift. -/
def trajectoryStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {t d : ℕ} {M : FilteredNilmanifold N t}
    {B : AdaptedIntegralBasis M d} {A : ℝ} {c : ℕ}
    (s : CoefficientLifts B A c)
    {L : Filtration N (totalDegreeSet 2 t)} {b : ComponentBases L} {q : ℕ}
    (G : GridModel b q (squareZeroSupport : Set _)),
    UsesOriginalLayers M.toFilteredLieGroup L →
    ∀ (m : ℕ), ControlledCount A c m →
      ∀ (constant : ∀ i : Fin (t + 1), CoefficientSpace M.toFilteredLieGroup i)
        (amplitude : ∀ i : Fin (t + 1), Fin m → CoefficientSpace M.toFilteredLieGroup i)
        (β : Fin m → ℝ) (h : ℤ),
      ∃ p : G.space.AdaptedPolynomial, p.eval G.space 0 = 1 ∧
        ∀ (n : ℝ) (a : Tag (totalDegreeSet 2 t)), index a ∈ squareZeroSupport →
          ((G.coordinates.symm (∑ i : Fin (t + 1), n ^ i.val • p.coefficient i) : Model L) a : N.Algebra) =
            n ^ (tagDegree a).val •
              (if index a 1 = 0 then (s.lift (tagDegree a) (constant (tagDegree a)) : N.Algebra)
               else ∑ j, Int.fract (β j * (h : ℝ)) •
                 (s.lift (tagDegree a) (amplitude (tagDegree a) j) : N.Algebra))

end

end LocalUniformity.InvTagsSpec
