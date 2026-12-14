import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Basis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Defs

open MeasureTheory Set

namespace LocalUniformity.HaarBoxSpec

noncomputable section

universe u v

/-- Lebesgue measure in a specified system of exponential coordinates. -/
def logLebesgue {G : Type v} [MeasurableSpace G] {d : ℕ}
    (expChart : (Fin d → ℝ) → G) : Measure G :=
  Measure.map expChart volume

/-- The image of the half-open unit box in ordered exponential coordinates. -/
def unitRegion {G : Type v} {d : ℕ} (orderedChartInv : (Fin d → ℝ) → G) : Set G :=
  orderedChartInv '' Set.pi Set.univ (fun _ => Ico (0 : ℝ) 1)

/-- The normalized pushforward of the measure on a fundamental region. -/
def quotientProbability {G : Type v} [Group G] [MeasurableSpace G] (Γ : Subgroup G)
    [MeasurableSpace (G ⧸ Γ)] (μ : Measure G) (region : Set G) : Measure (G ⧸ Γ) :=
  (μ region)⁻¹ • Measure.map (QuotientGroup.mk : G → G ⧸ Γ) (μ.restrict region)

def logLebesgueType := type_of% @logLebesgue.{v}
def unitRegionType := type_of% @unitRegion.{v}
def quotientProbabilityType := type_of% @quotientProbability.{v}

def IsInvariantProbability {G : Type v} [Group G] (Γ : Subgroup G)
    [MeasurableSpace (G ⧸ Γ)] (ν : Measure (G ⧸ Γ)) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ g : G, Measure.map (fun x => g • x) ν = ν

def HasUniqueRepresentatives {G : Type v} [Group G] (Γ : Subgroup G)
    (region : Set G) : Prop :=
  ∀ q : G ⧸ Γ, ∃! x : G, x ∈ region ∧ (QuotientGroup.mk x : G ⧸ Γ) = q

def HaarBoxLaws {G : Type v} [Group G] [TopologicalSpace G] (Γ : Subgroup G)
    {d : ℕ} (expChart orderedChartInv : (Fin d → ℝ) → G) : Prop :=
  letI : MeasurableSpace G := borel G
  letI : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
  let μ := logLebesgue expChart
  let region := unitRegion orderedChartInv
  let ν := quotientProbability Γ μ region
  Measure.IsMulLeftInvariant μ ∧ Measure.IsMulRightInvariant μ ∧
    MeasurableSet region ∧ HasUniqueRepresentatives Γ region ∧
    μ region = 1 ∧ IsInvariantProbability Γ ν ∧
    (∀ ν', IsInvariantProbability Γ ν' → ν' = ν)

/-- The ordered unit box meets each right lattice coset exactly once. -/
def uniqueRepresentativesStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d),
    HasUniqueRepresentatives M.lattice (unitRegion (orderedExponential fun j => B.basis j))

/-- In the ambient group, the specified logarithmic and ordered coordinates are
those of the given adapted integral basis. -/
def adaptedHaarBoxStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d),
    HaarBoxLaws M.lattice
      (fun t => N.exp (B.basis.equivFun.symm t))
      (orderedExponential fun j => B.basis j)

/-- A continuous lattice-preserving group automorphism preserves the unique
invariant probability on right lattice cosets. This applies to conjugation
in the ambient group and to its restriction to a subgroup it normalizes. -/
def automorphismInvarianceStatement : Prop :=
  ∀ {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (Γ : Subgroup G) (a : G ≃* G), Continuous a → (∀ x, a x ∈ Γ ↔ x ∈ Γ) →
    letI : MeasurableSpace (G ⧸ Γ) := borel (G ⧸ Γ)
    ∀ ν : Measure (G ⧸ Γ),
      IsInvariantProbability Γ ν →
      (∀ ν', IsInvariantProbability Γ ν' → ν' = ν) →
      ∃ f : (G ⧸ Γ) → G ⧸ Γ,
        Continuous f ∧
        (∀ x : G, f (QuotientGroup.mk x) = QuotientGroup.mk (a x)) ∧
        MeasurePreserving f ν ν

/-- Logarithmic and ordered coordinates on a rational subgroup use its own
Lie algebra and its actual intersection lattice. -/
def rationalSubgroupHaarBoxStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k : ℕ} (M : FilteredNilmanifold N k)
    (H : Subgroup N.G), IsRationalSubgroup M.lattice H →
    ∃ (S : LieSubalgebra ℝ N.Algebra) (d : ℕ)
      (Y : Module.Basis (Fin d) ℝ S)
      (e E : (Fin d → ℝ) ≃ₜ H),
      (S : Set N.Algebra) = N.exp ⁻¹' (H : Set N.G) ∧
      (∀ t, (e t : N.G) = N.exp (Y.equivFun.symm t : S)) ∧
      (∀ t, (E t : N.G) = orderedExponential (fun j => (Y j : N.Algebra)) t) ∧
      Set.range (fun z : Fin d → ℤ => E (fun j => (z j : ℝ))) =
        (M.lattice.subgroupOf H : Set H) ∧
      HaarBoxLaws (M.lattice.subgroupOf H) e E

end

end LocalUniformity.HaarBoxSpec
