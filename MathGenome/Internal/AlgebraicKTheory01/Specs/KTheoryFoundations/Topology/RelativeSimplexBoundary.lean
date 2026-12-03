import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.RelativeDiskHomotopy
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CellStructures
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.SingularChains

/-! The signed ordered face relation in relative homotopy. -/

noncomputable section

open CategoryTheory
open P202.Cellular
open P202Specs.SingularChains

universe u

namespace KTheoryFoundations.RelativeSimplexBoundarySpec

open TopologyModelSpec RelativeDiskHomotopySpec

/-- The lifted geometric simplex and its full boundary. -/
def simplexPair (d : ℕ) : SpacePair.{u} :=
  ⟨TopCat.of (ULift.{u} (StandardSimplex d)),
    {z | z.down ∉ standardSimplexInterior d}⟩

/-- A family of pair charts fixed independently of the target pair and map. -/
abbrev ChartFamily :=
  ∀ n : ℕ, prismPair.{u} (n + 1) ≅ simplexPair.{u} (n + 2)

/-- The codimension-two skeleton, described by vanishing barycentric coordinates. -/
def InCodimTwoSkeleton {d : ℕ} (x : StandardSimplex d) : Prop :=
  ∃ j k : Fin (d + 1), j ≠ k ∧ x.weights j = 0 ∧ x.weights k = 0

/-- Restrict to the ordered face omitting vertex `i`. -/
def facetMap {n : ℕ} {P : SpacePair.{u}}
    (σ : C(StandardSimplex (n + 3), P.space))
    (hσ : ∀ x, InCodimTwoSkeleton x → σ x ∈ P.subspace)
    (i : Fin (n + 4)) : simplexPair.{u} (n + 2) ⟶ P where
  map := TopCat.ofHom ((σ.comp (faceInclusion i)).comp ⟨ULift.down, Homeomorph.ulift.continuous⟩)
  mapsTo := by
    intro z hz
    change ¬ ∀ k, 0 < z.down.weights k at hz
    push Not at hz
    obtain ⟨k, hk⟩ := hz
    apply hσ
    refine ⟨i, i.succAbove k, (Fin.succAbove_ne i k).symm, ?_, ?_⟩
    · rw [P202.SingularChains.faceInclusion_weights]
      exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
    · change (faceInclusion i z.down).weights (i.succAbove k) = 0
      rw [P202.SingularChains.faceInclusion_weights,
        Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective]
      exact le_antisymm hk (z.down.nonneg k)

/-- The alternating face relation for a given family of charts. The list uses
the increasing order of the omitted vertices in the singular boundary. -/
def BoundaryRelation (chart : ChartFamily.{u}) : Prop :=
  ∀ {n : ℕ} {P : SpacePair.{u}} [SimplyConnectedSpace P.sub] (a : P.sub)
    (σ : C(StandardSimplex (n + 3), P.space))
    (hσ : ∀ x, InCodimTwoSkeleton x → σ x ∈ P.subspace)
    (q : Fin (n + 4) → RelativePi n a),
    (∀ i, Represents ((chart n).hom ≫ facetMap σ hσ i) (q i)) →
      (List.ofFn fun i : Fin (n + 4) ↦ if Even i.val then q i else (q i)⁻¹).prod = 1

def relativeSimplexBoundary : Prop :=
  ∃ chart : ChartFamily.{u}, BoundaryRelation chart

end KTheoryFoundations.RelativeSimplexBoundarySpec
