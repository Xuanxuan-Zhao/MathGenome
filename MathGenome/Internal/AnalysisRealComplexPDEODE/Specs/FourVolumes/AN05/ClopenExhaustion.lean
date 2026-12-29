import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_POLYHEDRON
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Branches

open Filter Topology
namespace FourVolumes.AN05.ClopenExhaustion

/-- The compact exhaustion and its split at the preceding polydisc level. -/
def existenceType : Prop :=
  ∀ {X : TopCat.{0}} (A : ComplexSpace X), IsStein A →
    ∀ {n : ℕ}, DimensionLE A n → ∀ F : Fin n → GlobalHolomorphic A,
    let B := fun r : ℝ => {x : X | ‖tupleValue A F x‖ ≤ r}
    (∀ r : ℝ, 0 < r → ∀ x ∈ B r, IsCompact (connectedComponentIn (B r) x)) →
    ∃ (R : ℕ → ℝ) (H : ℕ → Set X),
      (∀ j, 0 < R j) ∧ StrictMono R ∧ Tendsto R atTop atTop ∧
      (⋃ j, interior (H j)) = Set.univ ∧
      ∀ j, IsCompact (H j) ∧ H j = A.holomorphicHull (H j) ∧
        H j ⊆ interior (H (j+1)) ∧ H j ⊆ B (R j) ∧
        IsClopen {x : B (R j) | x.val ∈ H j} ∧
        let D := H (j+1) ∩ B (R j)
        let G := D \ H j
        IsCompact D ∧ D = A.holomorphicHull D ∧
          IsCompact G ∧ Disjoint (H j) G ∧ D = H j ∪ G

end FourVolumes.AN05.ClopenExhaustion
