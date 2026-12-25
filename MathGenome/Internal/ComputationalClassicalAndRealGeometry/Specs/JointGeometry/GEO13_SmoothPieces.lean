import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Strata
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cells

namespace Specs.JointGeometry.GEO13_SmoothPieces

open Set GEO13_OMin GEO13_Cells GEO13_Strata

universe v w

/-- Finitely many definable real functions are simultaneously smooth to any
prescribed finite order on a relatively dense definable open subset. -/
def denseSmoothOpenStatement : Prop :=
  ∀ (E : Expansion.{0,v,w} ℝ), IsOMinimal E →
    ∀ {d k p : ℕ} {U : Set (Fin d → ℝ)} (f : Fin k → (Fin d → ℝ) → ℝ),
      0 < p → IsOpen U → Definable E U →
      (∀ i, DefinableScalarMap E (fun x : U => f i x)) →
      ∃ V : Set (Fin d → ℝ), V ⊆ U ∧ IsOpen V ∧ Definable E V ∧
        U ⊆ closure V ∧ ∀ i, ContDiffOn ℝ (p : ℕ) (f i) V

/-- A finite family of definable subsets of real coordinate space has a
compatible finite partition of the ambient space into definable manifolds. -/
def compatibleSmoothPartitionStatement : Prop :=
  ∀ (E : Expansion.{0,v,w} ℝ), IsOMinimal E →
    ∀ {n p : ℕ}, 0 < p → ∀ A : Finset (Set (Fin n → ℝ)),
      (∀ S ∈ A, Definable E S) →
      ∃ parts : Finset (Set (Fin n → ℝ)),
        (∀ S ∈ parts, S.Nonempty ∧ ∃ d, IsDefinableManifold E p d S) ∧
        (∀ S ∈ parts, ∀ T ∈ parts, S ≠ T → Disjoint S T) ∧
        (⋃ S ∈ parts, S) = univ ∧
        ∀ S ∈ A, StratificationCompatible parts S

end Specs.JointGeometry.GEO13_SmoothPieces
