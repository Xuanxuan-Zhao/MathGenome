import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Strata

namespace Specs.JointGeometry.GEO13_C05_05

open GEO13_OMin GEO13_Strata

universe v w

/-- Any finite family of definable sets admits a compatible finite Whitney
stratification of real coordinate space, of any positive finite order. -/
def compatibleWhitneyStratificationStatement : Prop :=
  ∀ (E : Expansion.{0,v,w} ℝ), IsOMinimal E →
    ∀ {n p : ℕ}, 0 < p → ∀ A : Finset (Set (Fin n → ℝ)),
      (∀ S ∈ A, Definable E S) →
      ∃ (parts : Finset (Set (Fin n → ℝ))) (dim : Set (Fin n → ℝ) → ℕ),
        IsWhitneyStratification E p parts dim ∧
        ∀ S ∈ A, StratificationCompatible parts S

end Specs.JointGeometry.GEO13_C05_05
