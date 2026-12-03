import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Covers

/-! SC04: trivial deck actions allow integral homology to detect weak equivalences. -/

noncomputable section

open CategoryTheory P202.Cellular P202Specs.Topology

universe u

namespace KTheoryFoundations.CoverHomologyComparisonSpec

open CoverSpec TopologyModelSpec

/-- Every deck transformation induces the identity on integral homology of the
path-model universal cover based at the indicated point. -/
def TrivialUniversalDeckAction {X : TopCat.{u}} (x : X) : Prop :=
  ∀ (d : deck (universalEndpoint x)) (n : ℤ),
    let E := TopCat.of (UniversalCover x)
    let D : E ⟶ E := TopCat.ofHom ⟨d.val, d.val.continuous⟩
    (integralHomology n).map D = 𝟙 ((integralHomology n).obj E)

/-- The homology and fundamental-group hypotheses concern the maps induced by
the given continuous map. The conclusion includes all basepoints and degrees. -/
def coverHomologyComparison : Prop :=
  ∀ (X Y : TopCat.{u}) [CWStructure X] [CWStructure Y] [ConnectedSpace X]
    [ConnectedSpace Y] (f : X ⟶ Y) (x : X),
    Function.Bijective (⟨f.hom, rfl⟩ : BasedMap x (f x)).induced →
    (∀ n : ℤ, IsIso ((integralHomology n).map f)) →
    TrivialUniversalDeckAction x →
    TrivialUniversalDeckAction (f x) →
    IsWeakEquivalence f.hom

end KTheoryFoundations.CoverHomologyComparisonSpec
