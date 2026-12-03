import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

universe u

namespace KTheoryFoundations.HomologyFibrationContractibleBaseSpec

open TopologyModelSpec

/-- The map of preimages induced by a simplex operator over the base. -/
def simplexPreimageMap {E B : SSet.{u}} (p : E ⟶ B) {m n : SimplexCategory}
    (a : m ⟶ n) (σ : SSet.stdSimplex.obj n ⟶ B) :
    pullback p (SSet.stdSimplex.map a ≫ σ) ⟶ pullback p σ :=
  pullback.map _ _ _ _ (𝟙 E) (SSet.stdSimplex.map a) (𝟙 B) (by simp) (by simp)

def HasHomologyTransport {E B : SSet.{u}} (p : E ⟶ B) : Prop :=
  ∀ {m n : SimplexCategory} (a : m ⟶ n) (σ : SSet.stdSimplex.obj n ⟶ B) (q : ℕ),
    IsIso ((normalizedIntegralHomology q).map (simplexPreimageMap p a σ))

/-- The canonical map to the one-point space is a weak homotopy equivalence. -/
def IsWeaklyContractible (B : SSet.{u}) : Prop :=
  IsWeakEquivalence
    (ContinuousMap.const (realization.obj B) (PUnit.unit : PUnit.{u + 1}))

/-- Over a weakly contractible base, the canonical map from a vertex
preimage to the total simplicial set induces an integral homology isomorphism. -/
def vertexPreimageHomology : Prop :=
  ∀ {E B : SSet.{u}} (p : E ⟶ B), HasHomologyTransport p → IsWeaklyContractible B →
    ∀ (b : (Δ[0] : SSet.{u}) ⟶ B) (q : ℕ),
      IsIso ((normalizedIntegralHomology q).map (pullback.fst p b))

/-- The simplex preimage condition is preserved by arbitrary base change. -/
def homologyTransportBaseChange : Prop :=
  ∀ {E B A : SSet.{u}} (p : E ⟶ B) (f : A ⟶ B),
    HasHomologyTransport p → HasHomologyTransport (pullback.snd p f)

end KTheoryFoundations.HomologyFibrationContractibleBaseSpec
