import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09e2
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.D01_09d1
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalEvenSystem
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.TwoBranches
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.InternalStages

open JointFoundations.FND02 JointFoundations.FND02.Core
namespace PC2D1.FND06.D01_09e4
open TypeRecords LiftData ResponseTree D01_09e1 Homogeneity InternalIteration
  InternalEvenSystem
universe u

namespace Expected

def internalProjection : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M)
    (H : {C // Hierarchy W C}) (T L L₁ R Γ : M),
    assumptions W P A → Defined W H → listing W P T →
    indiscernibles W P H L L₁ → construction W P H T L L₁ R Γ →
    ∀ D, (∀ a, W.r a D ↔ inV W a P.δ) →
      ∀ x, projects W.r P.ω P.X D R x ↔ inB W P A x

def internalHomogeneous : Prop :=
  ∀ {M : Type u} [Nonempty M] (W : World M) (P : Data M) (A : M)
    (H : {C // Hierarchy W C}) (T L L₁ R Γ : M),
    assumptions W P A → Defined W H → listing W P T →
    indiscernibles W P H L L₁ → construction W P H T L L₁ R Γ →
    ∀ D, (∀ a, W.r a D ↔ inV W a P.δ) →
      (∃ e, Bijection W D P.δ e) ∧
      ∀ e, Bijection W D P.δ e → ∃ U, Renamed W e R U ∧
        (∀ x, projects W.r P.ω P.X P.δ U x ↔ projects W.r P.ω P.X D R x) ∧
        modelHomogeneous W.r P.ω P.X P.δ U P.χ ∧
        homogeneous W.r P.ω P.X P.δ U P.χ ∧
        ∃ μ, filterData W.r P.ω P.X D R P.χ μ ∧
          ∀ x, projects W.r P.ω P.X D R x → simultaneous W.r P.ω D μ x

/-- In the interpreting universe, the finite stages are transitive classes
and the bad limit has a descending sequence coded in that universe. -/
def internalExample : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), SetTheory.models E Core.ZFC →
    ∀ δ, Woodin.IsWoodin E δ → ∃ o t B C, Omega.leastInductive E o ∧
      OmegaTree E o t ∧ InternalStages.Result E o t o ∧
      Cofinal E o t B ∧ Bad E o t B ∧ Cofinal E o t C ∧ ¬ Bad E o t C ∧ B ≠ C

def externalExample : Prop :=
  ∀ δ, Woodin.IsWoodin D01_09b1.V.{u}.r δ →
    ∃ U : Iteration.OmegaTree.{u+1}, U.Nice ∧ U.Marked ∧ U.M 0 = D01_09b1.V.{u} ∧
      (∀ n, WellFounded (U.M n).r) ∧
      ∃ (p q : Iteration.Branch U) (hp : PadCompression.Laws p) (hq : PadCompression.Laws q),
        ¬ WellFounded (PadCompression.diagram p hp).edge ∧
        WellFounded (PadCompression.diagram q hq).edge ∧ p ≠ q

end Expected
end PC2D1.FND06.D01_09e4
