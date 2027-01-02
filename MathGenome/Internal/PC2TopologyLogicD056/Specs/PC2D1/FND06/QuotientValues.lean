import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.BorelForcing
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ForceTruth

universe u
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic PC2D1.FND06.BorelForcing
namespace PC2D1.FND06.QuotientValues

variable {M : Type u} [Nonempty M] (E : M → M → Prop) (B : Data M)
  (P R top U : M) (N : Names.Codes) (C : Atomic.Codes)

/-- Atomic forcing of membership of the check name of b in U. -/
def InFilter (s b : M) :=
  ∃ x, Names.check E N top b x ∧ Atomic.test E C.member P R x U s

/-- The forcing clauses on the ground elements of the quotient. Existential
witnesses in ground sets need only be decided densely. -/
def ForcesGeneric :=
  let F := InFilter E P R top U N C
  (∀ s, E s P → ¬ F s B.zero) ∧
  (∀ s, E s P → ∀ b d, E b B.B → E d B.B → graphValue E B.T b d → F s b → F s d) ∧
  (∀ s, E s P → ∀ b d, E b B.B → E d B.B → F s b → F s d →
    Atomic.denseAt E P R (fun t => ∃ r, E r B.P ∧ graphValue E B.T r b ∧
      graphValue E B.T r d ∧ F t r) s) ∧
  ∀ D, Core.Forcing.dense E B.P B.R D → ∀ s, E s P →
    Atomic.denseAt E P R (fun t => ∃ b, E b D ∧ F t b) s

def Complement (o a j b : M) :=
  ∃ x y, graphValue E B.Q x j ∧ graphValue E B.Q y b ∧
    ∀ z, E z y ↔ finiteSeq E a o z ∧ ¬ E z x

def Values (o a f : M) :=
  let F := InFilter E P R top U N C
  graphOn E f P ∧ ∀ s b, graphValue E f s b →
    E b B.P ∧
    (∃ A j, (∀ d, E d A ↔ E d B.B ∧
      ¬ ∃ t, E t P ∧ graphValue E R t s ∧ F t d) ∧
      Join E B A j ∧ Complement E B o a j b) ∧
    F s b ∧
    (∀ d, E d B.P → graphValue E B.T d b →
      ∃ t, E t P ∧ graphValue E R t s ∧ F t d) ∧
    ∀ D, Core.Forcing.dense E P R D →
      ∃ A, (∀ d, E d A ↔ ∃ t, E t D ∧ graphValue E R t s ∧ graphValue E f t d) ∧
        Join E B A b

namespace Expected
def quotientValues : Prop :=
  ∀ (W : Set ZFSet.{u}) [Nonempty W], ground W →
    ∀ (o a : W), leastInductive (rel W) o → GroundCodes.Two (rel W) a →
    ∀ I (B : Data W), Presentation (rel W) o a I B → Complete (rel W) o a B →
    ∀ P R top U : W, Core.Forcing.isForcing (rel W) P R top → Names.isName (rel W) P U →
    ∀ N C, Names.laws (rel W) N → Programs.{u} C →
    ForcesGeneric (rel W) B P R top U N C →
    ∃ f, Values (rel W) B P R top U N C o a f
end Expected
end PC2D1.FND06.QuotientValues
