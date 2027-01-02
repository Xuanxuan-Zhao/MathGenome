import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Absorption
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Quotient

universe u
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open PC2D1.FND06.CollapseOrder PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic
open PC2D1.FND06.BorelForcing
namespace PC2D1.FND06.NewGround.Expected

/-- M is the ground at the cut δ. The same universe obtained from its tail
is a full collapse extension of M[x], with κ still inaccessible in M[x]. -/
def newGround : Prop :=
  ∀ (M : Set ZFSet.{u}) [Nonempty M] (κ δ G : ZFSet.{u}), context M κ → δ ∈ κ →
    generic M (tail κ δ) (order (tail κ δ)) G →
    ∀ (o a : M), leastInductive (rel M) o → GroundCodes.Two (rel M) a →
    ∀ I (B : Data M), Presentation (rel M) o a I B →
      Complete (rel M) o a B → Correspondence I M o a B →
      forcing M B.P.val B.R.val B.one.val →
    ∀ x ∈ extension M (tail κ δ) G, Avoids I M o a x →
    ∃ U, generic M B.P.val B.R.val U ∧ Reads M o a B U x ∧
      let X := extension M B.P.val U
      x ∈ X ∧ context X κ ∧
      Absorption.possible X (full κ) (order (full κ)) (extension M (tail κ δ) G)

end PC2D1.FND06.NewGround.Expected
