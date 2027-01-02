import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.QuotientValues

universe u
open JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open PC2D1.FND06.ForceData PC2D1.FND06.ForceAtomic PC2D1.FND06.BorelForcing
open PC2D1.FND06.QuotientValues
namespace PC2D1.FND06.Quotient

/-- The original forcing can in particular be any bounded tail portion.
The filter on the cone is the trace of the original generic. -/
def Factor (W : Set ZFSet.{u}) [Nonempty W] (o a : W) (B : Data W)
    (P R H U : ZFSet.{u}) : Prop :=
  let X := extension W B.P.val U
  ∃ p Q S τ f : W, p.val ∈ H ∧ Q.val = cone P R p.val ∧
    S.val = restrictOrder R Q.val ∧
    let K := restrictFilter H Q.val
    generic W Q.val S.val K ∧ Names.isName (rel W) Q τ ∧ valuation K τ.val U ∧
    ∃ N C, Names.laws (rel W) N ∧ Programs.{u} C ∧
      ForcesGeneric (rel W) B Q S p τ N C ∧ Values (rel W) B Q S p τ N C o a f ∧
      ∃ A ∈ X, restrictOrder S.val A ∈ X ∧
        (∀ s, s ∈ A ↔ s ∈ Q.val ∧ ∃ b ∈ U, graphValue Vmem f.val s b) ∧
        Core.Forcing.isForcing Vmem A (restrictOrder S.val A) p.val ∧
        generic X A (restrictOrder S.val A) K ∧
        extension W P H = extension X A K

namespace Expected
def quotient : Prop :=
  ∀ (W : Set ZFSet.{u}) [Nonempty W] (o a : W), ground W →
    leastInductive (rel W) o → GroundCodes.Two (rel W) a →
    ∀ I (B : Data W), Presentation (rel W) o a I B →
      Complete (rel W) o a B → Correspondence I W o a B →
      forcing W B.P.val B.R.val B.one.val →
    ∀ P R t H, forcing W P R t → generic W P R H →
    ∀ x ∈ extension W P H, Avoids I W o a x →
    ∃ U, generic W B.P.val B.R.val U ∧ Reads W o a B U x ∧
      x ∈ extension W B.P.val U ∧ Factor W o a B P R H U
end Expected
end PC2D1.FND06.Quotient
