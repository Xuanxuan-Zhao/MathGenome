import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Factor
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ChangeBase

open JointFoundations.FND02
open PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth
universe u v w z t l m
namespace PC2D1.FND06.D01_09a2
noncomputable section

/-- The rank segment is represented by a downward closed copy in the quotient.
The same copy witnesses every trace equality. -/
def derivedExpected : Prop :=
  ∀ {V : Type u} [Nonempty V] {B : Base V V}, UniverseBase B →
    SetTheory.models B.r Core.ZFC → ∀ (M : Set V) (h : V → M),
    Core.classEmbedding B.r M h → Core.criticalPoint B.r M h B.κ →
    (B.support = (h B.κ).val ∨ B.r B.support (h B.κ).val) →
    ∃ E : Extender B, Factor.Trace h E.toShort ∧ Fragment B ∧
    (∀ (X : B.Input) a, Names a X.val → ∀ n (s : Fin (n+1) → B.Lg),
      tuple B.large.pair n s ∈ E.image X ↔ B.r (tuple B.large.pair n s).val (h a).val) ∧
    ∀ rank : Rep B → Ordinal.{w}, ClassCodes E.toShort rank ∧ Laws E.toShort rank ∧
      ∃ j I k, Factor.Factorization h E.toShort rank j I k ∧
      (WellFounded B.r → WellFounded (edge E.toShort rank)) ∧
      (Core.satisfies B.r (Core.stronglyInaccessible ()) (fun _ => B.support) →
       ∀ R D, Core.hierarchy B.r R D → Reflection.Def₂ B.r R →
       ∀ K L, D B.κ K → D B.support L → (∀ x, B.r x L → x ∈ M) →
       (∃ i : Below B.r L → Ult E.toShort rank, Function.Injective i ∧
         (∀ x, (k (i x)).val = x.val) ∧
         (∀ x y, edge E.toShort rank y (i x) ↔
           ∃ z : Below B.r L, B.r z.val x.val ∧ y = i z) ∧
         ∀ A, Core.boolSubset B.r A K → ∀ x,
           edge E.toShort rank (i x) (j A) ↔ B.r x.val (h A).val) ∧
       (∀ ξ, B.r ξ B.support → ∀ A, Core.boolSubset B.r A ξ →
         Factor.Present E.toShort rank I A) ∧
       ∃ A, Core.boolSubset B.r A B.support ∧ ¬ Factor.Present E.toShort rank I A)

/-- Use the supplying graph on the new domain. Only pre-extender laws transfer. -/
def changeExpected : Prop :=
  (∀ {M : Type u} {Q : Type v} {B : Base M Q}, ChangeBase.Agree B →
    ∀ E : Extender (ChangeBase.supplier B), ∃ F : Short B,
      ChangeBase.Uses E.toShort F ∧ Graph F E.graph ∧
      (Fragment B → ∀ rank : Rep B → Ordinal.{w}, D01_09a1.Representation F rank)) ∧
  ChangeBase.ranksExpected.{u,v,w,z} ∧ ChangeBase.ambientExpected.{u,v,w}

def squareExpected : Prop :=
  ChangeBase.squareExpected.{u,v,w,z,t,l} ∧ ChangeBase.codesExpected.{u,v,w,z,t,l,m}

end
end PC2D1.FND06.D01_09a2
