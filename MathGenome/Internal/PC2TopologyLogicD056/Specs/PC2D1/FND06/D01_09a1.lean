import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.SeedOrdinal
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Mostowski
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Measure

open JointFoundations.FND02
open PC2D1.FND06.PreExtender PC2D1.FND06.ExtenderTruth
universe u v w
namespace PC2D1.FND06.D01_09a1
noncomputable section

def Representation {M : Type u} {Q : Type v} {B : Base M Q}
    (E : Short B) (rank : Rep B → Ordinal.{w}) : Prop :=
  Laws E rank ∧ ∃ (j : Q → Ult E rank) (I : Fn B),
    (letI : Nonempty Q := ⟨B.cut⟩
     letI : Nonempty (Ult E rank) := ⟨j B.cut⟩
     SetTheory.elementary B.s (edge E rank) j) ∧
    SeedOrdinal.Conclusions E rank j I

def general : Prop :=
  ∀ {M : Type u} {Q : Type v} {B : Base M Q}, Fragment B →
    ∀ (E : Short B) (rank : Rep B → Ordinal.{w}), Representation E rank ∧
      (WellFounded B.s → ExternalComplete E → WellFounded (edge E rank))

def collapse : Prop :=
  ∀ {M : Type u} {Q : Type v} {B : Base M Q}, Fragment B →
    WellFounded B.s → (∀ x y, (∀ z, B.s z x ↔ B.s z y) → x = y) →
    ∀ (E : Short B) (rank : Rep B → Ordinal.{w}), ExternalComplete E →
      ∃ T c, Mostowski.TransitiveIso (edge E rank) T c ∧ Mostowski.Images (edge E rank) c

def universeResult : Prop :=
  ∀ {M : Type u} [Nonempty M] {B : Base M M}, UniverseBase B →
    SetTheory.models B.r Core.ZFC → ∀ E : Extender B,
    (∀ rank : Rep B → Ordinal.{w}, Representation E.toShort rank ∧
      ClassCodes E.toShort rank) ∧ Measure.Expected.measurable B.r B.κ
end
end PC2D1.FND06.D01_09a1
