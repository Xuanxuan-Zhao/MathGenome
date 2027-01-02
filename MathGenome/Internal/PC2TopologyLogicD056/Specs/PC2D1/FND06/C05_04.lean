import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.OpenSections
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_10a

namespace PC2D1.FND06.C05_04.Expected
open Spaces TopologicalSpace Set
universe u v

def compactSections : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : Set (X × Y)), MeasurableSet P → ∀ h : ∀ x, IsCompact (sectionAt P x),
    @Measurable X (Compacts Y) _ (borel (Compacts Y))
      (fun x => ⟨sectionAt P x, h x⟩) ∧
    MeasurableSet (dom P) ∧
    ∃ f : dom P → Y, Measurable f ∧
      MeasurableSet (range fun x : dom P => (x.val, f x)) ∧
      IsUniformization P (range fun x : dom P => (x.val, f x))

def openAndCompact : Prop :=
  OpenSections.Expected.openSections.{u,v} ∧ compactSections.{u,v}

end PC2D1.FND06.C05_04.Expected
