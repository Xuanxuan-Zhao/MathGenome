import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.FrameLaws
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_02

namespace PC2D1.FND04.Modal.Expected

universe u

def schemeCorrespondence : Prop :=
  ∀ (s : Scheme) (F : Frame.{u}), (∀ A, F.Valid (s.apply A)) ↔ s.condition F

def atomCorrespondence : Prop :=
  ∀ (s : Scheme) (F : Frame.{u}) (p : Atom), F.Valid (s.apply (.atom p)) ↔ s.condition F

def canonicalCondition : Prop :=
  ∀ {E : Set Formula}, Consistent E ∅ → ∀ s : Scheme,
    (∀ A, TheoremProof E (s.apply A)) →
    ∃ hn : Nonempty (CanonicalWorld E), s.condition (canonicalModel E hn).toFrame

end PC2D1.FND04.Modal.Expected
