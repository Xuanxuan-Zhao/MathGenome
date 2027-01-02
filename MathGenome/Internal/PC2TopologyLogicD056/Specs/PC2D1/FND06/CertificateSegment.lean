import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CertificateCollapse

namespace PC2D1.FND06.CertificateSegment
open LevelCertificates LevelCertificates.Birth LevelCertificates.Certificate

def Expected.sound : Prop := Certificate.Expected.sound

/-- Every nonempty subcollection has a first element with no incoming
comparison and an outgoing comparison to every other member. -/
def Ordered {α : Type*} (D : α → Prop) (R : α → α → Prop) : Prop :=
  ∀ P : α → Prop, (∃ x, D x ∧ P x) →
    ∃ x, D x ∧ P x ∧ ∀ y, D y → P y → ¬ R y x ∧ (x ≠ y → R x y)

def Expected.hierarchy : Prop :=
  ∀ (w r : RealCode) (f : ℕ → V) (R : V → V → Prop),
    shape w → WellFounded (time w) → Copy w f →
    Certificate.Segment (dom w) f r w R →
    (∃ I : V, I.IsOrdinal ∧ Countable {x : V // x ∈ I} ∧
      (∀ x ∈ I, ∃ y ∈ I, x ∈ y) ∧
      (∀ x : V, x ∈ I ↔ ∃ j, index w j ∧ f j = x) ∧
      ∀ j l, index w j → index w l → (time w j l ↔ f j ∈ f l)) ∧
    (∀ X, (∃ x, dom w x ∧ f x = X) ↔ ∃ j n, stage w j n ∧ X ∈ f n) ∧
    (∀ j n, stage w j n → (∀ X ∈ f n, ∀ Y ∈ X, Y ∈ f n) ∧
      Ordered (fun X : V => X ∈ f n) R ∧
      ∀ k s, time w k j → stage w k s → ∀ X ∈ f s,
        X ∈ f n ∧ ∀ Y ∈ f n, Y ∉ f s → R X Y ∧ ¬ R Y X) ∧
    Ordered (fun X : V => ∃ x, dom w x ∧ f x = X) R ∧
    ∀ j l n d, stage w j n → stage w l d → Birth.next w j l →
      ∀ X ∈ f d, X ∉ f n → ∃ c v, leastData (dom w) f r R (f n) X c v

end PC2D1.FND06.CertificateSegment
