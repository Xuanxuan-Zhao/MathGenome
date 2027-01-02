import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.LevelCertificates
import Mathlib.SetTheory.ZFC.Ordinal

namespace PC2D1.FND06.CertificateCollapse
open LevelCertificates LevelCertificates.Birth LevelCertificates.TruthBits LevelCertificates.Certificate

def Expected.collapseTruth : Prop :=
  ∀ r z, accepts r z →
    let w := page z 0
    ∃ f, Copy w f ∧
      (∀ x, dom w x → (bit w (.predicate x) ↔ ∃ k, f x = vn k ∧ r k)) ∧
      ∀ n, dom w n → ∀ a v c h, answers (page z 1) n a v c h ↔
        setTruth (dom w) f r (f n) a v c h

/-- No last member permits the empty ordinal as well. -/
def Expected.indexOrdinal : Prop :=
  ∀ (w : RealCode) (f : ℕ → V), shape w → Copy w f →
    ∃ I : V, I.IsOrdinal ∧ Countable {x : V // x ∈ I} ∧
      (∀ x ∈ I, ∃ y ∈ I, x ∈ y) ∧
      (∀ x : V, x ∈ I ↔ ∃ j, index w j ∧ f j = x) ∧
      ∀ j l, index w j → index w l → (time w j l ↔ f j ∈ f l)

end PC2D1.FND06.CertificateCollapse
