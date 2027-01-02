import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.EffScale

namespace PC2D1.FND06.D03_09
open FND05 Lightface SequenceTrees C05_02 EffScale Filter

def sectionGraph (A : Set Baire) (r : Labels) (x y : Baire) : Prop :=
  ∀ n, Minimum A r x n y

namespace Expected
def scale : Prop := EffScale.Expected.scale

def uniformization : Prop :=
  ∀ (z : Base) (R : Baire → Baire → Prop),
    Pi11 (m := 0) (r := 2) z (fun _ x => R (x 0) (x 1)) →
    ∃ A T r, (∀ x y, EffScale.zip x y ∈ A ↔ R x y) ∧
      Regular z A T r ∧ Comparisons z A r ∧ Stable A r ∧ Nested A r ∧
      Pi11 (m := 0) (r := 2) z (fun _ x => sectionGraph A r (x 0) (x 1)) ∧
      Spaces.IsUniformization {p | R p.1 p.2} {p | sectionGraph A r p.1 p.2}

def leastDigit : Prop :=
  let S : Set Baire := {x | (∀ i, x i ≤ 1) ∧ ∃ i, x i = 1}
  (∀ n : ℕ, ∃ x ∈ S, ∀ i < n, x i = 0) ∧
    (fun _ => 0) ∉ S ∧ ∃ u : ℕ → Baire, (∀ i, u i ∈ S) ∧
      Tendsto u atTop (nhds (fun _ => 0))
end Expected
end PC2D1.FND06.D03_09
