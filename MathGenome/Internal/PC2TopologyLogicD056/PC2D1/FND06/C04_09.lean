import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.GraphDichotomy
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.FiniteColors

namespace PC2D1.FND06.C04_09

open PC2D1.FND05.SequenceTrees Analytic GZero Spaces
universe u

theorem dichotomy {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {s : ℕ → Word Bool} (hs : Admissible s) {G : Set (X × X)} (hg : analytic G)
    (hl : ∀ x, (x,x) ∉ G) (sym : ∀ x y, (x,y) ∈ G → (y,x) ∈ G) :
    let colorable := ∃ c : X → ℕ, (∀ i, @MeasurableSet X (borel X) {x | c x = i}) ∧
      ∀ x y, (x,y) ∈ G → c x ≠ c y
    let receives := ∃ f : Cantor → X, Continuous f ∧
      ∀ x y, Edge s x y → (f x, f y) ∈ G
    (colorable ∨ receives) ∧ ¬ (colorable ∧ receives) := by
  have h := GraphDichotomy.dichotomy hs hg hl sym
  refine ⟨?_, fun both => h.mpr both.2 both.1⟩
  exact Classical.or_iff_not_imp_left.mpr h.mp

theorem finiteColoring {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (G : Set (X × X)) (d : ℕ) (hg : MeasurableSet G)
    (hl : ∀ x, (x,x) ∉ G) (sym : ∀ x y, (x,y) ∈ G → (y,x) ∈ G)
    (hd : ∀ x, (sectionAt G x).Finite ∧ (sectionAt G x).ncard ≤ d) :
    ∃ c : X → Fin (d + 1), Measurable c ∧ ∀ x y, (x,y) ∈ G → c x ≠ c y :=
  FiniteColors.coloring G d hg hl sym hd

end PC2D1.FND06.C04_09
