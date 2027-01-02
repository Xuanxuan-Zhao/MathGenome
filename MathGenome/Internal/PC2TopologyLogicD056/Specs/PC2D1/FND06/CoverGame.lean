import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GameRules
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Spaces
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.ClopenBox

namespace PC2D1.FND06.CoverGame
open FND05.SequenceTrees GameRules MeasureTheory TopologicalSpace
open scoped ENNReal List
noncomputable section

abbrev Bits := Bool × Bool
abbrev Move := Bits ⊕ Clopens Cantor

def budget (ε : ℝ) (i : ℕ) : ℝ≥0∞ := ENNReal.ofReal ε * (1 / 8 : ℝ≥0∞)^i

def allowed (μ : Measure Cantor) (ε : ℝ) (n : ℕ) : Move → Prop
  | .inl _ => n % 2 = 0
  | .inr V => n % 2 = 1 ∧ μ (V : Set Cantor) ≤ budget ε (n / 2)

def positions (μ : Measure Cantor) (ε : ℝ) : FND05.SequenceTrees.Tree Move :=
  ⟨{t | ∀ (s : Word Move) (a : Move), s ++ [a] <+: t → allowed μ ε s.length a},
    fun _ _ h ht s a ha => ht s a (ha.trans h)⟩

theorem extend {μ : Measure Cantor} {ε : ℝ} {s : Word Move} {a : Move}
    (hs : s ∈ (positions μ ε).val) (ha : allowed μ ε s.length a) :
    s ++ [a] ∈ (positions μ ε).val := by
  intro t b h
  by_cases hl : (t ++ [b]).length ≤ s.length
  · exact hs t b (List.prefix_of_prefix_length_le h ⟨[a], rfl⟩ hl)
  have he := h.eq_of_length_le (by simp at hl ⊢; omega)
  obtain ⟨rfl, hb⟩ := List.append_inj he (by simpa using congrArg List.length he)
  simp at hb; exact hb.symm ▸ ha

def bits (z : Stream Move) (i : ℕ) : Bits :=
  (z (2*i)).elim id (fun _ => (false, false))

def pair (z : Stream Move) : Cantor × Cantor :=
  (fun i => (bits z i).1, fun i => (bits z i).2)

def reply (z : Stream Move) (i : ℕ) : Clopens Cantor :=
  (z (2*i+1)).elim (fun _ => ⊥) id

def game (μ : Measure Cantor) (F : Set (Cantor × Cantor)) (ε : ℝ) : Game Move where
  tree := positions μ ε
  root := by
    intro s a h
    have := h.length_le; simp at this
  pruned := by
    intro s hs
    by_cases h : s.length % 2 = 0
    · exact ⟨.inl (false,false), extend hs h⟩
    · exact ⟨.inr ⊥, extend hs ⟨by omega, by simp⟩⟩
  payoff := {z | z ∈ body (positions μ ε) ∧ pair z ∈ F ∧
    ∀ i, (pair z).1 ∉ reply z i}
  legal := fun _ h => h.1

def Expected.outer_null : Prop :=
  ∀ (μ : Measure Cantor) [IsProbabilityMeasure μ] (F : Set (Cantor × Cantor)),
    (∀ B : Set Cantor, MeasurableSet B → B ⊆ Prod.fst '' F → μ B = 0) →
    (∀ ε : ℝ, 0 < ε → Determined (game μ F ε)) → μ (Prod.fst '' F) = 0
end
end PC2D1.FND06.CoverGame
