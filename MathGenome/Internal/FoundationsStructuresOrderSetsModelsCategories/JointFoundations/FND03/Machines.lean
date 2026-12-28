import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Machines
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.FiniteLogic

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
universe u v w
namespace JointFoundations.FND03
open Specs.JointFoundations.FND03

abbrev vocabularyCode := @vocabularyCode_value
abbrev sentenceCode := @sentenceCode_value
abbrev structureCode := @structureCode_value
abbrev halting := @halting_value
abbrev instructions := @instructions_value
abbrev machineCode := @machineCode_value
abbrev initial := @initial_value
abbrev execute := @execute_value
abbrev step := @step_value
abbrev deterministic := @deterministic_value
abbrev branch := @branch_value
abbrev accepts := @accepts_value
abbrev stops := @stops_value
abbrev polyTime := @polyTime_value
abbrev recognizes := @recognizes_value
abbrev recursivelyEnumerable := @recursivelyEnumerable_value
abbrev machineDecidable := @machineDecidable_value
abbrev inP := @inP_value
abbrev inNP := @inNP_value
abbrev invariantClass := @invariantClass_value

theorem structureCode_eq {L : Language.{u,v}} [L.IsRelational] {d : ℕ}
    [Finite (Σ k, L.Relations k)] (s : Fin d ≃ (Σ k, L.Relations k))
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
    {n : ℕ} (hn : 0 < n) (label : Fin n ≃ M)
    (b : (i : Fin d) → (Fin (s i).1 → Fin n) → Bool)
    (h : ∀ i t, b i t = true ↔ RelMap (s i).2 (label ∘ t)) :
    structureCode s n hn b = relationCode L s label := by
  classical
  have hb : b = fun i t => decide (RelMap (s i).2 (label ∘ t)) := by
    funext i t
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, h]
  rw [hb]
  rfl

theorem step_absorbing (T : Machine) (c c' : Config T) (h : halting T c)
    (hs : step T c c') : c' = c := by
  obtain ⟨i, hi, rfl⟩ := hs
  unfold halting halting_value at h
  simp only [instructions_value, ite_eq_left h, List.mem_singleton] at hi
  subst i
  have ht : (fun p => if p = c.pos then c.tape c.pos else c.tape p) = c.tape := by
    funext p
    split
    · next he => rw [he]
    · rfl
  unfold execute_value
  dsimp only
  rw [ht]
  rfl

theorem branch_exists (T : Machine) (w : Word) : ∃ r, branch T w r := by
  have total (c : Config T) : ∃ d, step T c d := by
    have row : ∃ i, i ∈ instructions T c.state (c.tape c.pos) := by
      unfold instructions instructions_value
      split
      · simp
      · split <;> simp
    obtain ⟨i, hi⟩ := row
    exact ⟨execute T c i, i, hi, rfl⟩
  choose nextConfig hn using total
  exact ⟨Nat.rec (motive := fun _ => Config T) (initial T w) (fun _ => nextConfig),
    rfl, fun _ => hn _⟩

end JointFoundations.FND03
