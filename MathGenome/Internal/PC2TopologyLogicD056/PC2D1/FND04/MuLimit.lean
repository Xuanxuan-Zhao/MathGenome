import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.MuLimit
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.MuSemantics

namespace PC2D1.FND04.MuLimit

open Mu

theorem step_eq (ρ : Env model) (S : Set World) :
    den model body (update model ρ 0 S) = step S := by
  rfl

private theorem root_step (S : Set World) :
    none ∈ step S ↔ ∀ n, start n ∈ S := by
  change (0 = (0 : ℕ) ∧ ∃ p : Point, none = some p ∧ p.val.2 = 0) ∨
    (∀ v : World, (∃ n, v = start n) → v ∈ S) ↔ _
  simp

private theorem point_step (p : Point) (S : Set World) :
    some p ∈ step S ↔ p.val.2 = 0 ∨ some (advance p) ∈ S := by
  change (0 = (0 : ℕ) ∧ ∃ q : Point, some p = some q ∧ q.val.2 = 0) ∨
    (∀ v : World, v = some (advance p) → v ∈ S) ↔ _
  simp

theorem stages (n : ℕ) : none ∉ step^[n] (∅ : Set World) ∧
    ∀ p : Point, some p ∈ step^[n] (∅ : Set World) ↔ p.val.2 < n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    constructor
    · intro h
      have hb := (ih.2 ⟨(n,n), le_rfl⟩).mp ((root_step _).mp h n)
      exact Nat.lt_irrefl n hb
    · intro p
      rw [point_step, ih.2]
      change p.val.2 = 0 ∨ p.val.2 - 1 < n ↔ p.val.2 < n + 1
      omega

theorem root_after_limit : none ∈ step limitStage := by
  apply (root_step _).mpr
  intro n
  exact Set.mem_iUnion.mpr ⟨n+1, (stages (n+1)).2 ⟨(n,n), le_rfl⟩ |>.mpr
    (Nat.lt_succ_self n)⟩

theorem root_mu (ρ : Env model) : none ∈ den model (.mu 0 body) ρ := by
  let T := den model (.mu 0 body) ρ
  have fixed : step T = T := (step_eq ρ T).symm.trans (mu_fixed model body ρ 0)
  have mono : Monotone step := by
    rw [← funext (step_eq ρ)]
    exact body_mono model body ρ 0
  have sub : limitStage ⊆ T := by
    apply Set.iUnion_subset
    intro n
    induction n with
    | zero => exact Set.empty_subset _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (mono ih).trans fixed.le
  exact ((mono sub).trans fixed.le) root_after_limit

theorem limitExample :
  Infinite model.W ∧
  (∀ w : model.W, ∃ v, model.R w v) ∧
  (∀ (ρ : Env model) (S : Set World), den model body (update model ρ 0 S) = step S) ∧
  (∀ n : ℕ, none ∉ step^[n] (∅ : Set World) ∧
    ∀ p : Point, some p ∈ step^[n] (∅ : Set World) ↔ p.val.2 < n) ∧
  none ∉ limitStage ∧ none ∈ step limitStage ∧
  (∀ ρ : Env model, none ∈ den model (.mu 0 body) ρ)
    := by
  refine ⟨?_, ?_, step_eq, stages, ?_, root_after_limit, root_mu⟩
  · apply Infinite.of_injective start
    intro n m h
    exact congrArg (fun p : Point => p.val.1) (Option.some.inj h)
  · intro w
    change ∃ v : World, edge w v
    cases w with
    | none => exact ⟨start 0, 0, rfl⟩
    | some p => exact ⟨some (advance p), rfl⟩
  · intro h
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
    exact (stages n).1 hn

end PC2D1.FND04.MuLimit
