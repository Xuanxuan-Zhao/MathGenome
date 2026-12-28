import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C06_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.OmegaCounterexample
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.D01_06

namespace JointFoundations.FND07

universe u
variable {P : Type u} [PartialOrder P] [OrderBot P]

theorem kleene_iteration
    (joins : ∀ a : ℕ → P, Monotone a → ∃ s, IsJoin (Set.range a) s)
    (f : P → P) (hf : Monotone f)
    (pres : ∀ a : ℕ → P, Monotone a → ∀ s, IsJoin (Set.range a) s →
      IsJoin (f '' Set.range a) (f s)) :
    ∃ x, IsJoin (Set.range fun n : ℕ => f^[n] ⊥) x ∧
      f x = x ∧ IsLeast {p | f p ≤ p} x := by
  let a := fun n : ℕ => f^[n] (⊥ : P)
  have step (n : ℕ) : a (n + 1) = f (a n) := Function.iterate_succ_apply' _ _ _
  have ha : Monotone a := by
    apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact bot_le
    | succ n ih => exact (step n).le.trans ((hf ih).trans (step (n + 1)).ge)
  obtain ⟨x, hx⟩ := joins a ha
  have hy := pres a ha x hx
  have fixed : f x = x := by
    apply le_antisymm
    · apply hy.2
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      rw [← step]
      exact hx.1 (Set.mem_range_self _)
    · apply hx.2
      rintro _ ⟨n, rfl⟩
      cases n with
      | zero => exact bot_le
      | succ n =>
        rw [step]
        exact hy.1 (Set.mem_image_of_mem f (Set.mem_range_self n))
  refine ⟨x, hx, fixed, fixed.le, ?_⟩
  intro p hp
  apply hx.2
  rintro _ ⟨n, rfl⟩
  induction n with
  | zero => exact bot_le
  | succ n ih =>
    rw [step]
    exact (hf ih).trans hp

theorem kleene_scott (hP : IsDcpo P) (f : P → P)
    (hc : @Continuous P P (Topology.scott P Set.univ) (Topology.scott P Set.univ) f) :
    (∀ a : ℕ → P, Monotone a → ∃ s, IsJoin (Set.range a) s) ∧
    Monotone f ∧
    (∀ a : ℕ → P, Monotone a → ∀ s, IsJoin (Set.range a) s →
      IsJoin (f '' Set.range a) (f s)) ∧
    ∃ x, IsJoin (Set.range fun n : ℕ => f^[n] ⊥) x ∧
      f x = x ∧ IsLeast {p | f p ≤ p} x := by
  obtain ⟨hf, hsup⟩ := (continuous_scott_iff hP hP f).mp hc
  have hd (a : ℕ → P) (ha : Monotone a) : Dir (Set.range a) :=
    ⟨Set.range_nonempty a, ha.directed_le.directedOn_range⟩
  have joins (a : ℕ → P) (ha : Monotone a) := hP _ (hd a ha)
  have pres (a : ℕ → P) (ha : Monotone a) (s : P) (hs : IsJoin (Set.range a) s) :
      IsJoin (f '' Set.range a) (f s) := by
    obtain ⟨y, hy⟩ := hP _ (dir_image_of_monotone hf (hd a ha))
    rw [hsup _ (hd a ha) s hs y hy]
    exact hy
  exact ⟨joins, hf, pres, kleene_iteration joins f hf pres⟩

theorem kleene_counterexample : OmegaCounterexample.expected :=
  OmegaCounterexample.counterexample

end JointFoundations.FND07
